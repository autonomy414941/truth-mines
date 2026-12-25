-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Moment
public import TruthMines.Results.OneQuery.Select

/-!
# Total bounded error lies in PH

Guess polynomially many shifts. A counterexample is a tape with an
injection from half the positions into the rejecting positions. This
implements the counting threshold using only bounded witnesses.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

structure Shift (A : Oracle) (X : Shape) where
  mix : Map (X ⊗ₛ X) X
  fast : Poly A _ _ mix
  right : ∀ n y, Function.Involutive (fun z => mix n (y,z))
  left : ∀ n z, Function.Involutive (fun y => mix n (y,z))

private theorem shiftL (a b : Prop) : ((a ↔ ¬b) ↔ ¬b) = a := propext (by tauto)
private theorem shiftR (a b : Prop) : (a ↔ ¬(a ↔ ¬b)) = b := propext (by tauto)

theorem Fair.shift (A : Oracle) (h : Fair X) : Nonempty (Shift A X) := by
  induction h with
  | tape p =>
    let f : Map (bits p ⊗ₛ bits p) (bits p) := fun _ t i => t.1 i ↔ ¬t.2 i
    have u : Poly A _ _ f := .vec (.iff (.get (.fst (.fst .arg)) (.snd .arg))
      (.neg (.get (.snd (.fst .arg)) (.snd .arg))))
    exact ⟨f,u,fun _ _ _ => funext fun _ => shiftR _ _,fun _ _ _ => funext fun _ => shiftL _ _⟩
  | @pair X Y _ _ ih ik =>
    obtain ⟨x⟩ := ih
    obtain ⟨y⟩ := ik
    let Z := X ⊗ₛ Y
    have a : Poly A (Z ⊗ₛ Z) (X ⊗ₛ X) (fun _ t => (t.1.1,t.2.1)) :=
      .pair (.fst (.fst .arg)) (.fst (.snd .arg))
    have b : Poly A (Z ⊗ₛ Z) (Y ⊗ₛ Y) (fun _ t => (t.1.2,t.2.2)) :=
      .pair (.snd (.fst .arg)) (.snd (.snd .arg))
    refine ⟨_,(x.fast.comp a).pair (y.fast.comp b),?_,?_⟩
    · exact fun n t z => Prod.ext (x.right n t.1 z.1) (y.right n t.2 z.2)
    · exact fun n t z => Prod.ext (x.left n t.1 z.1) (y.left n t.2 z.2)
  | @array p X _ ih =>
    obtain ⟨u⟩ := ih
    let T := Shape.vec p X
    have a : Poly A ((T ⊗ₛ T) ⊗ₛ .idx p) (X ⊗ₛ X)
        (fun _ z => (z.1.1 z.2,z.1.2 z.2)) :=
      .pair (.get (.fst (.fst .arg)) (.snd .arg)) (.get (.snd (.fst .arg)) (.snd .arg))
    exact ⟨_,.vec (u.fast.comp a),fun n t z => funext (fun j => u.right n (t j) (z j)),
      fun n t z => funext (fun j => u.left n (t j) (z j))⟩

theorem many {t k : ℕ} (p : Fin k → Prop) :
    t ≤ Count p ↔ ∃ f : Fin t → Fin k, Function.Injective f ∧ ∀ i, p (f i) := by
  have e : Count p = Fintype.card { i // p i } := (Fintype.card_subtype p).symm
  conv_lhs => rw [e, ← Fintype.card_fin t]
  constructor
  · intro b
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le b
    exact ⟨fun j => (f j).val,fun _ _ a => f.injective (Subtype.ext a),fun i => (f i).property⟩
  · rintro ⟨f,h,u⟩
    exact Fintype.card_le_of_injective (fun i => (⟨f i,u i⟩ : {x // p x}))
      (fun _ _ a => h (congrArg Subtype.val a))

theorem many_np {q : Bound} {L : Lang (X ⊗ₛ .idx p)} (h : P A _ L) :
    NP A X (fun n x => q.val n ≤ Count (fun i => L n (x,i))) := by
  let Y := Shape.vec q (.idx p)
  let U := X ⊗ₛ Y
  let V := U ⊗ₛ .idx q
  let W := V ⊗ₛ .idx q
  have a : Poly A V (.idx p) (fun _ t => t.1.2 t.2) :=
    .get (.snd (.fst .arg)) (.snd .arg)
  have b : Poly A W (.idx p) (fun _ t => t.1.1.2 t.2) :=
    .get (.snd (.fst (.fst .arg))) (.snd .arg)
  have inj : P A U (fun n t => Function.Injective (t.2 : Ix q n → Ix p n)) := by
    have v := (a.lift.eq b).imp (.eq (.snd (.fst .arg)) (.snd .arg))
    exact v.all.all
  have accept := (h.comp (.pair (.fst (.fst .arg)) a)).all
  exact (inj.both accept).project.congr (fun n x => (many (fun i => L n (x,i))).symm)

theorem BPP.ph {L : Lang X} (h : BPP A X L) : PH A X L := by
  obtain ⟨R,hr,M,hm,g⟩ := h
  obtain ⟨s⟩ := hr.shift A
  let two := Bound.one + Bound.one
  let eight := two * two * two
  let k := (two * eight) * R.width
  let t := eight * R.width
  let U := X ⊗ₛ .vec k R
  let V := U ⊗ₛ R
  let Z := V ⊗ₛ .idx k
  have a : Poly A Z R (fun _ w => w.1.1.2 w.2) :=
    .get (.snd (.fst (.fst .arg))) (.snd .arg)
  have e : P A Z (fun n w => ¬M n (w.1.1.1,s.mix n (w.1.2,w.1.1.2 w.2))) :=
    (hm.comp (.pair (.fst (.fst (.fst .arg))) (s.fast.comp (.pair (.snd (.fst .arg)) a)))).neg
  have test := (many_np (X := V) (q := t) (p := k) e).ph.neg.all.ex
  refine test.congr ?_
  intro n x
  let mix := fun (y z : El R n) => s.mix n (y,z)
  let p := fun r => M n (x,r)
  change Majority.cover (R.width.val n) mix p ↔ L n x
  by_cases b : L n x
  · have u : Rare 3 (fun r => ¬p r) :=
      (g n x).mono fun _ j w => j (w.mpr b)
    exact iff_of_true (Majority.cover_yes (R.width.pos n) (card_limit R n) (s.right n) u) b
  · have u : Rare 3 p := (g n x).mono fun _ j w => b (w.mp j)
    exact iff_of_false (Majority.cover_no (s.left n) u) b

end
end TruthMines.Results.OneQuery
