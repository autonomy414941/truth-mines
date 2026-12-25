-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Access

/-!
# A partial graph certificate for a function

A list containing even one uncertifiable input makes the whole function
available via a direct polynomial program. The algorithm need not identify
the uncertifiable member.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

structure Batch (A : Oracle) {X Y : Shape} (f : Map X Y) (p : Bound) where
  eligible : Lang X
  graph : NP A (X ⊗ₛ Y) (fun n t => eligible n t.1 ∧ t.2 = f n t.1)
  scan : Map (.vec p X ⊗ₛ X) Y
  fast : Poly A _ _ scan
  hit : ∀ n (a : El (.vec p X) n), (¬∀ i, eligible n (a i)) →
    ∀ x, scan n (a,x) = f n x

private theorem answer_check {q r s y z : Prop} (e : z ↔ (s ↔ ¬q)) (h : r → ¬q) :
    (@ite Prop (y ↔ s) (Classical.propDecidable _) r q) ↔ (q ∨ r) ∧ (y ↔ z) := by
  split <;> tauto

theorem Access.batch {f : Map X Y} (h : Access A X Y f) (H : TwoToOne A) (p : Bound) :
    Nonempty (Batch A f p) := by
  obtain ⟨s,q,hs,hq,e⟩ := h
  obtain ⟨d⟩ := decoder H hq hq
  let I := Shape.idx Y.width
  let E : Lang X := fun n x => ∀ i : Ix Y.width n, q n (x,i) ∨ d.refute n (x,i)
  let U := (X ⊗ₛ Y) ⊗ₛ I
  let j : Map U (X ⊗ₛ I) := fun _ u => (u.1.1,u.2)
  have hj : Poly A U _ j := .pair (.fst (.fst .arg)) (.snd .arg)
  have hy : P A U (fun n u => pack Y n u.1.2 u.2) :=
    .get (.encode (.snd (.fst .arg))) (.snd .arg)
  have test := (NP.branch (hy.iff (hs.comp hj)) (d.short.comp hj) (hq.comp hj)).all
  have ok : NP A (X ⊗ₛ Y) (fun n t => E n t.1 ∧ t.2 = f n t.1) := by
    refine test.congr ?_
    rintro n ⟨x,y⟩
    have g (i) := answer_check (y := pack Y n y i) (e n (x,i)) (d.sound n (x,i))
    constructor
    · intro t
      refine ⟨fun i => ((g i).mp (t i)).1,?_⟩
      have a : pack Y n y = pack Y n (f n x) :=
        funext (fun i => propext ((g i).mp (t i)).2)
      exact (Function.LeftInverse.injective (unpack_pack Y n)) a
    · rintro ⟨u,w⟩ i
      exact (g i).mpr ⟨u i,by rw [show y = f n x from w]⟩
  let D := Shape.vec p X ⊗ₛ X
  let S := D ⊗ₛ I
  let F : Lang S := fun n z => ∃ i : Ix p n, ∃ k : Ix Y.width n,
    d.useOn n ((z.1.1 i,k),(z.1.2,z.2))
  have b : Poly A S (X ⊗ₛ I) (fun _ z => (z.1.2,z.2)) :=
    .pair (.snd (.fst .arg)) (.snd .arg)
  have u : Poly A (S ⊗ₛ .idx p) X (fun _ z => z.1.1.1 z.2) :=
    .get (.fst (.fst (.fst .arg))) (.snd .arg)
  have hF : P A S F := .any (.any (d.fast.comp
    (.pair (.pair u.lift (.snd .arg)) b.lift.lift)))
  have out := Poly.vec ((hs.comp b).iff hF.neg)
  refine ⟨E,ok,_,out.decode Y,?_⟩
  intro n a h x
  have m : ∃ i : Ix p n, ∃ k : Ix Y.width n,
      ¬q n (a i,k) ∧ ¬d.refute n (a i,k) := by
    by_contra! bad
    exact h (fun i k => or_iff_not_imp_left.mpr (bad i k))
  obtain ⟨i,k,hq',hr⟩ := m
  have eq (j : Ix Y.width n) : F n ((a,x),j) ↔ q n (x,j) :=
    ⟨fun ⟨_,_,w⟩ => d.checked _ _ _ w,fun y => ⟨i,k,(d.exactOn _ _ hq' hr _).mpr y⟩⟩
  have g : (fun j => (s n (x,j) ↔ ¬F n ((a,x),j))) = pack Y n (f n x) :=
    funext fun j => propext ((iff_congr Iff.rfl (not_congr (eq j))).trans (e n (x,j)).symm)
  exact (congrArg (unpack Y n) g).trans (unpack_pack Y n (f n x))

end
end TruthMines.Results.OneQuery
