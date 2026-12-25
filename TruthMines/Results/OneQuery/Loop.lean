-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Trace
public import TruthMines.Results.OneQuery.Batch

/-!
# Polynomially many adaptive stages

The parallel questions ask which prefixes of the trace can be checked.
A guessed trace either supplies a gap at one of its own stages, in which
case the entire scan is correct, or has every stage eligible. In the latter
case the verified prefixes force the trace by induction.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

namespace Access

theorem byGraph (H : TwoToOne A) {Q : Lang (X ⊗ₛ .idx p)} (q : NP A _ Q)
    {K : Lang ((X ⊗ₛ bits p) ⊗ₛ Y)} (k : NP A _ K) {f : Map X Y}
    (g : ∀ n x y, K n ((x,row Q n x),y) ↔ y = f n x) : Access A X Y f := by
  let D := X ⊗ₛ .idx Y.width
  let U := (D ⊗ₛ bits p) ⊗ₛ Y
  have z : Poly A U ((X ⊗ₛ bits p) ⊗ₛ Y)
      (fun _ t => ((t.1.1.1,t.1.2),t.2)) :=
    .pair (.pair (.fst (.fst (.fst .arg))) (.snd (.fst .arg))) (.snd .arg)
  have r : P A U (fun n t => pack Y n t.2 t.1.1.2) :=
    .get (.encode (.snd .arg)) (.snd (.fst (.fst .arg)))
  have qs := q.comp (X := D ⊗ₛ .idx p) (.pair (.fst (.fst .arg)) (.snd .arg))
  refine (parallel_np H qs ((k.comp z).both r.np).ex).congr ?_
  rintro n ⟨x,i⟩
  constructor
  · rintro ⟨y,e,v⟩
    have a := (g n x y).mp e
    exact a ▸ (show pack Y n y i from v)
  · exact fun w => ⟨_,(g n x _).mpr rfl,w⟩

variable {s : Map X Y} {f : Map (X ⊗ₛ .idx p ⊗ₛ Y) Y}

theorem trace (H : TwoToOne A) (hs : Poly A X Y s) (hf : Access A _ _ f) :
    Access A X (.vec p Y) (fun n x => history (s n x)
      (fun i y => f n (x,i,y))) := by
  obtain ⟨b⟩ := hf.batch H p
  let D := X ⊗ₛ .idx p ⊗ₛ Y
  let V := Shape.vec p Y
  let T := (X ⊗ₛ V) ⊗ₛ .idx p
  let arg : Map T D := fun n t => (t.1.1,t.2,prior (s n t.1.1) t.1.2 t.2)
  have argP : Poly A T D arg := .pair (.fst (.fst .arg))
    (.pair (.snd .arg) (hs.lift.lift.prior (.snd (.fst .arg)) (.snd .arg)))
  let val : Map T Y := fun _ t => t.1.2 t.2
  have valP : Poly A T Y val := .get (.snd (.fst .arg)) (.snd .arg)
  let check : Lang T := fun n t => b.eligible n (arg n t) ∧ val n t = f n (arg n t)
  have checkNP : NP A T check := b.graph.comp (.pair argP valP)
  let F := fun n (x : El X n) (i : Ix p n) y => f n (x,i,y)
  let E := fun n (x : El X n) (i : Ix p n) y => b.eligible n (x,i,y)
  let flag : Lang (X ⊗ₛ .idx p) := fun n t => Trace.flag (s n t.1) (F n t.1) (E n t.1) t.2
  have flagNP : NP A _ flag := by
    let D' := ((X ⊗ₛ .idx p) ⊗ₛ V) ⊗ₛ .idx p
    have prev : P A D' (fun _ t => t.1.1.2.val < t.2.val) :=
      .lt (.snd (.fst (.fst .arg))) (.snd .arg)
    have map : Poly A D' T (fun _ t => ((t.1.1.1,t.1.2),t.2)) :=
      .pair (.pair (.fst (.fst (.fst .arg))) (.snd (.fst .arg))) (.snd .arg)
    have g := (prev.np.either (checkNP.comp map)).all.ex
    refine g.congr ?_
    rintro n ⟨x,i⟩
    apply exists_congr
    intro a
    apply forall_congr'
    intro j
    exact or_iff_not_imp_left
  let scan : Lang T := fun n t =>
    val n t = b.scan n ((fun i => arg n (t.1,i)),arg n t)
  have scanP : P A T scan :=
    valP.eq (b.fast.comp (.pair (Poly.vec argP).lift argP))
  let U := (X ⊗ₛ bits p) ⊗ₛ V
  let l : Map (U ⊗ₛ .idx p) T := fun _ t => ((t.1.1.1,t.1.2),t.2)
  have lP : Poly A _ T l :=
    .pair (.pair (.fst (.fst (.fst .arg))) (.snd (.fst .arg))) (.snd .arg)
  have bit : P A (U ⊗ₛ .idx p) (fun _ t => t.1.1.2 t.2) :=
    .get (.snd (.fst (.fst .arg))) (.snd .arg)
  refine byGraph H flagNP (NP.branch bit (checkNP.comp lP) (scanP.comp lP).np).all ?_
  intro n x a
  refine Trace.valid_iff (s n x) (F n x) (E n x)
    (guess := fun u i => scan n ((x,u),i)) ?_ a
  intro u bad i
  let w : El (.vec p D) n := fun j => arg n ((x,u),j)
  exact iff_of_eq (congrArg (fun y => u i = y) (b.hit n w bad (w i)))

theorem loop (H : TwoToOne A) (hs : Poly A X Y s) (hf : Access A _ _ f) :
    Access A X Y (fun n x => run (m := p.val n) (s n x)
      (fun i y => f n (x,i,y))) := by
  let D := X ⊗ₛ .vec p Y
  let play : Map D Y := fun n t => run (m := p.val n) (s n t.1) (fun i _ => t.2 i)
  have hp : Poly A D Y play := hs.lift.loop
    (.get (.snd (.fst .arg)) (.fst (.snd .arg)))
  have k := (Poly.arg.access.pair H (trace H hs hf)).post H hp
  have eq : (fun n x => play n (x,history (s n x) (m := p.val n) (fun i y => f n (x,i,y))))
      = (fun n x => run (m := p.val n) (s n x) (fun i y => f n (x,i,y))) :=
    funext fun n => funext fun x => replay (s n x) (fun i y => f n (x,i,y)) _ le_rfl
  exact eq ▸ k

end Access

theorem One.answers (H : TwoToOne A) {q : Lang (Ask X p)} (h : One A _ q) :
    Access A X (bits p) (answers q) := by
  let D := Ask X p ⊗ₛ .bit
  let G : Map D (bits p) := fun _ t j =>
    @ite Prop (j = t.1.2.1) (Classical.propDecidable _) t.2 (t.1.2.2 j)
  have hg : Poly A D (bits p) G := .vec (.branch
    (.eq (.snd .arg) (.fst (.snd (.fst (.fst .arg))))) (.snd (.fst .arg))
    (.get (.snd (.snd (.fst (.fst .arg)))) (.snd .arg)))
  have initial : Poly A X (bits p) (fun _ _ _ => False) := .vec (.lit False)
  exact Access.loop H initial ((Poly.arg.access.pair H h.access).post H hg)

theorem choose_witness (H : TwoToOne A) {v : Lang (X ⊗ₛ Y)} (h : P A _ v) :
    ∃ f : Map X Y, Access A X Y f ∧ ∀ n x, project v n x → v n (x,f n x) := by
  let Z := X ⊗ₛ bits Y.width
  let V : Lang Z := fun n t => v n (t.1,unpack Y n t.2)
  have t : P A _ V := h.comp (.pair (.fst .arg) (.decode Y (.snd .arg)))
  have u := t.extend.one.answers H
  refine ⟨_,u.post H (.decode Y .arg),fun n x g => ?_⟩
  have b : project V n x := by
    obtain ⟨w,e⟩ := g
    exact ⟨pack Y n w,by simpa [V] using e⟩
  exact recover b (answers_eq _ n x)

end
end TruthMines.Results.OneQuery
