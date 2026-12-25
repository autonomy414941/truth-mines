module

public import TruthMines.Results.Nonrobust.First

/-!
# Early labels and their projections at a pending reservation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify

/-- An outcome with every process stopped immediately before its first
new call on the designated instance. Only other instructions can run. -/
inductive Front (i : I) (l : Label) : Run .X I R V → Prop
  | ready {x : Run .X I R V} (E : Reservations x i) (fit : Fits E.book l) : Front i l x
  | earlier {x : Run .X I R V} {p : Actor} {g : Call Actor (hom .X I R V)}
      {f : g.Result → Words .X I R V}
      (step : x.pc p = .ask g f) (elsewhere : ¬g.Here i)
      (rest : Front i l (x.move p)) : Front i l x

theorem Early.has_front (h : Early x i) (hx : x.Bound n) : ∃ l, Front i l x := by
  obtain ⟨k,hk⟩ := fuel hx
  clear hx
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases ha : ∀ p, Pending x i p
    · unfold Pending at ha
      choose r u f he using ha
      let E : Reservations x i := ⟨r,u,f,he⟩
      obtain ⟨l,hl,_⟩ := h.all_issued hk.bound E normal false
      exact ⟨l,.ready E hl⟩
    push Not at ha
    obtain ⟨p,hp⟩ := ha
    obtain ⟨_,_,e,ne⟩ := (h.must hk.bound p).resolve_left hp
    obtain ⟨j,hj,hf⟩ := hk.step e
    obtain ⟨l,hl⟩ := ih _ hj (h.advance e ne) hf
    exact ⟨l,.earlier e ne hl⟩

theorem distinct {g : Call Actor (hom .X I R V)} {f : g.Result → Words .X I R V}
    {o : Op} {v : Reply → Words .X I R V}
    (hp : x.pc p = .ask (.use i o) v) (hq : x.pc q = .ask g f) (hg : ¬g.Here i) : p ≠ q := by
  rintro rfl
  have eq := (Tree.ask.inj (hq.symm.trans hp)).1
  exact hg ⟨o,eq⟩

theorem before_other {g : Call Actor (hom .X I R V)} {f : g.Result → Words .X I R V}
    {o : Op} {v : Reply → Words .X I R V}
    (hp : x.pc p = .ask (.use i o) v) (hq : x.pc q = .ask g f)
    (hg : ¬g.Here i) (z : State) :
    ((put x i z).move p).move q = (put (x.move q) i z).move p := by
  have ne := distinct hp hq hg
  rw [put_moved hp,put_moved ((other ne).trans hp)]
  have he : ({x with pc := update x.pc p (v (applyOp .X o z).2)} : Run .X I R V).pc q =
      .ask g f := (update_of_ne ne.symm _ _).trans hq
  rw [put_other he hg,moved he,moved hq,update_comm ne]

variable {l l' : Label} {v : Reply → Words .X I R V}

/-- Once p is poised we can put its reservation first in every run
witnessing an early label. -/
theorem Front.observer (hl : Front i l x) (h : Early x i) (hx : x.Bound n)
    (hp : x.pc p = .ask (.use i (.reserve r u)) v) (d : Bool) :
    block r l = u ∧ Realizes ((base x i d).move p) i d l := by
  induction hl with
  | @ready x E fit =>
    obtain ⟨z,hz,real⟩ := h.all_issued hx E p d
    have eq := uniq (E.all_reserved (h.inj hx E) normal) hz fit
    subst z
    have v := fit (E.item p) ⟨p,rfl⟩
    have e := (Tree.ask.inj ((E.ready p).symm.trans hp)).1
    have he : Op.reserve (E.role p) (E.arg p) = .reserve r u :=
      eq_of_heq (Call.use.inj e).2
    exact ⟨by simpa only [Reservations.item,(Op.reserve.inj he).1,(Op.reserve.inj he).2] using v,real⟩
  | @earlier x q g f hq hg _ ih =>
    have ne := distinct hp hq hg
    obtain ⟨b,real⟩ := ih (h.advance hq hg) (hx.next q) ((other ne).trans hp)
    refine ⟨b,?_⟩
    have eq : ((base x i d).move p).pc q = .ask g f :=
      (other ne.symm).trans hq
    refine Realizes.pre eq (no_pay hg) ?_
    unfold base
    rwa [before_other hp hq hg]

theorem Front.unique (hl : Front i l x) (hl' : Front i l' x) (h : Early x i) (hx : x.Bound n)
    (st : Stable I R V n) (hp : Pending x i p) : l = l' := by
  obtain ⟨r,u,v,e⟩ := hp
  apply near_both
  intro d
  obtain ⟨hb,hr⟩ := hl.observer h hx e d
  obtain ⟨hb',hr'⟩ := hl'.observer h hx e d
  have ht : (base x i d).Bound n := hx
  have hc := (h.basePos d).add ht (p := p) (show (base x i d).pc p = _ from e)
  have he := hc.locked (ht.next p) st (r := r) ⟨u,.inl rfl⟩ hr hr'
    (by rintro j (rfl | hj); exact hb; contradiction)
    (by rintro j (rfl | hj); exact hb'; contradiction)
  exact ((face_eq ..).mp he).2

end Verify

end TruthMines.Results.Nonrobust
