module

public import TruthMines.Results.Nonrobust.Projection

/-!
# The first new access must be a reservation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {x y : Run .X I R V} {i : I} {p q : Actor}
  {n : ℕ} {a b r : Actor} {m s : Marks} {c : Book} {d : Bool} {u : Label}
namespace Verify

def Early (x : Run .X I R V) (i : I) := ∀ d, Gap x i d ∅

def base (x : Run .X I R V) (i : I) (d : Bool) :=
  put x i (full (name false d 0))

theorem Early.basePos (h : Early x i) (d : Bool) : Position (base x i d) i d ∅ :=
  startAt (h d)

theorem Early.advance (h : Early x i) {g : Call Actor (hom .X I R V)}
    {f : g.Result → Words .X I R V} (hp : x.pc p = .ask g f)
    (hg : ¬g.Here i) : Early (x.move p) i :=
  fun d => (h d).away hp hg

def Pending (x : Run .X I R V) (i : I) (p : Actor) :=
  ∃ (r : Actor) (u : Label) (f : Reply → Words .X I R V), x.pc p = .ask (.use i (.reserve r u)) f

theorem Early.must (h : Early x i) (hx : x.Bound n) (p : Actor) :
    Pending x i p ∨ ∃ (g : Call Actor (hom .X I R V)) (f : g.Result → Words .X I R V), x.pc p = .ask g f ∧ ¬ g.Here i := by
  obtain ⟨g,f,hp⟩ := (h false).active p
  by_cases hg : g.Here i
  · obtain ⟨o,rfl⟩ := hg
    change Op at o
    cases o with
    | mark a => exact ((h false).mark hx hp).elim
    | reserve r u => exact .inl ⟨_,_,_,hp⟩
    | redeem r u j k =>
      obtain ⟨_,e⟩ := ((h false).valid hx hp).1
      contradiction
  exact .inr ⟨g,f,hp,hg⟩

theorem Early.inj (h : Early x i) (hx : x.Bound n) (E : Reservations x i) :
    Injective E.role := by
  intro p q eq
  by_contra ne
  have bad := (h false).bad.next p p |>.next q q
  have hh := ((show (put x i (here (name false false 0) ∅)).Bound n from hx).next p).next q
  rw [E.duplicate ne eq] at hh
  rw [E.duplicate ne eq,E.duplicate ne eq] at bad
  exact bad.not_same (p := q) hh rfl (by simp only [put_pc,update_self])

theorem Realizes.pre {l : Label} {g : Call Actor (hom .X I R V)}
    {f : g.Result → Words .X I R V} (hp : x.pc p = .ask g f) (hg : charge i g = none)
    (hr : Realizes (x.move p) i d l) : Realizes x i d l := by
  intro D
  obtain ⟨r,he⟩ := hr D
  exact ⟨r,Possible.of_next (p := p) (by rwa [test_move hp hg])⟩

/-- After any specified first reservation we can deliver the others
before proceeding to the proposed payments. -/
theorem Early.all_issued (h : Early x i) (hx : x.Bound n) (E : Reservations x i)
    (p : Actor) (d : Bool) :
    ∃ l, Fits E.book l ∧ Realizes ((base x i d).move p) i d l := by
  let a := name false d 0
  have he := h.inj hx E
  let T (U : Set Actor) := E.batch a U ∅
  have go (U : Set Actor) (q : Actor) (ne : q ∉ U) :
      (T U).pc q = .ask (.use i (.reserve (E.role q) (E.arg q))) (E.cont q) := by
    simp only [T,Reservations.batch,put_pc,Reservations.advance,ite_eq_right ne,E.ready]
  have progress (U : Set Actor) (q : Actor) (ne : q ∉ U) :
      (T U).move q = T (insert q U) := E.apply_one he _ _ _ ne
  have initial : T ∅ = base x i d := by simp [T,Reservations.batch,Reservations.advance,a,base,full]
  have reach (U : Finset Actor) (hu : p ∉ U) :
      let S : Set Actor := insert p (↑U : Set Actor)
      (T S).Bound n ∧ (∃ c, Position (T S) i d c) ∧
        ∀ l, Realizes (T S) i d l → Realizes ((base x i d).move p) i d l := by
    induction U using Finset.induction_on with
    | empty =>
      have ht : (T ∅).Bound n := by rw [initial]; exact hx
      have hp : Position (T ∅) i d ∅ := by rw [initial]; exact h.basePos d
      have ne : p ∉ (∅ : Set Actor) := by simp
      simp only [coe_empty,← progress _ p ne,← initial]
      exact ⟨ht.next _,⟨_,hp.add ht (go _ _ ne)⟩,fun _ => id⟩
    | @insert q U hq ih =>
      simp only [mem_insert,not_or] at hu
      obtain ⟨ht,⟨c,hc⟩,hr⟩ := ih hu.2
      have ne : q ∉ insert p (↑U : Set Actor) := by simp [Ne.symm hu.1,hq]
      simp only [coe_insert,Set.insert_comm p q,←progress _ _ ne]
      exact ⟨ht.next _,⟨_,hc.add ht (go _ _ ne)⟩,fun l hl =>
        hr l (Realizes.pre (go _ _ ne) (at_res ..) hl)⟩
  have hv := reach (univ.erase p) (notMem_erase _ _)
  have heq : insert p (↑(univ.erase p) : Set Actor) = Set.univ := by ext; simp
  rw [heq] at hv
  obtain ⟨ht,⟨c,hc⟩,hr⟩ := hv
  obtain ⟨l,hl,hreal⟩ := hc.exists_label ht
  have eb := hc.start
  simp only [T,Reservations.batch,get_put,Set.image_univ,here,State.live.injEq] at eb
  exact ⟨l,by rw [← eb.2.2.1] at hl; exact hl,hr l hreal⟩

end Verify

end TruthMines.Results.Nonrobust
