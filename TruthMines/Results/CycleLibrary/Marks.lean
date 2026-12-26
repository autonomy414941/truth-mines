module

public import TruthMines.Results.CycleLibrary.Forks

/-!
# Delivering every silent mark with a prescribed first actor
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {P I R V D E : Type} {S : Set ℕ} {x y : Run P S I R V D} {i j : I}
  {p q : P} {k m : ℕ} {A W : Finset P} {z z' : Page}
variable {a : P → Name} {t : P → E}
namespace Opening
variable (o : Opening A x i a)

def partialCode (B : Set P) : Run P S I R V D :=
  {x with pc := fun p => if p ∈ B then o.next p (0,false,∅) else x.pc p}

def stage (a : P → Name) (p : P) (B : Set P) :=
  if Set.InjOn a B then Page.live (a p) (a '' B) ∅ ∅ else .dead

def atSet (p : P) (B : Set P) :=
  put (o.partialCode B) i (stage a p B)

theorem first (hp : p ∈ A) : x.move p = o.atSet p {p} := by
  have hh := put_moved (o.ready p hp) (get x i)
  rw [put_get,o.fresh] at hh
  rw [hh]
  simp only [atSet,stage,Set.injOn_singleton,ite_true,Set.image_singleton,act]
  congr 1
  simp only [change,partialCode,Config.mk.injEq,true_and]
  funext j
  by_cases hj : j = p
  · subst j; simp
  · simp [hj]

theorem add {B : Set P} (hq : q ∉ B) (ha : q ∈ A) :
    (o.atSet p B).move q = o.atSet p (insert q B) := by
  have hx : (o.partialCode B).pc q = .ask (.use i (.job (.mark (a q)))) (o.next q) := by
    simp [partialCode,hq,o.ready q ha]
  unfold atSet
  rw [put_moved hx]
  have e : (act S (.mark (a q)) (stage a p B)).2 = (false,∅) := by
    unfold stage; split
    · simp only [act]; split <;> rfl
    · rfl
  have hu : (act S (.mark (a q)) (stage a p B)).1 = stage a p (insert q B) := by
    simp only [stage,Set.injOn_insert hq,Set.image_insert_eq]
    by_cases h : Set.InjOn a B
    · simp [h,act]; split <;> simp_all [failed]
    · simp [h,failed]
  rw [hu,e]
  congr 1
  simp only [partialCode,change,Config.mk.injEq,true_and]
  funext j
  by_cases h : j = q
  · subst j; simp
  · simp [h]

theorem all (hp : p ∈ A) :
    ∃ l, Only A l ∧ (x.move p).run l = o.atSet p A := by
  have reach (U : Finset P) (hu : p ∉ U) (sub : U ⊆ A) :
      ∃ l, Only A l ∧ (x.move p).run l = o.atSet p (insert p (↑U : Set P)) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨[],Only.nil _,by simp [o.first hp]⟩
    | @insert q U hq ih =>
      simp only [mem_insert,not_or] at hu
      obtain ⟨l,hO,hl⟩ := ih hu.2 ((subset_insert ..).trans sub)
      have ha := sub (mem_insert_self q U)
      refine ⟨l ++ [q],?_,?_⟩
      · intro j hj
        rcases List.mem_append.mp hj with h | h
        · exact hO _ h
        · simpa [List.mem_singleton.mp h] using ha
      rw [run_append,hl,run_cons,run_nil,coe_insert,Set.insert_comm p q]
      exact o.add (by simp [Ne.symm hu.1,hq]) ha
  obtain ⟨l,hl,e⟩ := reach (A.erase p) (notMem_erase _ _) (erase_subset ..)
  have he : insert p (↑(A.erase p) : Set P) = ↑A := by rw [←coe_insert,insert_erase hp]
  exact ⟨l,hl,by rwa [he] at e⟩

theorem bounded (hx : x.Bound k) (B : Set P) (hs : B ⊆ ↑A) : (o.partialCode B).Bound k := by
  intro p
  have hh := hx p
  simp only [partialCode]; split
  next h => rw [o.ready p (hs h)] at hh; obtain ⟨_,u,f⟩ := hh; exact (f _).mono u.le
  · exact hh

include o in
theorem inj (h : Fork A W x t) (hx : x.Bound k) : Set.InjOn a ↑A := by
  by_contra hn
  obtain ⟨p,hp,q,hq,ne⟩ := h.diff
  obtain ⟨l,hl,le⟩ := o.all hp
  obtain ⟨r,hr,re⟩ := o.all hq
  have bad := (h.apart _ hp _ hq ne).reach hl hr
  rw [le,re] at bad
  simp only [atSet,stage,ite_eq_right hn] at bad
  obtain ⟨j,hj,_,_⟩ := h.observers.two p q
  have hy := o.bounded hx A (Set.Subset.refl _)
  exact bad.same hj (h.observers.inside hj) (hy j) rfl rfl

end Opening

theorem Fork.small [Fintype P] (h : Fork A W x t) (hx : x.Bound k) : A.card ≤ n := by
  obtain ⟨i,a,⟨o⟩⟩ := h.opens hx
  rw [←card_image_of_injOn (o.inj h hx)]
  exact card_le_univ _

end TruthMines.Results.CycleLibrary
