module

public import TruthMines.Results.Nonrobust.Forks

/-!
# Delivering marks in any order, with or without intervening solo work
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}

structure Opening (x : Run K I R V) (i : I) (f : Actor → Actor) where
  start : get x i = .fresh
  next : Actor → Reply → Words K I R V
  ready : ∀ p, x.pc p = .ask (.use i (.mark (f p))) (next p)

namespace Opening
variable {f : Actor → Actor} (o : Opening x i f)

def after : Run K I R V := {x with pc := fun p => o.next p (false,0)}

theorem shorter (h : x.Bound (n+1)) : o.after.Bound n := by
  intro p
  have hh := h p
  rw [o.ready p] at hh
  exact hh.tail _

theorem bounded (h : x.Bound n) : o.after.Bound n := by
  intro p
  have hh := h p
  rw [o.ready p] at hh
  obtain ⟨k,le,hk⟩ := hh
  exact (hk _).mono le.le

def held (y : Run K I R V) (A : Set Actor) : Run K I R V :=
  {y with pc := fun p => if p ∈ A then y.pc p else .ask (.use i (.mark (f p))) (o.next p)}

def stage {f : Actor → Actor} (p : Actor) (A : Set Actor) (c : Book) (s : Marks) :=
  if Set.InjOn f A then State.live (f p) (f '' A) c s else State.broken

def partialRun (y : Run K I R V) (p : Actor) (A : Set Actor) (c : Book) (s : Marks) :=
  put (o.held y A) i (stage (f := f) p A c s)

theorem first (p : Actor) :
    x.move p = o.partialRun o.after p {p} ∅ ∅ := by
  rw [moved (o.ready p)]
  unfold partialRun held stage put after
  simp only [Set.injOn_singleton,ite_true,Set.image_singleton,Call.eval]
  have h : applyOp K (.mark (f p)) (get x i) = (State.live (f p) {f p} ∅ ∅,false,0) := by
    rw [o.start]; rfl
  simp only [Config.mk.injEq]
  constructor
  · exact congrArg (fun z => Memory.mk (K := hom K I R V) (update x.mem.cells i z) x.mem.regs x.mem.logs)
      (congrArg Prod.fst h)
  · funext j
    by_cases hj : j = p
    · subst j; simp only [update_self,Set.mem_singleton_iff,ite_true]; exact congrArg (o.next p) (congrArg Prod.snd h)
    · simp [hj,o.ready]

theorem add (y : Run K I R V) {A : Set Actor} (hq : q ∉ A)
    (hy : y.pc q = o.next q (false,0)) :
    (o.partialRun y p A c s).move q = o.partialRun y p (insert q A) c s := by
  have hx : (o.held y A).pc q = .ask (.use i (.mark (f q))) (o.next q) := ite_eq_right hq
  unfold partialRun
  rw [put_moved hx]
  have e : (applyOp K (.mark (f q)) (stage (f := f) p A c s)).2 = (false,0) := by
    unfold stage; split; exact sameMark _ _ _ _ _; rfl
  have hu : (applyOp K (.mark (f q)) (stage (f := f) p A c s)).1 =
      stage (f := f) p (insert q A) c s := by
    simp only [stage,Set.injOn_insert hq,Set.image_insert_eq]
    by_cases h : Set.InjOn f A
    · simp [h,applyOp]; split <;> simp_all [fail]
    · simp [h,fail]
  rw [hu,e]
  congr 1
  simp only [held,Config.mk.injEq,true_and]
  funext j
  by_cases h : j = q
  · subst j; simp [hy]
  · simp [h]

theorem complete (y : Run K I R V)
    (hy : ∀ q, q ≠ p → y.pc q = o.next q (false,0)) (c : Book) (s : Marks) :
    ∃ l, (o.partialRun y p {p} c s).run l =
      put y i (if Injective f then .live (f p) Set.univ c s else .broken) := by
  have reach (U : Finset Actor) (hu : p ∉ U) :
      ∃ l, (o.partialRun y p {p} c s).run l = o.partialRun y p (insert p (↑U : Set Actor)) c s := by
    induction U using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert q U hq ih =>
      simp only [mem_insert,not_or] at hu
      obtain ⟨l,hl⟩ := ih hu.2
      refine ⟨l ++ [q],?_⟩
      rw [run_append,hl,run_cons,run_nil,coe_insert,Set.insert_comm p q]
      exact o.add _ (by simp [Ne.symm hu.1,hq]) (hy _ (Ne.symm hu.1))
  obtain ⟨l,hl⟩ := reach (univ.erase p) (notMem_erase _ _)
  have he : insert p (↑(univ.erase p) : Set Actor) = Set.univ := by ext; simp
  have all : o.held y Set.univ = y := by simp [held]
  simp only [he,partialRun,all,stage,Set.injOn_univ] at hl
  refine ⟨l,?_⟩
  refine hl.trans ?_
  split
  next h => rw [Set.image_univ,Set.range_eq_univ.mpr (Finite.surjective_of_injective h)]
  · rfl

end Opening

end TruthMines.Results.Nonrobust
