module

public import TruthMines.Results.Nonrobust.Classification

/-!
# Stopping all processes at their reservations
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}

structure Reservations (x : Run K I R V) (i : I) where
  role : Actor → Actor
  arg : Actor → Label
  cont : Actor → Reply → Words K I R V
  ready : ∀ p, x.pc p = .ask (.use i (.reserve (role p) (arg p))) (cont p)

namespace Reservations

variable (E : Reservations x i)

def item (p : Actor) := (E.role p,E.arg p)
def book : Book := Set.range E.item

def advance (a : Actor) (U : Set Actor) : Run K I R V :=
  {x with pc := fun p => if p ∈ U then E.cont p (offer K a (E.role p)) else x.pc p}

def batch (a : Actor) (U : Set Actor) (s : Marks) : Run K I R V :=
  put (E.advance a U) i (.live a Set.univ (E.item '' U) s)

theorem apply_one (he : Injective E.role) (a : Actor) (s : Marks) (U : Set Actor)
    (hp : p ∉ U) :
    (E.batch a U s).move p = E.batch a (insert p U) s := by
  have hx : (E.advance a U).pc p =
      .ask (.use i (.reserve (E.role p) (E.arg p))) (E.cont p) := by
    simp only [advance,ite_eq_right hp,E.ready]
  have no : ¬ Reserved (E.item '' U) (E.role p) := by
    rintro ⟨b,j,hj,h⟩
    exact hp (he (congrArg Prod.fst h) ▸ hj)
  unfold batch
  rw [put_moved hx]
  simp only [applyOp,ite_eq_right no,Set.image_insert_eq]
  congr 1
  simp only [advance,Config.mk.injEq,true_and]
  funext j
  by_cases h : j = p
  · subst j; simp
  · simp [h]

theorem complete (he : Injective E.role) (a : Actor) (s : Marks) (p : Actor) :
    ∃ l, (put x i (.live a Set.univ ∅ s)).run (p :: l) =
      put (E.advance a Set.univ) i (.live a Set.univ E.book s) := by
  have reach (U : Finset Actor) (hu : p ∉ U) :
      ∃ l, (put x i (.live a Set.univ ∅ s)).run (p :: l) =
        E.batch a (insert p (↑U : Set Actor)) s := by
    induction U using Finset.induction_on with
    | empty =>
      have e : E.batch a ∅ s = put x i (.live a Set.univ ∅ s) := by
        simp [batch,advance]
      exact ⟨[],by rw [←e,run_cons,run_nil,E.apply_one he _ _ _ (by simp),coe_empty]⟩
    | @insert q U hq ih =>
      simp only [mem_insert,not_or] at hu
      obtain ⟨l,hl⟩ := ih hu.2
      refine ⟨l ++ [q],?_⟩
      rw [← List.cons_append,run_append,hl,run_cons,run_nil,coe_insert,Set.insert_comm p q]
      exact E.apply_one he _ _ _ (by simp [Ne.symm hu.1,hq])
  obtain ⟨l,hl⟩ := reach (univ.erase p) (notMem_erase _ _)
  have he : insert p (↑(univ.erase p) : Set Actor) = Set.univ := by ext; simp
  rw [he,batch,Set.image_univ] at hl
  exact ⟨l,hl⟩

theorem all_reserved (he : Injective E.role) (r : Actor) : Reserved E.book r := by
  obtain ⟨p,rfl⟩ := Finite.surjective_of_injective he r
  exact ⟨E.arg p,p,rfl⟩

theorem duplicate (ne : p ≠ q) (e : E.role p = E.role q) (a : Actor) (s : Marks) :
    ((put x i (.live a Set.univ ∅ s)).move p).move q =
      put {x with pc := update (update x.pc p (E.cont p (offer K a (E.role p)))) q (E.cont q (false,0))}
        i .broken := by
  rw [swap_ops x (E.ready p) (E.ready q) ne]
  have h : ¬ Reserved ∅ (E.role p) := by simp [Reserved]
  simp only [applyOp,ite_eq_right h,has_insert,←e,true_or,ite_true,fail]

end Reservations

end TruthMines.Results.Nonrobust
