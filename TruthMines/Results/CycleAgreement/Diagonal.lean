module

public import TruthMines.Results.CycleAgreement.Reads

/-!
# Equivalence on the diagonal, including three ports and two decisions
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects

variable {k : ℕ} {V : Type}

theorem oneCall {f : Table (Port k) V} (h : DLSA f k) : OneCall f := by
  intro u run nd
  clear nd
  let a := fun i => (i,u i)
  refine ⟨answers f (run.map a),h.bound _,?_⟩
  intro i p e
  constructor
  · obtain ⟨t,rfl⟩ := e
    induction t with
    | nil => exact mem_insert_self _ _
    | cons j t ih => exact mem_insert_of_mem ih
  · rcases h.valid (p.map a) (a i) with eq|⟨b,hb,eq⟩
    · exact ⟨i,List.mem_cons_self ..,eq⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      exact ⟨j,List.mem_cons_of_mem _ hj,eq⟩

/-- The table is a deterministic linearizable (k+1,k)-set agreement
specification. Any solution of that task on port indices can supply
the only task instance needed to implement the specification.
The table works over arbitrary proposal alphabets. -/
theorem diagonal_proof (k : ℕ) (hk : 2 ≤ k) (V : Type) :
    DLSA (cyclic k V) k ∧ OneCall (cyclic k V) ∧
      ∀ (s : Schedule k) (x : Call k → V), s.Implements x := by
  have h := dlsa k (by omega) V
  refine ⟨h,oneCall h,fun s x => ⟨s.has_answers (by omega),
    fun _ e => Schedule.realize _ e,?_⟩⟩
  intro a r e H w
  rw [funext e.answer]
  exact Schedule.serial e.legal H w x

end TruthMines.Results.CycleAgreement
