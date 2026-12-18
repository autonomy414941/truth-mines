module

public import TruthMines.CycleAgreement.Cycle

/-!
# The sequential table for unrestricted reuse of each port
-/

@[expose] public noncomputable section

namespace TruthMines.CycleAgreement

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects

variable {k : ℕ} {V : Type}

/-- Each entry permanently stores the first proposal and the first reply. -/
abbrev Cache (k : ℕ) (V : Type) := Port k → Option (V × V)

def reply (c : Cache k V) (i : Port k) (v : V) : V :=
  match c i with
  | some (_,x) => x
  | none => match c (succ i) with
    | none => v
    | some (w,_) => w

def put (c : Cache k V) (i : Port k) (v : V) : Cache k V :=
  if c i = none then update c i (some (v,reply c i v)) else c

def cache : History (Port k) V → Cache k V
  | [] => fun _ => none
  | (i,v) :: h => put (cache h) i v

def cyclic (k : ℕ) (V : Type) : Table (Port k) V :=
  fun h a => reply (cache h) a.1 a.2

variable {h : History (Port k) V} {i j : Port k} {v x : V}

theorem cache_repeat (hi : cache h i = some (v,x)) (w : V) :
    cache ((i,w) :: h) = cache h := by simp [cache,put,hi]

theorem cache_keep (hi : cache h i = some (v,x)) (j : Port k) (w : V) :
    cache ((j,w) :: h) i = some (v,x) := by
  by_cases e : i = j
  · subst j; rwa [cache_repeat hi]
  · simp [cache,put]; split <;> simp [e,hi]

theorem cache_seen (hi : cache h i = some (v,x)) :
    (i,v) ∈ h ∧ x ∈ answers (cyclic k V) h := by
  induction h with
  | nil => simp [cache] at hi
  | cons a h ih =>
    obtain ⟨j,w⟩ := a
    by_cases ne : i = j
    · subst j
      cases g : cache h i with
      | none =>
        have he : w = v ∧ reply (cache h) i w = x := by simpa [cache,put,g] using hi
        rw [answers]
        exact ⟨List.mem_cons.mpr (.inl (by rw [he.1])),mem_insert.mpr (.inl he.2.symm)⟩
      | some z =>
        rw [cache_repeat (show cache h i = some (z.1,z.2) from g)] at hi
        exact ⟨List.mem_cons_of_mem _ (ih hi).1,by rw [answers]; exact mem_insert_of_mem (ih hi).2⟩
    · have h' : cache h i = some (v,x) := by
        rw [cache,put] at hi
        split at hi
        · rwa [update_of_ne ne] at hi
        · exact hi
      exact ⟨List.mem_cons_of_mem _ (ih h').1,by rw [answers]; exact mem_insert_of_mem (ih h').2⟩

def Supported (c : Cache k V) (s : Finset V) : Prop :=
  ∀ v ∈ s, ∃ i x, c i = some (v,x)

theorem supported (h : History (Port k) V) : Supported (cache h) (answers (cyclic k V) h) := by
  induction h with
  | nil => intro v hv; simp [answers] at hv
  | cons a h ih =>
    obtain ⟨i,w⟩ := a
    intro v hv
    have old (hv : v ∈ answers (cyclic k V) h) :
        ∃ j x, cache ((i,w) :: h) j = some (v,x) := by
      obtain ⟨j,x,hx⟩ := ih _ hv
      exact ⟨j,x,cache_keep hx i w⟩
    rw [answers] at hv
    rcases mem_insert.mp hv with rfl|e
    · change ∃ j x, cache ((i,w) :: h) j = some (reply (cache h) i w,x)
      cases hi : cache h i with
      | some z =>
        apply old
        simpa [cyclic,reply,hi] using (cache_seen
          (show cache h i = some (z.1,z.2) from hi)).2
      | none =>
        cases hj : cache h (succ i) with
        | some z => exact ⟨succ i,z.2,by
            simpa [reply,hi,hj] using cache_keep (show cache h (succ i) = some (z.1,z.2) from hj) i w⟩
        | none => exact ⟨i,w,by simp [cache,put,reply,hi,hj]⟩
    · exact old e

end TruthMines.CycleAgreement
