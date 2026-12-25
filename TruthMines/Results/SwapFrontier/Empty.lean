module

public import TruthMines.Results.SwapFrontier.Model

/-!
# The boundary case with no objects

If k ≥ n, each process just returns its input on its first step.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

def direct (n : ℕ) : Protocol n 0 (ℕ × Bool) where
  initial := fun _ => 0
  start := fun _ v => (v,false)
  next := fun _ x => .internal (x.1,true)
  output := fun _ x => if x.2 then some x.1 else none

theorem direct_state (u : Fin n → ℕ) (w : List (Fin n)) (i : Fin n) :
    ((direct n).run u w).pc i = (u i,decide (i ∈ w)) := by
  induction w using List.reverseRecOn with
  | nil => simp [Protocol.run,Protocol.first,direct]
  | append_singleton w j ih =>
    rw [Protocol.append]
    by_cases ne : i = j
    · subst j
      rw [Protocol.step,ih]
      by_cases h : i ∈ w
      · simp [direct,h] at ih ⊢
        exact ih
      simp [direct,h]
    rw [Protocol.other _ _ ne,ih]
    simp [ne]

theorem direct_result (u : Fin n → ℕ) (w : List (Fin n)) (i : Fin n) (d : ℕ) :
    (direct n).result u w i = some d ↔ i ∈ w ∧ u i = d := by
  unfold Protocol.result
  rw [direct_state]
  simp [direct]

theorem zero_objects (h : n ≤ k) : Possible n 0 k := by
  refine ⟨_,direct n,?_,?_⟩
  · intro u w
    refine ⟨univ.image u,card_image_le.trans (by simpa using h),?_⟩
    intro a b _ i d out
    obtain ⟨hi,rfl⟩ := (direct_result ..).mp out
    exact ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,i,hi,rfl⟩
  intro u w i
  exact ⟨1,u i,(direct_result ..).mpr ⟨by simp,rfl⟩⟩

end TruthMines.Results.SwapFrontier
