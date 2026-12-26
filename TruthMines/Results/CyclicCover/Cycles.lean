module

public import TruthMines.Results.CyclicCover.Cover

/-! Arrange the selected coordinates as cyclic intervals, separately for
each edge. The total weight condition guarantees coverage. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset
noncomputable section

variable {s n L : ℕ}

theorem intervals (w : Fin s → ℕ) (A : Finset (Fin s)) :
    ∃ a : Fin s → ℕ, ∀ t < ∑ i ∈ A, w i, ∃ i ∈ A, a i ≤ t ∧ t < a i + w i := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j A hj ih =>
    obtain ⟨a,ha⟩ := ih
    let N := ∑ i ∈ A, w i
    refine ⟨Function.update a j N, fun t ht => ?_⟩
    rw [sum_insert hj] at ht
    by_cases h : t < N
    · obtain ⟨i,hi,hu,hv⟩ := ha t h
      have hne : i ≠ j := by rintro rfl; exact hj hi
      exact ⟨i,mem_insert_of_mem hi, by simpa [hne] using And.intro hu hv⟩
    · refine ⟨j,mem_insert_self _ _, ?_⟩
      rw [Function.update_self]
      exact ⟨not_lt.mp h, by rwa [add_comm]⟩

def start (e : Edge s n L) : Fin s → ℕ :=
  (intervals (fun i => weight n (e.val i)) univ).choose

def twist (e : Edge s n L) (i : Fin s) : ℕ := L - start e i

theorem hits (e : Edge s n L) (t : Fin L) :
    ∃ i, (t.val + twist e i) % L < weight n (e.val i) := by
  obtain ⟨i,_,h₁,h₂⟩ := (intervals (fun i => weight n (e.val i)) univ).choose_spec
    t.val (t.isLt.trans_le e.property)
  change start e i ≤ t.val at h₁
  change t.val < start e i + weight n (e.val i) at h₂
  refine ⟨i, ?_⟩
  rw [twist, show t.val + (L - start e i) = (t.val - start e i) + L by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

end
end TruthMines.Results.CyclicCover
