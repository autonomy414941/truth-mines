module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

/-! # Even sign vectors in dimension seven -/

@[expose] public section

namespace TruthMines.Results.BorsukEightDimensionalCover

/-- A sign vector whose set of negative entries has even cardinality. -/
abbrev EvenSign := {s : Fin 7 → Bool // (∑ i, if s i then 1 else 0 : ℕ) % 2 = 0}

def signAt (s : EvenSign) (i : Fin 7) : ℝ := if s.val i then -1 else 1

theorem evenSign_card : Fintype.card EvenSign = 64 := by decide

/-- Match all prescribed signs except possibly at the designated coordinate. -/
theorem exists_even_orientation (x : Fin 7 → ℝ) (j : Fin 7) :
    ∃ s : EvenSign, (∀ k, k ≠ j → signAt s k * x k = |x k|) ∧
      |x j| = |signAt s j * x j| := by
  classical
  let n : ℕ := ∑ k ∈ Finset.univ.erase j, if x k < 0 then 1 else 0
  let s (k : Fin 7) := if k = j then decide (n % 2 = 1) else decide (x k < 0)
  have hs : (∑ i, if s i then 1 else 0 : ℕ) % 2 = 0 := by
    have hr : (∑ k ∈ Finset.univ.erase j, if s k then 1 else 0 : ℕ) = n := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [s, (Finset.mem_erase.mp hk).1]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hr]
    simp only [s, ite_true, decide_eq_true_eq]
    split <;> omega
  refine ⟨⟨s, hs⟩, ?_, ?_⟩
  · intro k hkj
    by_cases hk : x k < 0
    · simp [signAt, s, hkj, hk, abs_of_neg hk]
    · simp [signAt, s, hkj, hk, abs_of_nonneg (le_of_not_gt hk)]
  · cases h : s j <;> simp [signAt, h]

end TruthMines.Results.BorsukEightDimensionalCover
