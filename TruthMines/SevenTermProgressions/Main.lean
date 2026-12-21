module

public import TruthMines.SevenTermProgressions.Asymptotic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large sets of integers without seven-term progressions

Lower bound towards [Erdős problem 142](https://www.erdosproblems.com/142).
The logarithm in the exponent and the exponential both have base two.
-/

@[expose] public section

open Filter Finset

namespace TruthMines.SevenTermProgressions

/-- For every sufficiently large `N` there are at least
`N / 2 ^ (3.813 * (log₂ N)^(1/3))` integers in `[1,N]` with no
nonconstant seven-term arithmetic progression. -/
theorem seven_term_lower :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
      (∀ a r : ℕ, (∀ i : ℕ, i < 7 → a + i * r ∈ A) → r = 0) ∧
      (N : ℝ) ≤ (A.card : ℝ) *
        (2 : ℝ) ^ ((3813 / 1000 : ℝ) * (Real.logb 2 N) ^ (1 / 3 : ℝ)) := by
  filter_upwards [eventually_gt_atTop 0, size_limit.eventually cost_eventually,
    exponent_eventually] with N hN hcost hexp
  obtain ⟨A,hA,hfree,hl⟩ := finite_bound hN (size N) (size_upper hN)
  refine ⟨A,hA,hfree,?_⟩
  have hd : 0 < (denominator : ℝ) := by
    exact_mod_cast (show 0 < denominator by decide +kernel)
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have h : (denominator : ℝ)^(size N) * N ≤
      (numerator : ℝ)^(size N) * (overhead (size N) : ℝ) * #A := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ (show 0 < (denominator : ℝ)^(size N) by positivity)
  have hc := hcost.trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply (h.trans (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq
  unfold root
  ring

end TruthMines.SevenTermProgressions
