module

public import TruthMines.Results.SixTermProgressions.Statement
import TruthMines.Results.SixTermProgressions.Asymptotic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solutions for large sets of integers without six-term arithmetic progressions
-/

open Filter Finset

namespace TruthMines.Results.SixTermProgressions

/-- A six-term construction with binary loss coefficient strictly below five. -/
public theorem six_term_lower : Claim.six_term_lower := by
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

end TruthMines.Results.SixTermProgressions
