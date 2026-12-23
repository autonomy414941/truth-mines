module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial approximation after the square map
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone

open scoped NNReal ENNReal
open Polynomial Filter

private theorem even_partial (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ℂ) (m : ℕ) :
    ∃ P : ℂ[X], ∀ z : ℂ, 2 * P.eval (z ^ 2) =
      p.partialSum m (r * z) + p.partialSum m (r * -z) := by
  induction m with
  | zero => exact ⟨0, by simp [FormalMultilinearSeries.partialSum]⟩
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih
    have hs (v : ℂ) : p.partialSum (m+1) v = p.partialSum m v + v^m * p.coeff m := by
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff]
      rfl
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨P + C (r ^ m * p.coeff m) * X ^ k, fun z => ?_⟩
      rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, mul_add, hP, hs, hs,
        mul_neg, Even.neg_pow (show Even m from ⟨k, hk⟩), mul_pow, ← pow_mul,
        show 2 * k = m by omega]
      ring
    · refine ⟨P, fun z => ?_⟩
      rw [hP, hs, hs, mul_neg, Odd.neg_pow (show Odd m from ⟨k, hk⟩)]
      ring

/-- Approximate a radial contraction of an even analytic function by a polynomial in
the square. An absolute error of one suffices for the exponential separation argument. -/
theorem exists_even_approx {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (he : ∀ z : ℂ, ‖z‖ < 1 → f (-z) = f z) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ P : ℂ[X], ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f (r * z) - P.eval (z^2)‖ ≤ 1 := by
  obtain ⟨s, hrs, hs⟩ := exists_between hr'
  obtain ⟨t, hst, ht⟩ := exists_between hs
  let S : ℝ≥0 := ⟨s, (hr.trans hrs).le⟩
  let T : ℝ≥0 := ⟨t, ((hr.trans hrs).trans hst).le⟩
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 (T : ℝ)) :=
    hf.mono (Metric.closedBall_subset_ball (show (T : ℝ) < 1 from ht))
  have hp := hd.hasFPowerSeriesOnBall (show 0 < T from (hr.trans hrs).trans hst)
  have hu := hp.tendstoUniformlyOn' (show (S : ℝ≥0∞) < (T : ℝ≥0∞) from
    ENNReal.coe_lt_coe.mpr (show S < T from hst))
  obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos).exists
  let p := cauchyPowerSeries f 0 (T : ℝ)
  obtain ⟨P, hP⟩ := even_partial p r m
  have small (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(r : ℂ) * z‖ < s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hz).trans_lt hrs
  have err (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖f (r * z) - p.partialSum m (r * z)‖ ≤ 1 := by
    have h := hm (r * z) (by rw [Metric.mem_ball, dist_zero_right]; exact small z hz)
    rw [sub_zero, dist_eq_norm] at h
    exact h.le
  refine ⟨P, fun z hz => ?_⟩
  have e := err (-z) (by rwa [norm_neg])
  rw [mul_neg, he _ ((small z hz).trans hs)] at e
  have bound := (norm_add_le _ _).trans (add_le_add (err z hz) e)
  rw [show f (r * z) - p.partialSum m (r * z) +
      (f (r * z) - p.partialSum m (-(r * z))) = 2 * (f (r * z) - P.eval (z^2)) by
    rw [mul_sub, hP, mul_neg]; ring, norm_mul, Complex.norm_ofNat] at bound
  linarith

end TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone
