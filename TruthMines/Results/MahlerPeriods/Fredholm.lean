module

public import TruthMines.Results.MahlerPeriods.Statement
public import TruthMines.Results.MahlerPeriods.Subseries
import Mathlib.Analysis.Analytic.OfScalars

/-!
# The full Fredholm series

For each q ≥ 2 the sum F(z) of z^(q^n) satisfies F(z) = z + F(z^q).
Eliminating the inhomogeneous term gives the polynomial relation
required in the definition of a Mahler function. This supplies explicit
Mahler values transcendental over the whole field of curve periods.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Topology Polynomial Finset FormalMultilinearSeries
open scoped ENNReal NNReal Classical

variable {q b : ℕ}

private def coeffs (q : ℕ) (k : ℕ) : ℂ :=
  if k ∈ Set.range (fun n : ℕ => q ^ n) then 1 else 0

private theorem series (hq : 1 < q) :
    HasFPowerSeriesOnBall (fredholm q) (ofScalars ℂ (coeffs q)) 0 ((1 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨le_radius_of_bound _ 1 ?_, by norm_num, ?_⟩
  · intro n
    rw [ofScalars_norm]
    unfold coeffs
    split <;> simp
  · intro z hz
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, NNReal.coe_one] at hz
    rw [zero_add]
    simp only [apply_eq_pow_smul_coeff, smul_eq_mul, coeff_ofScalars]
    apply (Function.Injective.hasSum_iff (Nat.pow_right_injective hq) ?_).mp
    · have h (k : ℕ) : coeffs q (q ^ k) = 1 :=
        ite_eq_left (Set.mem_range_self k)
      simpa only [Function.comp_def, h, mul_one, fredholm] using (Gaps.summable_powers hq hz).hasSum
    · intro k hk
      simp only [coeffs, ite_eq_right hk, mul_zero]

theorem fredholm_analytic (hq : 1 < q) : AnalyticOnNhd ℂ (fredholm q) (Metric.ball 0 1) := by
  simpa only [Metric.eball_coe, NNReal.coe_one] using (series hq).analyticOnNhd

theorem fredholm_equation (hq : 1 < q) {z : ℂ} (hz : ‖z‖ < 1) :
    fredholm q z = z + fredholm q (z ^ q) := by
  unfold fredholm
  rw [(Gaps.summable_powers hq hz).tsum_eq_zero_add]
  simp only [pow_zero, pow_one, pow_succ' q, pow_mul]

theorem isMahler_fredholm (hq : 1 < q) : IsMahler q (fredholm q) := by
  let P (i : ℕ) : Polynomial qbar := if i = 0 then X ^ q else if i = 1 then -(X ^ q + X) else X
  refine ⟨hq, ⟨_, (series hq).hasFPowerSeriesAt, ?_⟩, (fredholm_analytic hq).meromorphicOn,
    3, P, ⟨2, by decide, by simp [P]⟩, ?_⟩
  · intro n
    rw [coeff_ofScalars]
    unfold coeffs
    split <;> simp
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz' : ‖z ^ q‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
    simp only [sum_range_succ, sum_range_zero, zero_add, P]
    norm_num
    rw [pow_two q, pow_mul, fredholm_equation hq hz, fredholm_equation hq hz']
    ring

/-- At every reciprocal integer argument 1/b in the disk we obtain
a Mahler value transcendental over all curve periods. -/
theorem fredholm_value (hq : 1 < q) (hb : 1 < b) :
    MahlerValue (fredholm q (b : ℂ)⁻¹) ∧
      Transcendental Curves.periodField (fredholm q (b : ℂ)⁻¹) := by
  have he : (((b : qbar)⁻¹ : qbar) : ℂ) = (b : ℂ)⁻¹ := by
    rw [IntermediateField.coe_inv, show ((b : qbar) : ℂ) = (b : ℂ) from map_natCast qbar.val b]
  have hz := Gaps.norm_inv_lt_one hb
  refine ⟨⟨q, fredholm q, (b : qbar)⁻¹, isMahler_fredholm hq, he.symm ▸ hz,
    fredholm_analytic hq _ ?_, congrArg _ he⟩, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, he]
    exact hz
  · simpa only [sparseValue, Set.indicator_univ, fredholm] using
      sparseValue_transcendental hq hb Set.infinite_univ

end TruthMines.MahlerPeriods
