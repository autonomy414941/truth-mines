module

public import TruthMines.Results.Witsenhausen.Problem

/-!
# A common observation interval for two first-stage outputs

When d = |u−v| ≤ D, both observation densities are large on an interval
of length 1/D starting at the midpoint. This retains the Gaussian tail
prefactor, which is essential to the second asymptotic term.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace TruthMines.Results.Witsenhausen

private lemma exp_neg_one_lower : 1 / 4 ≤ exp (-1) := by
  rw [show (-1 : ℝ) = -1 / 2 + -1 / 2 by norm_num, exp_add]
  nlinarith [add_one_le_exp (-1 / 2)]

private lemma floor_density {d D y m : ℝ} (hD : 1 ≤ D) (hd : d ≤ D)
    (hy : |y - m| ≤ d / 2 + 1 / D) :
    exp (-(d^2) / 8) / 12 ≤ gaussianPDFReal m 1 y := by
  have hD0 : 0 < D := by linarith
  have hdD : d * (1 / D) ≤ 1 := by rw [← mul_div_assoc, mul_one]; exact (div_le_one hD0).mpr hd
  have hinv : (1 / D)^2 ≤ 1 := by
    have h := (div_le_one hD0).mpr hD
    nlinarith [show 0 ≤ 1 / D by positivity]
  have hx : (y - m)^2 ≤ (d / 2 + 1 / D)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have he : -(d^2) / 8 + -1 ≤ -((y - m)^2) / 2 := by
    linarith only [hx, hdD, hinv]
  rw [normal_formula]
  calc
    _ = 1 / 3 * (exp (-(d^2) / 8) * (1 / 4)) := by ring
    _ ≤ 1 / 3 * exp (-(d^2) / 8 + -1) := by
      rw [exp_add]
      gcongr
      exact exp_neg_one_lower
    _ ≤ _ := mul_le_mul normal_factor_lower (exp_le_exp.mpr he) (by positivity) (by positivity)

private def term (g : ℝ → ℝ) (u y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal u 1 y) * ENNReal.ofReal ((u - g y)^2)

private lemma risk_formula {g : ℝ → ℝ} (hg : Measurable g) (u : ℝ) :
    risk g u = ∫⁻ y, term g u y := by
  exact normal_integral (by fun_prop) u one_ne_zero

private lemma interval_pointwise (g : ℝ → ℝ) {u v D y : ℝ} (hD : 1 ≤ D)
    (hd : |u - v| ≤ D) (hy : y ∈ Icc ((u+v)/2) ((u+v)/2 + 1/D)) :
    ENNReal.ofReal (|u-v|^2 * exp (-(|u-v|^2) / 8) / 24) ≤ term g u y + term g v y := by
  obtain ⟨hl, hr⟩ := hy
  have ha := le_abs_self (u-v)
  have hb := neg_le_abs (u-v)
  have hu := floor_density (y := y) (m := u) hD hd (by rw [abs_le]; constructor <;> linarith)
  have hv := floor_density (y := y) (m := v) hD hd (by rw [abs_le]; constructor <;> linarith)
  unfold term
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_add (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hs : |u-v|^2 ≤ 2 * ((u - g y)^2 + (v - g y)^2) := by
    rw [sq_abs]; nlinarith [sq_nonneg (u+v-2*g y)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (u-g y)),
    mul_le_mul_of_nonneg_right hv (sq_nonneg (v-g y)),
    mul_le_mul_of_nonneg_right hs (exp_pos (-(|u-v|^2)/8)).le]

lemma overlap {g : ℝ → ℝ} (hg : Measurable g) {u v D : ℝ} (hD : 1 ≤ D)
    (hd : |u - v| ≤ D) :
    ENNReal.ofReal (|u-v|^2 * exp (-(|u-v|^2) / 8) / (24 * D)) ≤ risk g u + risk g v := by
  let I := Icc ((u+v)/2) ((u+v)/2 + 1/D)
  let c := |u-v|^2 * exp (-(|u-v|^2) / 8) / 24
  have hc : 0 ≤ c := by unfold c; positivity
  have hm : Measurable (term g u) :=
    (measurable_gaussianPDFReal _ _).ennreal_ofReal.mul (by fun_prop)
  rw [risk_formula hg, risk_formula hg, ← lintegral_add_left hm]
  calc
    _ = ∫⁻ _y : ℝ in I, ENNReal.ofReal c := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hc]
      unfold c
      congr 1
      ring
    _ ≤ _ := by
      rw [← lintegral_indicator (show MeasurableSet I from measurableSet_Icc)]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ I
      · rw [indicator_of_mem hy]
        exact interval_pointwise g hD hd hy
      · rw [indicator_of_notMem hy]
        exact bot_le

end TruthMines.Results.Witsenhausen
