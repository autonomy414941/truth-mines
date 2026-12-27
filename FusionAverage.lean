module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Source-averaged losses for the fused two-plane conditional integral

Local word losses can exceed the all-angle modulus. In a fixed-mark
replacement the new value on the mark is independent of the old
configuration. This makes it possible to use the first moment of the
loss coefficient, even for an arbitrary new rotation. The integration
is with respect to the full good-cap source measure.
-/

@[expose] public section
namespace FusionAverage
open MeasureTheory

/-- In the unmarked coordinates the full chord is below the clip. -/
theorem unmarked {u a : ℝ} (hu : 0 ≤ u) (ha : a ≤ 0.089) :
    0.025 * u ≤ 0.02208 * u + 0.092 * u - a * u := by
  nlinarith only [mul_le_mul_of_nonneg_right ha hu, hu]

private theorem corr {e : ℝ} (he : 0.00000378 ≤ e) :
    0.87*e ≤ e - 0.000151 * Real.sqrt (2*e) - 0.000000038 := by
  have h := Real.sq_sqrt (show 0 ≤ 2*e by linarith)
  nlinarith only [h, he, sq_nonneg (Real.sqrt (2*e) - 0.00275)]

private theorem corrFar {e : ℝ} (he : 0.00006 ≤ e) :
    0.97*e ≤ e - 0.000151 * Real.sqrt (2*e) - 0.000000038 := by
  have h := Real.sq_sqrt (show 0 ≤ 2*e by linarith)
  nlinarith only [h, he, sq_nonneg (Real.sqrt (2*e) - 0.0109)]

set_option maxHeartbeats 600000 in
/-- No independence assumption on the variables l, t, a or d. The
quantity e measures the new rotation against the filling. -/
theorem mark {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l t d a : Ω → ℝ} {e : ℝ}
    (he : 0.00000378 ≤ e)
    (hl : Integrable l μ) (ht : Integrable t μ) (hd : Integrable d μ)
    (ha : Integrable a μ) (hal : Integrable (fun y => a y*l y) μ)
    (coef : ∀ᵐ y ∂μ, 0 ≤ a y ∧ a y ≤ 0.089)
    (mean : ∫ y, a y ∂μ ≤ 0.010) (dev : ∫ y, d y ∂μ ≤ 0.000000038)
    (low : e - 0.000151*Real.sqrt (2*e) - 0.000000038 ≤ ∫ y, l y ∂μ)
    (near : e ≤ 0.00006 → ∀ᵐ y ∂μ, t y = l y ∧ 0 ≤ d y ∧ l y ≤ 1.5*e+3*d y)
    (far : 0.00006 ≤ e → ∀ᵐ y ∂μ, 0.000033 ≤ t y ∧ l y ≤ 1.58*e) :
    0.075 * min e 0.000035 + 0.005*e ≤
      ∫ y, (0.02208*l y + 0.092*t y - a y*l y) ∂μ := by
  have hint : Integrable (fun y => 0.02208*l y + 0.092*t y) μ :=
    (hl.const_mul 0.02208).add (ht.const_mul 0.092)
  rw [integral_sub hint hal,
    integral_add (hl.const_mul 0.02208) (ht.const_mul 0.092), integral_const_mul, integral_const_mul]
  have he0 : 0 ≤ e := by linarith
  have me := mul_le_mul_of_nonneg_left mean he0
  rcases le_total e 0.00006 with h|h
  · have hs := near h
    have hp : (∫ y, t y ∂μ) = ∫ y, l y ∂μ :=
      integral_congr_ae (hs.mono fun _ x => x.1)
    have hw : (∫ y, a y*l y ∂μ) ≤ ∫ y, (1.5*e)*a y + 0.267*d y ∂μ := by
      refine integral_mono_ae hal ((ha.const_mul (1.5*e)).add (hd.const_mul 0.267)) ?_
      filter_upwards [hs, coef] with y hy cy
      nlinarith only [mul_le_mul_of_nonneg_left hy.2.2 cy.1,
        mul_le_mul_of_nonneg_right cy.2 hy.2.1]
    rw [integral_add (ha.const_mul (1.5*e)) (hd.const_mul 0.267),
      integral_const_mul, integral_const_mul] at hw
    nlinarith only [he, me, hw, hp, (corr he).trans low, dev, min_le_left e (0.000035 : ℝ)]
  · have hs := far h
    have hp : (0.000033 : ℝ) ≤ ∫ y, t y ∂μ := by
      have v := integral_mono_ae (integrable_const (0.000033 : ℝ)) ht
        (hs.mono fun _ x => x.1)
      simpa using v
    have hw : (∫ y, a y*l y ∂μ) ≤ ∫ y, (1.58*e)*a y ∂μ := by
      refine integral_mono_ae hal (ha.const_mul (1.58*e)) ?_
      filter_upwards [hs, coef] with y hy cy
      nlinarith only [mul_le_mul_of_nonneg_left hy.2 cy.1]
    rw [integral_const_mul] at hw
    nlinarith only [h, me, hw, hp, (corrFar h).trans low, min_le_right e (0.000035 : ℝ)]

end FusionAverage

