module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2GeodesicMidpointMeasure

/-!
# Weyl class integration for the actual normalized Haar measure on SU(2)

The half trace is the cosine of the conjugacy angle. Use the established
unit-ball Haar pushforward, radial integration in dimension three, and
the substitution `r = sin (θ / 2)`. No new Haar or lattice type is introduced.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

open _root_.MeasureTheory Set

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- Normalized real trace of a matrix in the existing compact group `SUN 2`. -/
def halfTrace (U : SUN 2) : ℝ := U.1.trace.re / 2

theorem continuous_halfTrace : Continuous halfTrace := by
  unfold halfTrace
  exact (Complex.continuous_re.comp
    (continuous_subtype_val.matrix_trace : Continuous (fun U : SUN 2 => U.1.trace))).div_const _

private theorem radial_ball_integral (f : ℝ → ℝ) :
    (∫ u in Metric.ball (0 : E₃) 1, f ‖u‖ ∂volume) =
      (4 * Real.pi) * ∫ r in (0 : ℝ)..1, r^2 * f r := by
  let g := (Iio (1 : ℝ)).indicator f
  have hBall : (∫ u in Metric.ball (0 : E₃) 1, f ‖u‖ ∂volume) = ∫ u : E₃, g ‖u‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext u
    by_cases hu : ‖u‖ < 1 <;> simp [g, Metric.mem_ball, dist_zero_right, hu]
  have hInterval : (∫ r in Ioi (0 : ℝ), r^2 * g r) =
      ∫ r in (0 : ℝ)..1, r^2 * f r := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext r
    by_cases h0 : 0 < r <;> by_cases h1 : r < 1 <;> simp [g, h0, h1]
  have hv : (volume : Measure E₃).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal, show 0 ≤ Real.pi * 4 / 3 by positivity]
  rw [hBall, integral_fun_norm_addHaar (volume : Measure E₃) g, hv]
  have hd : Module.finrank ℝ E₃ = 3 := by simp
  rw [hd]
  simp only [Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hInterval]
  ring

private theorem radial_to_angle (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ r in (0 : ℝ)..1, r^2 * Real.sqrt (1-r^2) * f (1-2*r^2)) =
      (1 / 8) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (Real.cos θ) := by
  let h (r : ℝ) := r^2 * Real.sqrt (1-r^2) * f (1-2*r^2)
  let s (θ : ℝ) := Real.sin (θ/2)
  let ds (θ : ℝ) := Real.cos (θ/2) / 2
  have hh : Continuous h := by dsimp [h]; fun_prop
  have hds : Continuous ds := by dsimp [ds]; fun_prop
  have hs (θ : ℝ) : HasDerivAt s (ds θ) θ := by
    have a := (Real.hasDerivAt_sin (θ/2)).comp θ ((hasDerivAt_id' θ).div_const 2)
    have hd : ds θ = Real.cos (θ / 2) * (1 / 2) := by dsimp [ds]; ring
    rw [hd]
    exact a
  have heq := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
    (g := h) (fun θ _ => hs θ) hds.continuousOn hh
  have h0 : s 0 = 0 := by simp [s]
  have h1 : s Real.pi = 1 := Real.sin_pi_div_two
  rw [h0, h1] at heq
  change (∫ r in (0 : ℝ)..1, h r) = _
  rw [← heq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  have hc : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ/2)^2 := by
    nth_rw 1 [show θ = θ/2 + θ/2 by ring]
    rw [Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  have hsin : Real.sin θ = 2 * Real.sin (θ/2) * Real.cos (θ/2) := by
    nth_rw 1 [show θ = θ/2 + θ/2 by ring]
    rw [Real.sin_add]
    ring
  have hroot : Real.sqrt (1 - Real.sin (θ/2)^2) = Real.cos (θ/2) := by
    rw [show 1 - Real.sin (θ/2)^2 = Real.cos (θ/2)^2 by
      linarith only [Real.sin_sq_add_cos_sq (θ/2)], Real.sqrt_sq hc]
  simp only [Function.comp_apply, h, s, ds, hroot, ← hcos, hsin]
  ring

/-- The exact normalized Weyl class-integration law for a continuous test of
the half trace, using the canonical `sunHaar 2`. -/
theorem integral_halfTrace_sunHaar (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ g : SUN 2, f (halfTrace g) ∂(sunHaar 2) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (Real.cos θ) := by
  have hF : AEStronglyMeasurable (fun g : SUN 2 => f (halfTrace g)) (sunHaar 2) :=
    (hf.comp continuous_halfTrace).aestronglyMeasurable
  rw [integral_sunHaar_two_eq_unitBall_integral hF]
  simp only [smul_eq_mul]
  have hcongr :
      (∫ u in Metric.ball (0 : E₃) 1,
        Real.sqrt (1-‖u‖^2) * f (halfTrace ((su2OfUnitBall u)^2))) =
      ∫ u in Metric.ball (0 : E₃) 1, Real.sqrt (1-‖u‖^2) * f (1-2*‖u‖^2) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro u hu
    have e := (su2GeodesicMidpoint_sq_su2OfUnitBall hu).2
    have ht : halfTrace ((su2OfUnitBall u)^2) = 1-2*‖u‖^2 := by
      unfold halfTrace
      linarith only [e]
    dsimp only
    rw [ht]
  rw [hcongr, radial_ball_integral (fun r => Real.sqrt (1-r^2) * f (1-2*r^2))]
  have hAssoc :
      (∫ r in (0 : ℝ)..1, r^2 * (Real.sqrt (1-r^2) * f (1-2*r^2))) =
      ∫ r in (0 : ℝ)..1, r^2 * Real.sqrt (1-r^2) * f (1-2*r^2) := by
    simp only [mul_assoc]
  rw [hAssoc, radial_to_angle f hf]
  field_simp [Real.pi_ne_zero]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
