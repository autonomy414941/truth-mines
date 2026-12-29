module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.CubicSymmetry
import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Dispersion
import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.RadialIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The exact axial Maxwell coefficient in four dimensions

A cubic average removes the directional numerator. Rescaling spatial
momentum by the time separation leaves an integrable radial majorant on
the expanding Brillouin zones. The resulting coefficient is 1 / π².
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped Real

private def rescaledKernel (n : ℕ) (p : Fin 3 → ℝ) : ℝ :=
  (n : ℝ) * zone.indicator (reduced n) (scalePoint n p)

private theorem rescaled_measurable (n : ℕ) : Measurable (rescaledKernel n) := by
  have hm : Measurable (reduced n) := by
    unfold reduced maxwellTimeBase
    have hs := continuous_spatialSymbol.measurable
    fun_prop
  exact measurable_const.mul
    ((hm.indicator (show MeasurableSet zone from measurableSet_Icc)).comp
      (show Continuous (scalePoint n) by unfold scalePoint; fun_prop).measurable)

private theorem rescaled_limit (p : Fin 3 → ℝ) :
    Tendsto (fun n => rescaledKernel n p) atTop
      (𝓝 ((1 / 2 : ℝ) * (radius p * Real.exp (-radius p)))) := by
  have hd : Tendsto (fun n => Real.sqrt (4 + spatialSymbol (scalePoint n p))) atTop (𝓝 2) := by
    have h := ((tendsto_const_nhds (x := (4 : ℝ))).add (tendsto_symbol_zero p)).sqrt
    have hs : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hs] at h
    exact h
  have hv := ((scaled_symbol p).div hd (by norm_num)).mul (dispersion_limit p)
  rw [show (1 / 2 : ℝ) * (radius p * Real.exp (-radius p)) =
    radius p / 2 * Real.exp (-radius p) from by ring]
  refine hv.congr' ?_
  filter_upwards [eventually_zone p] with n hn
  rw [rescaledKernel, Set.indicator_of_mem hn, reduced, Pi.div_apply]
  ring

private theorem rescaled_bound (n : ℕ) (p : Fin 3 → ℝ) :
    ‖rescaledKernel n p‖ ≤ radius p * Real.exp (-(1 / (8 * π) * radius p)) := by
  have hr := radius_nonneg p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [rescaledKernel, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  unfold rescaledKernel
  by_cases hp : scalePoint n p ∈ zone
  · rw [Set.indicator_of_mem hp, reduced, ← mul_assoc, ← mul_div_assoc]
    have hs := spatialSymbol_nonneg (scalePoint n p)
    have hq := maxwellTimeBase_pos hs
    have hd : 1 ≤ Real.sqrt (4 + spatialSymbol (scalePoint n p)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith only [hs]
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul ?_ (dispersion_bound p hn hp) (by positivity) hr
    exact (div_le_self (by positivity) hd).trans (symbol_bounds p hn hp).2
  · rw [Set.indicator_of_notMem hp, mul_zero, norm_zero]
    positivity

private theorem rescaled_integral (n : ℕ) :
    (∫ p, rescaledKernel n p) = (n : ℝ) ^ 4 * ∫ p in zone, reduced n p := by
  unfold rescaledKernel scalePoint
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _
    (Nat.cast_nonneg n), integral_indicator (show MeasurableSet zone from measurableSet_Icc)]
  simp only [Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  ring

/-- The continuum coefficient for a spatial plaquette observed along
the time direction. Momentum space is normalized by (2π)⁻³. -/
theorem free_axial_limit :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * freeMaxwellAxialPropagator n)
      atTop (𝓝 (1 / π ^ 2)) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := rescaledKernel) (f := fun p => (1 / 2 : ℝ) * (radius p * Real.exp (-radius p)))
    (fun p => radius p * Real.exp (-(1 / (8 * π) * radius p)))
    (fun n => (rescaled_measurable n).aestronglyMeasurable)
    (radius_integrable (by positivity))
    (fun n => Eventually.of_forall (rescaled_bound n))
    (Eventually.of_forall rescaled_limit)
  rw [integral_const_mul, radius_integral] at h
  have he : ((2 * π) ^ 3)⁻¹ * (2 / 3) * (1 / 2 * (24 * π)) = 1 / π ^ 2 := by
    field_simp
    ring
  rw [← he]
  refine (h.const_mul (((2 * π) ^ 3)⁻¹ * (2 / 3))).congr fun n => ?_
  rw [rescaled_integral, propagator_reduced]
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
