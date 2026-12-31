/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Comparison of integrals on coordinate overlaps

For an injective actual chart transition whose derivative has a
uniform positive absolute determinant lower bound, the
nonnegative source integral is at most the inverse determinant
bound times the target integral. The argument is the native
Jacobian change-of-variables formula and applies equally to
finite-energy compact tests and to the nonnegative tail
integrals before their finiteness has been established.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem lintegral_overlap_le {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ:Measure E) [Measure.IsAddHaarMeasure μ]
    {s:Set E} (hs:MeasurableSet s) {f:E→E} {f':E→E→L[ℝ]E}
    (hF:∀ x∈s,HasFDerivWithinAt f (f' x) s x) (hinj:InjOn f s)
    {d:ℝ} (hd:0<d) (hdet:∀ x∈s,d≤|(f' x).det|) (G:E→ℝ≥0∞):
    (∫⁻ x in s,G (f x) ∂μ)≤(ENNReal.ofReal d)⁻¹*(∫⁻ x in f '' s,G x ∂μ) :=by
  let q:=ENNReal.ofReal d
  have hq:q≠0:=by unfold q;positivity
  have hqT:q≠∞:=ENNReal.ofReal_ne_top
  have h:(q*(∫⁻ x in s,G (f x) ∂μ))≤∫⁻ x in f '' s,G x ∂μ:=by
    rw [←lintegral_const_mul' q _ hqT,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hF hinj G]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=μ) hs] with x hx
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hdet x hx)) (by positivity)
  have hh:=mul_le_mul_of_nonneg_left h (show 0≤q⁻¹ by positivity)
  rw [←mul_assoc,ENNReal.inv_mul_cancel hq hqT,one_mul] at hh
  exact hh

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
