/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatKernelMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The heat equation for the Euclidean Gaussian

The genuine spatial Laplacian (Mathlib's Laplacian of a map on an inner
product space) agrees with the ordinary positive-time derivative of the
normalized Gaussian.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory InnerProductSpace
open scoped NNReal Topology RealInnerProductSpace Laplacian

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The scalar coefficient in the spatial derivative of the heat kernel. -/
def heatSlope (t : ℝ) : ℝ := -(2*t)⁻¹

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatKernel_hasFDerivAt {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (heatKernel t) ((heatSlope t * heatKernel t x) • innerSL ℝ x) x := by
  have hQ := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (-(4*t)⁻¹)
  have hE := hQ.exp.const_smul (heatFactor E t)
  convert hE using 1
  · rfl
  · ext v
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul, heatKernel, gaussian, heatSlope]
    field_simp [ht.ne']
    ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem fderiv_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    fderiv ℝ (heatKernel t) x = (heatSlope t * heatKernel t x) • innerSL ℝ x :=
  (heatKernel_hasFDerivAt ht x).fderiv

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatKernel_second_apply {t : ℝ} (ht : 0 < t) (x u v : E) :
    iteratedFDeriv ℝ 2 (heatKernel t) x ![u,v] =
      heatKernel t x * ((heatSlope t)^2 * ⟪x,u⟫ * ⟪x,v⟫ + heatSlope t * ⟪u,v⟫) := by
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  have hD : fderiv ℝ (heatKernel (E := E) t) = fun y =>
      (heatSlope t * heatKernel t y) • innerSL ℝ y := funext (fderiv_heatKernel ht)
  change fderiv ℝ (fderiv ℝ (heatKernel t)) x u v = _
  rw [hD]
  have hK := (heatKernel_hasFDerivAt ht x).const_smul (heatSlope t)
  have h := hK.smul (innerSL ℝ (E := E)).hasFDerivAt
  change (fderiv ℝ (((heatSlope t • heatKernel (E := E) t) •
    (⇑(innerSL ℝ (E := E)))) : E → (E →L[ℝ] ℝ)) x) u v = _
  rw [h.fderiv]
  simp only [Pi.smul_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerSL_apply_apply]
  change heatSlope t * heatKernel t x * ⟪u,v⟫ + heatSlope t * (heatSlope t * heatKernel t x * ⟪x,u⟫) * ⟪x,v⟫ = _
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian is given by the trace of the actual Hessian. -/
theorem laplacian_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    ((Δ (heatKernel (E := E) t) : E → ℝ)) x =
      heatKernel t x * ((heatSlope t)^2 * ‖x‖^2 + heatSlope t * (Module.finrank ℝ E : ℝ)) := by
  let B := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (heatKernel (E := E) t) B]
  simp only [heatKernel_second_apply ht]
  have hB (i : Fin (Module.finrank ℝ E)) : ⟪B i,B i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, B.orthonormal.norm_eq_one i, one_pow]
  simp only [hB, mul_one]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp_rw [mul_assoc (heatSlope t ^ 2), ← sq]
  rw [← Finset.mul_sum, B.sum_sq_inner_left, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_fin, nsmul_eq_mul]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatFactor_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatFactor E) ((-(Module.finrank ℝ E : ℝ)/(2*t))*heatFactor E t) t := by
  let p : ℝ := (Module.finrank ℝ E : ℝ)/2
  have hpos : 0 < 4*Real.pi*t := by positivity
  have hL : HasDerivAt (fun u : ℝ => 4*Real.pi*u) (4*Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4*Real.pi)
  have hR := (Real.hasDerivAt_rpow_const (x := 4*Real.pi*t) (p := p)
      (Or.inl hpos.ne')).comp t hL
  have hI := hR.inv (Real.rpow_pos_of_pos hpos p).ne'
  convert hI using 1
  · rfl
  · change _ = -(p * (4*Real.pi*t)^(p-1)*(4*Real.pi)) / ((4*Real.pi*t)^p)^2
    rw [Real.rpow_sub_one hpos.ne']
    unfold heatFactor
    change (-(Module.finrank ℝ E : ℝ)/(2*t))*((4*Real.pi*t)^p)⁻¹ = _
    field_simp [ht.ne', Real.pi_ne_zero, (Real.rpow_pos_of_pos hpos p).ne']
    dsimp [p]
    ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The time derivative equals the actual spatial Laplacian on positive times. -/
theorem heatKernel_hasDerivAt_time {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => heatKernel s x) (((Δ (heatKernel (E := E) t) : E → ℝ)) x) t := by
  have hL : HasDerivAt (fun s : ℝ => 4*s) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4:ℝ)
  have hQ := (hL.inv (by positivity : (4*t:ℝ) ≠ 0)).neg.mul_const (‖x‖^2)
  have h := (heatFactor_hasDerivAt (E := E) ht).mul hQ.exp
  convert h using 1
  · rfl
  · rw [laplacian_heatKernel ht]
    simp only [heatKernel, gaussian, heatSlope, Pi.neg_apply, Pi.inv_apply]
    field_simp [ht.ne']
    ring

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
