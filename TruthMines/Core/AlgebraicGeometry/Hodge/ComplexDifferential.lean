module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexScalar
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.HodgeWeights
import Mathlib.Tactic.Module

/-!
# Holomorphic and antiholomorphic parts of real covectors

This general tangent-space construction is shared by the torus Dolbeault
differential and by the Chern connection on arbitrary complex manifolds.
It uses the existing complex structure acting on real tangent vectors.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.DerivativeTypes

open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge

noncomputable section

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- Holomorphic part of a real-linear map of the complex tangent spaces. -/
@[expose]
public def plusPart (B : E →L[ℝ] F) : E →L[ℝ] F :=
  (1/2 : ℂ) • (B - Complex.I • B.comp (Slots.J E))

/-- Antiholomorphic part of a real-linear map of the complex tangent spaces. -/
@[expose]
public def minusPart (B : E →L[ℝ] F) : E →L[ℝ] F :=
  (1/2 : ℂ) • (B + Complex.I • B.comp (Slots.J E))

/-- The holomorphic part commutes with the tangent complex structure. -/
public theorem plusPart_J (B : E →L[ℝ] F) (v : E) :
    plusPart B (Complex.I • v) = Complex.I • plusPart B v := by
  have hI : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [plusPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, Slots.J_apply, hI, map_neg,
    smul_neg, sub_neg_eq_add, smul_sub, smul_smul]
  module_nf
  rw [Complex.I_sq]
  module

/-- The antiholomorphic part reverses the imaginary unit. -/
public theorem minusPart_J (B : E →L[ℝ] F) (v : E) :
    minusPart B (Complex.I • v) = -Complex.I • minusPart B v := by
  have hI : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [minusPart, smul_apply, add_apply, ContinuousLinearMap.comp_apply, Slots.J_apply, hI,
    map_neg, smul_neg, smul_add, smul_smul]
  module_nf
  rw [Complex.I_sq]
  module

/-- The holomorphic and antiholomorphic parts recover the original map. -/
public theorem sum_parts (B : E →L[ℝ] F) : plusPart B + minusPart B = B := by
  ext v
  simp only [plusPart, minusPart, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    Slots.J_apply]
  module

/-- The holomorphic part is complex-linear. -/
public theorem plusPart_complex_smul (B : E →L[ℝ] F) (c : ℂ) (v : E) :
    plusPart B (c • v) = c • plusPart B v := by
  rw [complex_smul_components c v, map_add, map_smul, map_smul, plusPart_J]
  exact (complex_smul_components c (plusPart B v)).symm

/-- The antiholomorphic part is complex-antilinear. -/
public theorem minusPart_complex_smul (B : E →L[ℝ] F) (c : ℂ) (v : E) :
    minusPart B (c • v) = (starRingEnd ℂ) c • minusPart B v := by
  rw [complex_smul_components c v, map_add, map_smul, map_smul, minusPart_J]
  simpa only [Complex.conj_re, Complex.conj_im, neg_smul, smul_neg, neg_one_smul] using
    (complex_smul_components ((starRingEnd ℂ) c) (minusPart B v)).symm

/-- Evaluation of the shared holomorphic projection on a real tangent vector. -/
@[simp] public theorem plusPart_apply (B : E →L[ℝ] F) (v : E) :
    plusPart B v = (1/2 : ℂ) • (B v - Complex.I • B (Complex.I • v)) := by
  simp only [plusPart, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, Slots.J_apply]

end
end TruthMines.Core.AlgebraicGeometry.Hodge.DerivativeTypes
