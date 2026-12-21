module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.CompactlySupported

/-!
# Compactly supported real C¹ tests and the integral of a directional derivative

This is the common unbundled test predicate used in the planar and three-dimensional
Dirichlet spectral packages. The support condition deliberately uses an arbitrary set:
the existing theorems do not assume the set is open. The directional cancellation is a
consequence of Mathlib's Haar-measure integration by parts, with the other factor constant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TruthMines.Core.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real C¹ test with compact support contained in a specified (not necessarily open) set. -/
def IsC1TestOn (Ω : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

namespace IsC1TestOn

variable {Ω : Set E} {φ : E → ℝ}

theorem continuous_fderiv_apply (hφ : IsC1TestOn Ω φ) (v : E) :
    Continuous (fun x => fderiv ℝ φ x v) :=
  (hφ.1.continuous_fderiv one_ne_zero).clm_apply continuous_const

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

theorem integrable (hφ : IsC1TestOn Ω φ) : Integrable φ μ :=
  hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1

theorem integrable_fderiv (hφ : IsC1TestOn Ω φ) (v : E) :
    Integrable (fun x => fderiv ℝ φ x v) μ :=
  (hφ.continuous_fderiv_apply v).integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ v)

theorem integrable_sq (hφ : IsC1TestOn Ω φ) : Integrable (fun x => (φ x)^2) μ := by
  apply (hφ.1.continuous.pow 2).integrable_of_hasCompactSupport
  simpa [pow_two] using hφ.2.1.mul_right (f' := φ)

theorem integrable_fderiv_sq (hφ : IsC1TestOn Ω φ) (v : E) :
    Integrable (fun x => (fderiv ℝ φ x v)^2) μ := by
  apply ((hφ.continuous_fderiv_apply v).pow 2).integrable_of_hasCompactSupport
  simpa [pow_two] using (hφ.2.1.fderiv_apply ℝ v).mul_right (f' := fun x => fderiv ℝ φ x v)

omit [IsFiniteMeasureOnCompacts μ] in
/-- Green's directional integration by parts. Only the test factor needs compact support.
Mathlib's unrestricted theorem supplies the identity; all three integrability conditions
follow from C¹ regularity and the compact test support. -/
theorem integral_mul_fderiv [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hφ : IsC1TestOn Ω φ) {g : E → ℝ} (hg : ContDiff ℝ 1 g) (v : E) :
    (∫ x, g x * fderiv ℝ φ x v ∂μ) = -(∫ x, fderiv ℝ g x v * φ x ∂μ) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  · exact (hg.continuous.mul (hφ.continuous_fderiv_apply v)).integrable_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ v).mul_left
  · exact (hg.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  · exact fun x _ => hg.differentiable one_ne_zero x
  · exact fun x _ => hφ.1.differentiable one_ne_zero x

omit [IsFiniteMeasureOnCompacts μ] in
/-- On any finite-dimensional real normed space with additive Haar measure, directional
derivatives of compactly supported C¹ tests have zero integral. -/
theorem integral_fderiv_eq_zero [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hφ : IsC1TestOn Ω φ) (v : E) : ∫ x, fderiv ℝ φ x v ∂μ = 0 := by
  simpa using hφ.integral_mul_fderiv (μ := μ) (g := fun _ : E => (1 : ℝ)) contDiff_const v

end IsC1TestOn
end TruthMines.Core.Analysis
