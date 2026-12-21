module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeUniqueness
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Scalar spectral measures of the common continuous spacetime calculus

The positive measure is constructed by real Riesz–Markov. Applying the real
representation separately to real and imaginary parts recovers the entire complex
matrix coefficient, which need not be real at a nonzero spatial displacement.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

open MeasureTheory
open scoped CompactlySupported ComplexOrder CStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Regard a real continuous test as a complex-valued function on the spectral box. -/
def realLift (f : C(SpectralBox, ℝ)) : C(SpectralBox, ℂ) :=
  ⟨fun p => (f p : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private theorem realLift_add (f g : C(SpectralBox, ℝ)) :
    realLift (f+g) = realLift f + realLift g := by
  ext p
  exact Complex.ofReal_add _ _

private theorem realLift_smul (r : ℝ) (f : C(SpectralBox, ℝ)) :
    realLift (r • f) = (r : ℂ) • realLift f := by
  ext p
  exact Complex.ofReal_mul _ _

private theorem selfAdjoint_realLift (f : C(SpectralBox, ℝ)) : IsSelfAdjoint (realLift f) := by
  ext p
  exact Complex.conj_ofReal _

/-- The actual positive vector state on real continuous spectral tests. -/
def vectorState (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] Op) (x : H) :
    C_c(SpectralBox, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ {
    toFun := fun f => (inner ℂ x (Φ (realLift f.toContinuousMap) x)).re
    map_add' := by
      intro f g
      change (inner ℂ x (Φ (realLift (f.toContinuousMap + g.toContinuousMap)) x)).re = _
      rw [realLift_add, map_add]
      simp [inner_add_right]
    map_smul' := by
      intro r f
      change (inner ℂ x (Φ (realLift (r • f.toContinuousMap)) x)).re = _
      rw [realLift_smul, map_smul]
      simp only [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul]
  } (by
    intro f hf
    have hn : 0 ≤ realLift f.toContinuousMap := fun p => Complex.zero_le_real.mpr (hf p)
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (map_nonneg Φ hn)).re_inner_nonneg_right x)

/-- Finite positive scalar spectral measure, including for the zero physical vector. -/
def vectorMeasure (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] Op) (x : H) : Measure SpectralBox :=
  RealRMK.rieszMeasure (vectorState Φ x)

instance (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] Op) (x : H) : IsFiniteMeasure (vectorMeasure Φ x) := by
  unfold vectorMeasure
  infer_instance

private theorem integral_realLift (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] Op) (x : H)
    (f : C(SpectralBox, ℝ)) :
    integralFunctional (vectorMeasure Φ x) (realLift f) = inner ℂ x (Φ (realLift f) x) := by
  rw [integralFunctional_apply]
  calc
    _ = ((∫ p, f p ∂(vectorMeasure Φ x) : ℝ) : ℂ) := integral_ofReal
    _ = ((inner ℂ x (Φ (realLift f) x)).re : ℂ) := congrArg Complex.ofReal
      (RealRMK.integral_rieszMeasure (vectorState Φ x) (CompactlySupportedContinuousMap.continuousMapEquiv f))
    _ = _ := ((selfAdjoint_realLift f).map Φ).isSymmetric.coe_re_inner_self_apply x

/-- The integral of every complex continuous test is the full complex matrix coefficient. -/
theorem integral_vectorMeasure (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] Op) (x : H) (g : C(SpectralBox, ℂ)) :
    (∫ p, g p ∂(vectorMeasure Φ x)) = inner ℂ x (Φ g x) := by
  let r : C(SpectralBox, ℝ) := ⟨fun p => (g p).re, Complex.continuous_re.comp g.continuous⟩
  let i : C(SpectralBox, ℝ) := ⟨fun p => (g p).im, Complex.continuous_im.comp g.continuous⟩
  have split : g = realLift r + Complex.I • realLift i := by
    ext p
    change g p = ((g p).re : ℂ) + Complex.I * ((g p).im : ℂ)
    simpa only [mul_comm] using (Complex.re_add_im (g p)).symm
  rw [← integralFunctional_apply]
  calc
    _ = integralFunctional (vectorMeasure Φ x) (realLift r + Complex.I • realLift i) :=
      congrArg (integralFunctional _) split
    _ = inner ℂ x (Φ (realLift r + Complex.I • realLift i) x) := by
      simp only [map_add, map_smul, add_apply, smul_apply,
        inner_add_right, inner_smul_right, integral_realLift, smul_eq_mul]
    _ = _ := congrArg (fun f : C(SpectralBox, ℂ) => inner ℂ x (Φ f x)) split.symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
