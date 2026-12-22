module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionMatrixUnit
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Fourier terms for compact-group inversion

The term for a single irreducible block is the exact linear combination
of its Fourier matrix-unit kernels. Its pointwise value is the
dimension-weighted trace against the adjoint representation matrix.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Invert a single Fourier block, using the existing matrix-unit kernels. -/
def inverseFourierBlock (a : IrrepClass G) (A : IrrepCarrier a →L[ℂ] IrrepCarrier a) : C(G, ℂ) :=
  ∑ i, ∑ j, A (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i • scaledStarCoefficient a i j

/-- The standard basis used by the Haar Fourier matrices. -/
abbrev irrepCoordinateBasis (a : IrrepClass G) :=
  (EuclideanSpace.basisFun (Fin a.dimension) ℂ).toBasis

theorem inverseFourierBlock_apply (a : IrrepClass G) (A : IrrepCarrier a →L[ℂ] IrrepCarrier a)
    (g : G) :
    inverseFourierBlock a A g =
      (a.dimension : ℂ) * Matrix.trace
        (LinearMap.toMatrix (irrepCoordinateBasis a) (irrepCoordinateBasis a) A.toLinearMap *
          (a.representative.matrices g).1ᴴ) := by
  have hs : irrepCoefficientScale a * star (irrepCoefficientScale a) = (a.dimension : ℂ) := by
    simp only [irrepCoefficientScale, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg a.dimension : (0 : ℝ) ≤ a.dimension)
  have hterm (i j : Fin a.dimension) : scaledStarCoefficient a i j g =
      (a.dimension : ℂ) * star ((a.representative.matrices g).1 i j) := by
    change irrepCoefficientScale a * star (normalizedCoefficient a i j g) = _
    rw [normalizedCoefficient_apply, star_mul]
    calc
      _ = (irrepCoefficientScale a * star (irrepCoefficientScale a)) *
          star ((a.representative.matrices g).1 i j) := by ring
      _ = _ := by rw [hs]
  have hentry (i j : Fin a.dimension) :
      LinearMap.toMatrix (irrepCoordinateBasis a) (irrepCoordinateBasis a) A.toLinearMap i j =
        A (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i := by
    rw [LinearMap.toMatrix_apply]
    change (EuclideanSpace.basisFun (Fin a.dimension) ℂ).repr
      (A (EuclideanSpace.basisFun (Fin a.dimension) ℂ j)) i = _
    rfl
  simp only [inverseFourierBlock, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, hterm, Matrix.trace, Matrix.diag, Matrix.mul_apply, hentry,
    Matrix.conjTranspose_apply]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- The bounded linear evaluation at an actual irreducible Fourier block. -/
def fourierIrrepBlockCLM (a : IrrepClass G) : C(G, ℂ) →L[ℂ] (IrrepCarrier a →L[ℂ] IrrepCarrier a) :=
  LinearMap.mkContinuous
    { toFun := fun f => fourierIrrepBlock μ f a
      map_add' := fun f h => by
        apply ContinuousLinearMap.ext
        intro v
        simp only [add_apply, fourierIrrepBlock_apply,
          ContinuousMap.add_apply, add_smul]
        exact integral_add (integrable_fourierIrrep_apply μ f a v)
          (integrable_fourierIrrep_apply μ h a v)
      map_smul' := fun c f => by
        apply ContinuousLinearMap.ext
        intro v
        simp only [smul_apply, fourierIrrepBlock_apply, ContinuousMap.smul_apply,
          RingHom.id_apply, smul_eq_mul, mul_smul, integral_smul] }
    1 (fun f => by
      change ‖fourierIrrepBlock μ f a‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_fourierIrrepBlock_le μ f a)

@[simp] theorem fourierIrrepBlockCLM_apply (a : IrrepClass G) (f : C(G, ℂ)) :
    fourierIrrepBlockCLM μ a f = fourierIrrepBlock μ f a := rfl

variable [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ]

theorem fourierIrrepBlockCLM_inverseFourierBlock_self (a : IrrepClass G)
    (A : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    fourierIrrepBlockCLM μ a (inverseFourierBlock a A) = A := by
  classical
  have he (i j : Fin a.dimension) : fourierIrrepBlockCLM μ a (scaledStarCoefficient a i j) =
      irrepMatrixUnit a i j := by
    have h := congrArg (fun B : CompactDualLinf G => B a)
      (compactGroupFourierSymbol_scaledStarCoefficient μ a i j)
    simpa only [fourierIrrepBlockCLM_apply, compactGroupFourierSymbol_apply, lp.single_apply_self] using h
  simp only [inverseFourierBlock, map_sum, map_smul, he]
  exact irrepMatrixUnit_expansion a A

theorem fourierIrrepBlockCLM_inverseFourierBlock_ne {a b : IrrepClass G} (hba : b ≠ a)
    (A : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    fourierIrrepBlockCLM μ b (inverseFourierBlock a A) = 0 := by
  classical
  have he (i j : Fin a.dimension) : fourierIrrepBlockCLM μ b (scaledStarCoefficient a i j) = 0 := by
    have h := congrArg (fun B : CompactDualLinf G => B b)
      (compactGroupFourierSymbol_scaledStarCoefficient μ a i j)
    simpa only [fourierIrrepBlockCLM_apply, compactGroupFourierSymbol_apply,
      lp.single_apply_ne _ _ _ hba] using h
  simp only [inverseFourierBlock, map_sum, map_smul, he]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  change (A (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i) •
    (0 : IrrepCarrier b →L[ℂ] IrrepCarrier b) = 0
  exact smul_zero (M := ℂ) (A := IrrepCarrier b →L[ℂ] IrrepCarrier b) _

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
