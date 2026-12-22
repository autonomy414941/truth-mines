module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionAction
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# A single Fourier matrix unit is a genuine continuous kernel

The matrix-unit kernel is the complex conjugate of the corresponding
matrix entry times the dimension. Normalized coefficients absorb
one square root of the dimension into the entry.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G]

def irrepMatrixUnit (a : IrrepClass G) (i j : Fin a.dimension) :
    IrrepCarrier a →L[ℂ] IrrepCarrier a :=
  (Matrix.single i j (1 : ℂ)).toEuclideanLin.toContinuousLinearMap

theorem irrepMatrixUnit_entry (a : IrrepClass G) (i j k l : Fin a.dimension) :
    irrepMatrixUnit a i j (EuclideanSpace.basisFun (Fin a.dimension) ℂ l) k =
      if k = i ∧ l = j then 1 else 0 := by
  change (∑ p, Matrix.single i j (1 : ℂ) k p *
    (EuclideanSpace.basisFun (Fin a.dimension) ℂ l) p) = _
  rw [Finset.sum_eq_single l]
  · simp [EuclideanSpace.basisFun_apply, Matrix.single_apply, eq_comm]
  · intro p _ hp
    simp [EuclideanSpace.basisFun_apply, hp]
  · simp

theorem irrepOperator_ext_entries (a : IrrepClass G)
    {A B : IrrepCarrier a →L[ℂ] IrrepCarrier a}
    (h : ∀ i j : Fin a.dimension,
      A (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i =
        B (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i) : A = B := by
  have he : A.toLinearMap = B.toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin a.dimension) ℂ).toBasis.ext
    intro j
    apply (WithLp.linearEquiv 2 ℂ (Fin a.dimension → ℂ)).injective
    funext i
    exact h i j
  apply ContinuousLinearMap.ext
  intro v
  exact LinearMap.congr_fun he v

def scaledStarCoefficient (a : IrrepClass G) (i j : Fin a.dimension) : C(G, ℂ) :=
  irrepCoefficientScale a • star (normalizedCoefficient a i j)

theorem irrepMatrixUnit_expansion (a : IrrepClass G) (A : IrrepCarrier a →L[ℂ] IrrepCarrier a) :
    (∑ i, ∑ j, A (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i • irrepMatrixUnit a i j) = A := by
  apply irrepOperator_ext_entries
  intro k l
  let P₀ : IrrepCarrier a →ₗ[ℂ] ℂ :=
    (LinearMap.proj k).comp (WithLp.linearEquiv 2 ℂ (Fin a.dimension → ℂ)).toLinearMap
  let ev : (IrrepCarrier a →L[ℂ] IrrepCarrier a) →L[ℂ] ℂ :=
    P₀.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ (IrrepCarrier a)
      (EuclideanSpace.basisFun (Fin a.dimension) ℂ l))
  change ev (∑ i, ∑ j, A (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i •
    irrepMatrixUnit a i j) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  have he (i j : Fin a.dimension) : ev (irrepMatrixUnit a i j) =
      if k = i ∧ l = j then 1 else 0 := irrepMatrixUnit_entry a i j k l
  simp_rw [he]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ]

theorem fourierIrrepBlock_scaledStarCoefficient_entry (a b : IrrepClass G)
    (i j : Fin a.dimension) (k l : Fin b.dimension) :
    fourierIrrepBlock μ (scaledStarCoefficient a i j) b
      (EuclideanSpace.basisFun (Fin b.dimension) ℂ l) k =
      (irrepCoefficientScale a * (irrepCoefficientScale b)⁻¹) *
        ∫ g, normalizedCoefficient b k l g * star (normalizedCoefficient a i j g) ∂μ := by
  rw [fourierIrrepBlock_entry, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have hb : (b.representative.matrices g).1 k l =
      (irrepCoefficientScale b)⁻¹ * normalizedCoefficient b k l g := by
    rw [normalizedCoefficient_apply, ← mul_assoc,
      inv_mul_cancel₀ (irrepCoefficientScale_ne_zero b), one_mul]
  change (irrepCoefficientScale a * star (normalizedCoefficient a i j g)) *
    (b.representative.matrices g).1 k l = _
  rw [hb]
  ring

variable [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ]

theorem compactGroupFourierSymbol_scaledStarCoefficient [DecidableEq (IrrepClass G)]
    (a : IrrepClass G) (i j : Fin a.dimension) :
    compactGroupFourierSymbol μ (scaledStarCoefficient a i j) =
      lp.single ∞ a (irrepMatrixUnit a i j) := by
  apply lp.ext
  funext b
  by_cases hb : b = a
  · subst b
    simp only [compactGroupFourierSymbol_apply, lp.single_apply_self]
    apply irrepOperator_ext_entries
    intro k l
    rw [fourierIrrepBlock_scaledStarCoefficient_entry, normalizedPairIntegral_self,
      irrepMatrixUnit_entry, mul_inv_cancel₀ (irrepCoefficientScale_ne_zero a), one_mul]
  · rw [compactGroupFourierSymbol_apply, lp.single_apply_ne _ _ _ hb]
    apply irrepOperator_ext_entries
    intro k l
    rw [fourierIrrepBlock_scaledStarCoefficient_entry, normalizedPairIntegral_ne μ (Ne.symm hb),
      mul_zero]
    rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
