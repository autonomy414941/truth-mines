module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.DenseSpectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.UnitInterval

/-!
# The positive scalar spectral measure of a discrete-time contraction

An observable vector defines a positive functional on continuous real functions of a positive
contraction. Riesz–Markov represents it by a finite positive measure on the closed unit interval.
The zeroth moment is included, without normalizing or excluding the zero vector.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open MeasureTheory
open scoped CompactlySupported

namespace CyclicSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The scalar time multiplier. -/
def timeCoordinate : C(unitInterval, ℝ) :=
  ContinuousMap.restrict _ (ContinuousMap.id ℝ)

/-- The real spectrum of a positive contraction fits the entire closed unit interval. -/
theorem spectrum_subset_unit (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    spectrum ℝ T ⊆ Set.Icc 0 1 :=
  (real_spectrum_subset_iff_norm_le T hT zero_le_one).mpr hn

/-- Real continuous functions of the transfer, as the genuine continuous functional calculus. -/
def realCalculus (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    C(unitInterval, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
  cfcHomSuperset hT.isSelfAdjoint (spectrum_subset_unit T hT hn)

@[simp] theorem realCalculus_coordinate (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hn : ‖T‖ ≤ 1) : realCalculus T hT hn timeCoordinate = T :=
  cfcHomSuperset_id _ _

/-- A pointwise nonnegative real spectral test gives a positive transfer observable. -/
theorem realCalculus_nonneg (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hn : ‖T‖ ≤ 1) (f : C(unitInterval, ℝ)) (hf : 0 ≤ f) :
    0 ≤ realCalculus T hT hn f := by
  change 0 ≤ cfcHom hT.isSelfAdjoint _
  apply (cfcHom_nonneg_iff hT.isSelfAdjoint).2
  intro z
  exact hf ⟨z.val, spectrum_subset_unit T hT hn z.property⟩

/-- The vector state on real continuous functions of the time operator. -/
def vectorState (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H) :
    C_c(unitInterval, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ {
    toFun := fun f => (inner ℂ x ((realCalculus T hT hn f.toContinuousMap) x)).re
    map_add' := by
      intro f g
      change (inner ℂ x ((realCalculus T hT hn (f.toContinuousMap + g.toContinuousMap)) x)).re = _
      rw [map_add]
      simp [inner_add_right]
    map_smul' := by
      intro a f
      change (inner ℂ x ((realCalculus T hT hn (a • f.toContinuousMap)) x)).re = _
      rw [map_smul]
      simp [← Complex.coe_smul, inner_smul_right, Complex.mul_re]
  } (by
    intro f hf
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (realCalculus_nonneg T hT hn f.toContinuousMap (fun z => hf z))).re_inner_nonneg_right x)

/-- The scalar time spectral measure associated to one vector, not necessarily cyclic in H. -/
def vectorMeasure (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H) :
    Measure unitInterval := RealRMK.rieszMeasure (vectorState T hT hn x)

instance (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (x : H) :
    IsFiniteMeasure (vectorMeasure T hT hn x) := by
  unfold vectorMeasure
  infer_instance

/-- Integration against the vector measure computes the continuous functional calculus. -/
theorem integral_vectorMeasure (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (x : H) (f : C(unitInterval, ℝ)) :
    ∫ t, f t ∂(vectorMeasure T hT hn x) = (inner ℂ x ((realCalculus T hT hn f) x)).re :=
  RealRMK.integral_rieszMeasure _ (CompactlySupportedContinuousMap.continuousMapEquiv f)

/-- Every integer-time matrix coefficient is a compact moment, including n = 0. -/
theorem moment_vectorMeasure (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (x : H) (n : ℕ) :
    ∫ t, (t : ℝ)^n ∂(vectorMeasure T hT hn x) = (inner ℂ x ((T^n) x)).re := by
  calc
    _ = (inner ℂ x ((realCalculus T hT hn (timeCoordinate^n)) x)).re :=
      integral_vectorMeasure T hT hn x (timeCoordinate^n)
    _ = _ := by rw [map_pow, realCalculus_coordinate]

end CyclicSpectrum

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
