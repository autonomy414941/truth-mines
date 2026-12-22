import CasselsFullResidualSupportScratch
import CasselsRationalCircleTorsionScratch
import Mathlib.Algebra.BigOperators.Finprod

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open CasselsCartierTransportScratch
open CasselsActualLocalizationScratch CasselsCofiniteResidualScratch
open CasselsFullResidualSupportScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFixedLevelInvariantSumScratch

variable (F : IntermediateField ℚ ℂ) [NumberField F]
variable (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ)

abbrev PlaceH2 (v : Place F) :=
  continuousCohomology 2 (discreteTopRep (placeUnits F v))

variable (inv : ∀ v : Place F, PlaceH2 F v →+ rationalModIntegers)

abbrev invariantResidual {n : ℕ} {hn : n ≠ 0}
    (d : ResidualInput F W m n) (u : ∀ v, ResidualLocal F W m hn d v)
    (v : Place F) : rationalModIntegers :=
  inv v (arithmeticResidual F W m d v (u v))

theorem invariantResidual_finite {n : ℕ} {hn : n ≠ 0}
    (d : ResidualInput F W m n) (u : ∀ v, ResidualLocal F W m hn d v) :
    (invariantResidual F W m inv d u).HasFiniteSupport :=
  (finite_support_arithmetic_residual F W m d u).subset (fun v hv hzero =>
    hv ((congrArg (inv v) hzero).trans (map_zero (inv v))))

/-- The actual fixed-level sum, over both finite and infinite places.
The finite-support proof is for all allowed local lifts, not a choice
of a finite display or a truncation of the place space. -/
def fixedLevelInvariantSum {n : ℕ} {hn : n ≠ 0}
    (d : ResidualInput F W m n) (u : ∀ v, ResidualLocal F W m hn d v) :
    rationalModIntegers :=
  ∑ᶠ v, invariantResidual F W m inv d u v

/-- Reduces a correction comparison to the zero sum of its actual
pointwise difference. The application to global primitives still
requires the reciprocity theorem for the actual localization. -/
theorem fixedLevelInvariantSum_eq_of_difference {n : ℕ} {hn : n ≠ 0}
    (d e : ResidualInput F W m n)
    (u : ∀ v, ResidualLocal F W m hn d v) (w : ∀ v, ResidualLocal F W m hn e v)
    (z : Place F → rationalModIntegers)
    (h : ∀ v, invariantResidual F W m inv e w v - invariantResidual F W m inv d u v = z v)
    (hz : (∑ᶠ v, z v) = 0) :
    fixedLevelInvariantSum F W m inv e w = fixedLevelInvariantSum F W m inv d u := by
  apply sub_eq_zero.mp
  change (∑ᶠ v, invariantResidual F W m inv e w v) -
    (∑ᶠ v, invariantResidual F W m inv d u v) = 0
  rw [← finsum_sub_distrib (invariantResidual_finite F W m inv e w)
    (invariantResidual_finite F W m inv d u)]
  simpa only [h] using hz

#print axioms invariantResidual_finite
#print axioms fixedLevelInvariantSum_eq_of_difference

end CasselsFixedLevelInvariantSumScratch
