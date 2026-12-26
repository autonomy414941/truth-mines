module

public import TruthMines.Results.CyclicCubicTwoPartBsd.ArchimedeanGaugeComparison
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.DifferentialScaling

/-!
# The archimedean factors in the actual adelic gauge volume

The existing infinity-place periods used in the BSD expressions are the
archimedean factors in the adelic volume formula. The finite terms here
remain the smooth-reduction indices and differential scales of the
native point groups; this does not compare different constructions of
the component group or assert the conjectural BSD identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open scoped Classical ENNReal BigOperators

namespace TruthMines.CyclicCubicTwoPartBsd

/-- The existing real-or-complex BSD scalar at each place matches the
mass on the actual number-field completion point group. -/
theorem infiniteLocalGauge_univ_eq_infinitePlacePeriod {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (v : InfinitePlace K) :
    infiniteLocalGauge W v Set.univ = ENNReal.ofReal (infinitePlacePeriod W v) := by
  have hfin := (adelicLocalMass_pos_finite W (Place.inf v)).2.ne
  change infiniteLocalGauge W v Set.univ ≠ ∞ at hfin
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [infinitePlacePeriod_eq_pointGaugeMass]
  by_cases hr : v.IsReal
  · rw [dite_eq_left hr]
    unfold infiniteLocalGauge
    rw [dite_eq_left hr, realInfiniteGauge_univ W v hr]
    rfl
  · rw [dite_eq_right hr]
    unfold infiniteLocalGauge
    rw [dite_eq_right hr, complexInfiniteGauge_univ W v (InfinitePlace.not_isReal_iff_isComplex.mp hr)]
    rfl

/-- Exact existing scalar archimedean term in the adelic Haar volume. -/
theorem adelicTamagawaVolume_eq_infinitePlacePeriods {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    adelicTamagawaMeasure W Set.univ =
      adelicDiscriminantFactor K *
        ((∏ v : InfinitePlace K, ENNReal.ofReal (infinitePlacePeriod W v)) *
          ((∏ᶠ v : FinPlace K, (finiteGaugeIndex W v : ℝ≥0∞)) *
            ∏ᶠ v : FinPlace K, finiteGaugeScale W v)) := by
  rw [adelicTamagawaVolume_formula]
  simp only [infiniteLocalGauge_univ_eq_infinitePlacePeriod]

end TruthMines.CyclicCubicTwoPartBsd
