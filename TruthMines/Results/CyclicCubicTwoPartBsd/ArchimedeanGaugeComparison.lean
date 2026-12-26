/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CyclicCubicTwoPartBsd.Defs
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.ComplexGaugeHaar
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealPointHaar

/-!
# Real and complex local periods from native gauge measures

The scalar periods already used for the BSD quotient agree with actual
point-group Haar masses. Keep this analytic comparison separate from
the standalone arithmetic and Galois-cohomology definitions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory NumberField WeierstrassCurve
open scoped Classical
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

namespace TruthMines.CyclicCubicTwoPartBsd

/-- The existing real period is the actual native invariant-differential mass. -/
theorem realWeierstrassPeriod_eq_realGaugeMeasure_univ_toReal
    (E : WeierstrassCurve ℝ) [E.IsElliptic] :
    realWeierstrassPeriod E = (realGaugeMeasure E Set.univ).toReal := by
  have hc (x : ℝ) : E.Ψ₂Sq.eval x = weierstrassFourCubic E x := by
    simp [WeierstrassCurve.Ψ₂Sq, weierstrassFourCubic]
  have hC : Continuous (weierstrassFourCubic E) := by
    simpa only [hc] using E.Ψ₂Sq.continuous
  rw [realGaugeMeasure_univ, ENNReal.toReal_mul]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [hc, realWeierstrassPeriod, div_eq_mul_inv]
  rw [integral_const_mul]
  congr 1
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg (weierstrassFourCubic E x)))
    (hC.sqrt.measurable.inv.aestronglyMeasurable)

/-- The existing complex period is the actual native invariant-differential mass. -/
theorem complexWeierstrassPeriod_eq_complexGaugeMeasure_univ_toReal
    (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    complexWeierstrassPeriod E = (complexGaugeMeasure E Set.univ).toReal := by
  have hc (z : ℂ) : E.Ψ₂Sq.eval z = weierstrassFourCubic E z := by
    simp [WeierstrassCurve.Ψ₂Sq, weierstrassFourCubic]
  rw [complexGaugeMeasure_univ_toReal, complexWeierstrassPeriod]
  simp_rw [hc, div_eq_mul_inv]
  rw [integral_const_mul]

/-- At every infinite place, the existing local BSD period equals the
absolute invariant-differential Haar mass on the actual point group. -/
theorem infinitePlacePeriod_eq_pointGaugeMass {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (w : InfinitePlace K) :
    infinitePlacePeriod W w =
      if hw : w.IsReal then
        (realGaugeMeasure (W.map (w.embedding_of_isReal hw)) Set.univ).toReal
      else (complexGaugeMeasure (W.map w.embedding) Set.univ).toReal := by
  by_cases hw : w.IsReal
  · simp [infinitePlacePeriod, hw, realWeierstrassPeriod_eq_realGaugeMeasure_univ_toReal]
  · simp [infinitePlacePeriod, hw, complexWeierstrassPeriod_eq_complexGaugeMeasure_univ_toReal]

end TruthMines.CyclicCubicTwoPartBsd
