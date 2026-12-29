/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealPointHaar
public import TruthMines.Results.UniversalBsdRegulatorAndPeriods.RealPeriodAndTwist
import Mathlib.Tactic.NormNum

/-!
# Agreement of the real elliptic gauge with the rational real period

The real invariant-differential measure has the same total mass as the
existing scalar period of the real base change of a rational model.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open scoped ENNReal

namespace TruthMines.Results.UniversalBsdRegulatorAndPeriods

/-- The scalar real period of a rational elliptic Weierstrass equation is
the total mass of its real point-group gauge after real base change. The
BSD real factor uses this normalization for the Néron differential. -/
theorem realPeriod_eq_realGaugeMeasure_univ_toReal (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    realPeriod W =
      (TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.realGaugeMeasure
        (W.map (algebraMap ℚ ℝ)) Set.univ).toReal := by
  have hC (x : ℝ) : (W.map (algebraMap ℚ ℝ)).Ψ₂Sq.eval x = realCubic W x := by
    simp [WeierstrassCurve.Ψ₂Sq, realCubic]
  rw [TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.realGaugeMeasure_univ,
    ENNReal.toReal_mul]
  simp_rw [hC]
  norm_num only [ENNReal.toReal_ofNat]
  unfold realPeriod realPosLocus
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul]
  congr 1
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg (realCubic W x)))
    (continuous_realCubic W).sqrt.measurable.inv.aestronglyMeasurable

/-- On a rational Weierstrass model, the actual invariant-differential
Haar measure after real base change is the canonical invariant probability
scaled by the real period of that differential. -/
theorem realGaugeMeasure_eq_realPeriod_smul_probability (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    let E := W.map (algebraMap ℚ ℝ)
    realGaugeMeasure E = ENNReal.ofReal (realPeriod W) •
      (realGaugeProbability E : @Measure E.toAffine.Point
        (TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.nativePointAmbientBorel E)) := by
  let E := W.map (algebraMap ℚ ℝ)
  let : MeasurableSpace E.toAffine.Point :=
    TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.nativePointAmbientBorel E
  have hmass : ENNReal.ofReal (realPeriod W) = realGaugeMeasure E Set.univ := by
    rw [realPeriod_eq_realGaugeMeasure_univ_toReal]
    exact ENNReal.ofReal_toReal (realGaugeMeasure_finite E).ne
  change realGaugeMeasure E = ENNReal.ofReal (realPeriod W) • _
  rw [hmass, realGaugeProbability_toMeasure, smul_smul,
    ENNReal.mul_inv_cancel (realGaugeMeasure_pos E).ne' (realGaugeMeasure_finite E).ne, one_smul]

end TruthMines.Results.UniversalBsdRegulatorAndPeriods
