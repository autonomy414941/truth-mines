/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealGaugeFinite
public import TruthMines.UniversalBsdRegulatorAndPeriods.RealPeriodAndTwist
import Mathlib.Tactic.NormNum

/-!
# Agreement of the real elliptic gauge with the rational real period

The real invariant-differential measure has the same total mass as the
existing scalar period of the real base change of a rational model.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory WeierstrassCurve

namespace TruthMines.UniversalBsdRegulatorAndPeriods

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

end TruthMines.UniversalBsdRegulatorAndPeriods
