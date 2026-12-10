import TruthMines.UnitEquilateralTriangleDensity.DiscreteMaskChecker

/-!
# SWAR Fast Zeta Mask Upper Bound Certificate (`F(m) ≤ 146,680,780`)

Certifies across all `16` four-vertex base prefixes (`vertices 0..3`) via `13`-bit core
branch-and-prune and `10`-bit (`1,024`-lane, `40`-bit-lane) SWAR GMP fast zeta evaluation that
the `23`-point coupled Moser-spindle polynomial never exceeds `146,680,780` on any
triangle-avoiding Boolean mask in `{0, 1}²³`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

theorem coupledSpindle_allBaseSlices_ok :
    checkBaseSliceList 146680780 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by
  decide +kernel

end TruthMines.UnitEquilateralTriangleDensity
