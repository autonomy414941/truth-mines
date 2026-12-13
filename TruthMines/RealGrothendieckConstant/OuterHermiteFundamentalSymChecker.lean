import TruthMines.RealGrothendieckConstant.OuterHermiteSymmetryCore

/-!
# Fundamental-Band Outer Hermite Conjugate-Symmetry Pure-Kernel Certificate (`0 ≤ k ≤ 734`)
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

theorem outerSymFundamentalBase_ok : runSymSlice 184 0 outerCheckpointState0 = true := by decide +kernel
theorem outerSymFundamentalLowerMid_ok : runSymSlice 184 184 outerCheckpointState184 = true := by decide +kernel
theorem outerSymFundamentalUpperMid_ok : runSymSlice 184 368 outerCheckpointState368 = true := by decide +kernel
theorem outerSymFundamentalTop_ok : runSymSlice 183 552 outerCheckpointState552 = true := by decide +kernel

end TruthMines.RealGrothendieckConstant
