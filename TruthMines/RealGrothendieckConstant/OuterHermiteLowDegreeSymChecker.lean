import TruthMines.RealGrothendieckConstant.OuterHermiteFundamentalSymChecker

/-!
# Low-Degree Outer Hermite Conjugate-Symmetry Pure-Kernel Certificate (`735 ≤ k ≤ 1470`)
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

theorem outerSymLowDegreeBase_ok : runSymSlice 184 735 outerCheckpointState735 = true := by decide +kernel
theorem outerSymLowDegreeLowerMid_ok : runSymSlice 184 919 outerCheckpointState919 = true := by decide +kernel
theorem outerSymLowDegreeUpperMid_ok : runSymSlice 184 1103 outerCheckpointState1103 = true := by decide +kernel
theorem outerSymLowDegreeTop_ok : runSymSlice 184 1287 outerCheckpointState1287 = true := by decide +kernel

end TruthMines.RealGrothendieckConstant
