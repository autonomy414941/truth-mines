import TruthMines.RealGrothendieckConstant.OuterHermiteLowDegreeSymChecker

/-!
# Transition-Band Outer Hermite Conjugate-Symmetry Pure-Kernel Certificate (`1471 ≤ k ≤ 2206`)
-/

set_option maxRecDepth 200000

namespace TruthMines.RealGrothendieckConstant

theorem outerSymTransitionBase_ok : runSymSlice 184 1471 outerCheckpointState1471 = true := by decide +kernel
theorem outerSymTransitionLowerMid_ok : runSymSlice 184 1655 outerCheckpointState1655 = true := by decide +kernel
theorem outerSymTransitionUpperMid_ok : runSymSlice 184 1839 outerCheckpointState1839 = true := by decide +kernel
theorem outerSymTransitionTop_ok : runSymSlice 184 2023 outerCheckpointState2023 = true := by decide +kernel

end TruthMines.RealGrothendieckConstant
