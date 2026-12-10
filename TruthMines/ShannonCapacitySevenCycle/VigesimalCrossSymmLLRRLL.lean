import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLRRLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(8, 0), (8, 1), (8, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
