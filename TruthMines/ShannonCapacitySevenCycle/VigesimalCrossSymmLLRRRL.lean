import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLRRRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(8, 6), (8, 7), (8, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
