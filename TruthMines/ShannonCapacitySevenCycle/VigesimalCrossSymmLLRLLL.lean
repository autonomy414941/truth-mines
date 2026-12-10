import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLRLLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(6, 3), (6, 4), (6, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
