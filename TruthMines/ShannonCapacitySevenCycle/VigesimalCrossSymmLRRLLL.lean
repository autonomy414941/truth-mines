import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRRLLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(11, 6), (11, 7), (11, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
