import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRRRRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(16, 12), (16, 13), (16, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
