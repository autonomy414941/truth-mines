import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLLRRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(6, 0), (6, 1), (6, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
