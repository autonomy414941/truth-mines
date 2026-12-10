import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLRRLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(16, 3), (16, 4), (16, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
