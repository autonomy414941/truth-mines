import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLRRRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(16, 10), (16, 11), (16, 12)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
