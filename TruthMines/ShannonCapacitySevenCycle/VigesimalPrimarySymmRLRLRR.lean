import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLRLRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(15, 12), (15, 13), (15, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
