import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRRLRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(18, 12), (18, 13), (18, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
