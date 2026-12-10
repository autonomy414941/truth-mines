import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLRLLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(15, 6), (15, 7), (15, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
