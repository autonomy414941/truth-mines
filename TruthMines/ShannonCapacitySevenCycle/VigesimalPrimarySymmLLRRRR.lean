import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLRRRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(9, 0), (9, 1), (9, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
