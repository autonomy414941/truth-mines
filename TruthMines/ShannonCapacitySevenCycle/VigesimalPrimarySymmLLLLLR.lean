import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLLLLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(2, 0), (2, 1), (2, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
