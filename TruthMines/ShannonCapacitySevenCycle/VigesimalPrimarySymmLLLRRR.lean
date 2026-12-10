import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLLRRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(6, 0), (6, 1), (6, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
