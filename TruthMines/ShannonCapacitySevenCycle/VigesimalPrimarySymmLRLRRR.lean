import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRLRRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(11, 5), (11, 6), (11, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
