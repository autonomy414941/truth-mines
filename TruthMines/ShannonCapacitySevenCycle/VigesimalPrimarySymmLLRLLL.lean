import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLRLLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(6, 3), (6, 4), (6, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
