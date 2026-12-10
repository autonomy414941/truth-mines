import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLLRLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(4, 2), (4, 3), (4, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
