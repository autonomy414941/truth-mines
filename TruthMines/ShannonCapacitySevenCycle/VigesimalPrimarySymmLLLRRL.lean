import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLLRRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(5, 3), (5, 4), (5, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
