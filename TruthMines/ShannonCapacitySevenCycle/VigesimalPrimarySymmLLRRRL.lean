import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLRRRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(8, 6), (8, 7), (8, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
