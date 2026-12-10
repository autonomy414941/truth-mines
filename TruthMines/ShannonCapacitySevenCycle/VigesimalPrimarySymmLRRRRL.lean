import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRRRRL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(13, 1), (13, 2), (13, 3)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
