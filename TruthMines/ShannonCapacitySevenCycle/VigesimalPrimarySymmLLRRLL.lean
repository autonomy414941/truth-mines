import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLRRLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(8, 0), (8, 1), (8, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
