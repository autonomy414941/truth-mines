import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLRRLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(15, 15), (16, 0), (16, 1), (16, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
