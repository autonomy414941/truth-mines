import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LLRLLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(6, 6), (7, 0), (7, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
