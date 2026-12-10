import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRLLLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(9, 6), (9, 7), (9, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
