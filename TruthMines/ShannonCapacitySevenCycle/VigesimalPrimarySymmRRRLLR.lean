import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRRLLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(18, 6), (18, 7), (18, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
