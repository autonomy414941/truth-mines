import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRRLLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(18, 3), (18, 4), (18, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
