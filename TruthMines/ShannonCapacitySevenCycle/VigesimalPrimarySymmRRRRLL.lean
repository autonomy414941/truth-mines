import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRRRLL_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(18, 15), (18, 16), (18, 17)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
