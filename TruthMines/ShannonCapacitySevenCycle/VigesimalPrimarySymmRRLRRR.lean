import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RRLRRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(18, 0), (18, 1), (18, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
