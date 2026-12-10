import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_LRRRRR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(13, 4), (13, 5), (13, 6)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
