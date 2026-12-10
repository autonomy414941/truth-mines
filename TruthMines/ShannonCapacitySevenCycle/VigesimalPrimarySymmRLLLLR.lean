import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_RLLLLR_ok :
    checkFastSymmBlockBatch 4728 vigesimalPrimarySepByA [(13, 10), (13, 11), (13, 12)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
