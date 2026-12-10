import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRLLLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(9, 6), (9, 7), (9, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
