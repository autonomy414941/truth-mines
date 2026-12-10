import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLLRLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(18, 14), (18, 15), (18, 16)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
