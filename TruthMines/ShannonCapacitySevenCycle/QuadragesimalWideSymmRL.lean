import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_symm_RL_ok :
    checkFastSymmBlockBatch 818 quadragesimalWideSepByA [(3, 0), (3, 1), (3, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
