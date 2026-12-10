import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_symm_RR_ok :
    checkFastSymmBlockBatch 818 quadragesimalWideSepByA [(3, 3)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
