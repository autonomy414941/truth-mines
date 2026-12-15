import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideMetaCert
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_symm_Alpha_ok :
    checkBwSymmBlockBatch 818 quadragesimalWideSepByA quadragesimalWideSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
