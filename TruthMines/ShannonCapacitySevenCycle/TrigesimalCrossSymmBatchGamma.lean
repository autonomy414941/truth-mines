import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_Gamma_ok :
    checkBwSymmBlockBatch 1968 trigesimalCrossSepByA trigesimalCrossSymmBlocks_Gamma = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
