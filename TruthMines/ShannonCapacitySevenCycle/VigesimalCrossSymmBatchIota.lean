import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossMetaCert
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_Iota_ok :
    checkBwSymmBlockBatch 5636 vigesimalCrossSepByA vigesimalCrossSymmBlocks_Iota = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
