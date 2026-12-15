import TruthMines.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossMetaCert
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_Omicron_ok :
    checkBwSymmBlockBatch 5636 vigesimalCrossSepByA vigesimalCrossSymmBlocks_Omicron = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
