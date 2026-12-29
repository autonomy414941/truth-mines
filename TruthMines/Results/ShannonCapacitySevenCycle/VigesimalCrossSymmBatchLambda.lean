module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.VigesimalCrossMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.VigesimalCrossData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_Lambda_ok :
    checkBwSymmBlockBatch 5636 vigesimalCrossSepByA vigesimalCrossSymmBlocks_Lambda = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
