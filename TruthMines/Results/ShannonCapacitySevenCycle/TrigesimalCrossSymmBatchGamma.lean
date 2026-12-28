module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalCrossMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalCrossData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_Gamma_ok :
    checkBwSymmBlockBatch 1968 trigesimalCrossSepByA trigesimalCrossSymmBlocks_Gamma = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
