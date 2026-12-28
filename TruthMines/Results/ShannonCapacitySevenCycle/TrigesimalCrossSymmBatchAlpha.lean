module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalCrossMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalCrossData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_Alpha_ok :
    checkBwSymmBlockBatch 1968 trigesimalCrossSepByA trigesimalCrossSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
