module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalPrimaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_symm_Alpha_ok :
    checkBwSymmBlockBatch 1229 trigesimalPrimarySepByA trigesimalPrimarySymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
