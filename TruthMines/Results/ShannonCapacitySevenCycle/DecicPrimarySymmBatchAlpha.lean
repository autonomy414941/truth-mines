module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.DecicPrimaryMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.DecicPrimaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicPrimary_symm_Alpha_ok :
    checkBwSymmBlockBatch 1295 decicPrimarySepByA decicPrimarySymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
