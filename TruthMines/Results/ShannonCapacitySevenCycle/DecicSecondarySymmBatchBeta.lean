module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondaryMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem decicSecondary_symm_Beta_ok :
    checkBwSymmBlockBatch 1309 decicSecondarySepByA decicSecondarySymmBlocks_Beta = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
