module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridgeSplit_symm_Alpha_ok :
    checkBwSymmBlockBatch 76 fortyFiveBridgeSplitSepByA fortyFiveBridgeSplitSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
