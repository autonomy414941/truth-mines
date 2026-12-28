module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem midThirtyFiveTower_symm_Alpha_ok :
    checkBwSymmBlockBatch 386 midThirtyFiveTowerSepByA midThirtyFiveTowerSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
