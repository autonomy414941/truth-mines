module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveCrossSplitMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveCrossSplitData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveCrossSplit_symm_Alpha_ok :
    checkBwSymmBlockBatch 64 fortyFiveCrossSplitSepByA fortyFiveCrossSplitSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
