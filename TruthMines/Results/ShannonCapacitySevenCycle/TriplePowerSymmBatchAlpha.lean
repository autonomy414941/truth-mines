module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem triplePower_symm_Alpha_ok :
    checkBwSymmBlockBatch 479 triplePowerSepByA triplePowerSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
