module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.PentadecicTowerMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.PentadecicTowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_Alpha_ok :
    checkBwSymmBlockBatch 4892 pentadecicTowerSepByA pentadecicTowerSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
