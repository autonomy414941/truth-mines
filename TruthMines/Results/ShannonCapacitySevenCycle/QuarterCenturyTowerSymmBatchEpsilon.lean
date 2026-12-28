module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.QuarterCenturyTowerMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.QuarterCenturyTowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarterCenturyTower_symm_Epsilon_ok :
    checkBwSymmBlockBatch 3571 quarterCenturyTowerSepByA quarterCenturyTowerSymmBlocks_Epsilon = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
