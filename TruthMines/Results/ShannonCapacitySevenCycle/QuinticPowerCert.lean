module

public import TruthMines.Results.ShannonCapacitySevenCycle.QuarticPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quinticPower_direct_ok :
    checkDirectProductShape 257 12 107 quarticPowerSizes unitLetterSizes quinticPowerSizes
      quarticPowerSepByA unitLetterSepByA quinticPowerRowsPacked quinticPowerSepUpper quinticPowerSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
