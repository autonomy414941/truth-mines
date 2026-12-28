module

public import TruthMines.Results.ShannonCapacitySevenCycle.QuarticPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarticPower_direct_ok :
    checkDirectProductShape 479 12 257 triplePowerSizes unitLetterSizes quarticPowerSizes
      triplePowerSepByA unitLetterSepByA quarticPowerRowsPacked quarticPowerSepUpper quarticPowerSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
