module

public import TruthMines.Results.ShannonCapacitySevenCycle.PairPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pairPower_direct_ok :
    checkDirectProductShape 12 12 110 unitLetterSizes unitLetterSizes pairPowerSizes
      unitLetterSepByA unitLetterSepByA pairPowerRowsPacked pairPowerSepUpper pairPowerSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
