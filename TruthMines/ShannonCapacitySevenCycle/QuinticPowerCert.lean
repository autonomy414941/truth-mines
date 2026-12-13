import TruthMines.ShannonCapacitySevenCycle.QuarticPowerData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData
import TruthMines.ShannonCapacitySevenCycle.UnitLetterData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quinticPower_direct_ok :
    checkDirectProductShape 257 12 107 quarticPowerSizes unitLetterSizes quinticPowerSizes
      quarticPowerSepByA unitLetterSepByA quinticPowerRowsPacked quinticPowerSepUpper quinticPowerSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
