import TruthMines.ShannonCapacitySevenCycle.QuarticPowerData
import TruthMines.ShannonCapacitySevenCycle.TriplePowerData
import TruthMines.ShannonCapacitySevenCycle.UnitLetterData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarticPower_direct_ok :
    checkDirectProductShape 479 12 257 triplePowerSizes unitLetterSizes quarticPowerSizes
      triplePowerSepByA unitLetterSepByA quarticPowerRowsPacked quarticPowerSepUpper quarticPowerSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
