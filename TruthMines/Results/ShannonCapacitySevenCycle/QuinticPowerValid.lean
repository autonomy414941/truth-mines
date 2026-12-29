module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData
import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerCert
import TruthMines.Results.ShannonCapacitySevenCycle.QuarticPowerValid
import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterValid

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quinticPower_valid : ValidShape 5 107 quinticPowerSizes quinticPowerSepByA :=
  validShape_of_directProduct (by decide) quarticPower_valid unitLetter_valid quinticPower_direct_ok

end TruthMines.ShannonCapacitySevenCycle
