module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.QuarticPowerData
import TruthMines.Results.ShannonCapacitySevenCycle.QuarticPowerCert
import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerValid
import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterValid

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quarticPower_valid : ValidShape 4 257 quarticPowerSizes quarticPowerSepByA :=
  validShape_of_directProduct (by decide) triplePower_valid unitLetter_valid quarticPower_direct_ok

end TruthMines.ShannonCapacitySevenCycle
