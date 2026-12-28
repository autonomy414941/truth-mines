module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.PairPowerData
import TruthMines.Results.ShannonCapacitySevenCycle.PairPowerCert
import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterValid

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pairPower_valid : ValidShape 2 110 pairPowerSizes pairPowerSepByA :=
  validShape_of_directProduct (by decide) unitLetter_valid unitLetter_valid pairPower_direct_ok

end TruthMines.ShannonCapacitySevenCycle
