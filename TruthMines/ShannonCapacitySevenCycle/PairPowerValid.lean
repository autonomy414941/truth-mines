import TruthMines.ShannonCapacitySevenCycle.GrammarSoundness
import TruthMines.ShannonCapacitySevenCycle.PairPowerCert
import TruthMines.ShannonCapacitySevenCycle.UnitLetterValid

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pairPower_valid : ValidShape 2 110 pairPowerSizes pairPowerSepByA :=
  validShape_of_singleBatchProduct (by decide) unitLetter_valid unitLetter_valid
    pairPower_meta_ok pairPower_cov_ok pairPower_tiles_ok

end TruthMines.ShannonCapacitySevenCycle
