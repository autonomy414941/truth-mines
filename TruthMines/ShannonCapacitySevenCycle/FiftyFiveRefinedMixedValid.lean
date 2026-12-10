import TruthMines.ShannonCapacitySevenCycle.GrammarSoundness
import TruthMines.ShannonCapacitySevenCycle.FiftyFiveRefinedMixedCert
import TruthMines.ShannonCapacitySevenCycle.FiftyFiveMixedValid

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fiftyFiveRefinedMixed_valid : ValidShape 55 21 fiftyFiveRefinedMixedSizes fiftyFiveRefinedMixedSepByA :=
  validShape_of_mixed (by decide)
    (by
      intro s hs
      cases s with
    | zero => exact fiftyFiveMixed_valid
    | succ s =>
      dsimp only [List.length] at hs; omega)
    fiftyFiveRefinedMixed_cert_ok fiftyFiveRefinedMixed_sz_ok

end TruthMines.ShannonCapacitySevenCycle
