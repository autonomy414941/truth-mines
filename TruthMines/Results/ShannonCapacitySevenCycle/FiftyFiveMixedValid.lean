module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.FiftyFiveMixedData
import TruthMines.Results.ShannonCapacitySevenCycle.FiftyFiveMixedCert
import TruthMines.Results.ShannonCapacitySevenCycle.FiftyFiveCrossValid

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fiftyFiveMixed_valid : ValidShape 55 28 fiftyFiveMixedSizes fiftyFiveMixedSepByA :=
  validShape_of_mixed (by decide)
    (by
      intro s hs
      cases s with
    | zero => exact fiftyFiveCross_valid
    | succ s =>
      dsimp only [List.length] at hs; omega)
    fiftyFiveMixed_cert_ok fiftyFiveMixed_sz_ok

end TruthMines.ShannonCapacitySevenCycle
