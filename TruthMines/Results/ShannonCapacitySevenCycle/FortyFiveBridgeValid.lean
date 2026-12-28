module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeData
import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeCert
import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitValid

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridge_valid : ValidShape 45 30 fortyFiveBridgeSizes fortyFiveBridgeSepByA :=
  validShape_of_mixed (by decide)
    (by
      intro s hs
      cases s with
    | zero => exact fortyFiveBridgeSplit_valid
    | succ s =>
      dsimp only [List.length] at hs; omega)
    fortyFiveBridge_cert_ok fortyFiveBridge_sz_ok

end TruthMines.ShannonCapacitySevenCycle
