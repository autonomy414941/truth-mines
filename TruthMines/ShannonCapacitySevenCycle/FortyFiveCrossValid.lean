import TruthMines.ShannonCapacitySevenCycle.GrammarSoundness
import TruthMines.ShannonCapacitySevenCycle.FortyFiveCrossCert
import TruthMines.ShannonCapacitySevenCycle.FortyFiveCrossSplitValid

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveCross_valid : ValidShape 45 28 fortyFiveCrossSizes fortyFiveCrossSepByA :=
  validShape_of_mixed (by decide)
    (by
      intro s hs
      cases s with
    | zero => exact fortyFiveCrossSplit_valid
    | succ s =>
      dsimp only [List.length] at hs; omega)
    fortyFiveCross_cert_ok fortyFiveCross_sz_ok

end TruthMines.ShannonCapacitySevenCycle
