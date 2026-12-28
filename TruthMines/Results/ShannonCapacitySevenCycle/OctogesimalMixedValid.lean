module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalMixedData
import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalMixedCert
import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalCrossValid
import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalSquareValid

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem octogesimalMixed_valid : ValidShape 80 28 octogesimalMixedSizes octogesimalMixedSepByA :=
  validShape_of_mixed (by decide)
    (by
      intro s hs
      cases s with
    | zero => exact octogesimalSquare_valid
    | succ s =>
      cases s with
      | zero => exact octogesimalCross_valid
      | succ s =>
        dsimp only [List.length] at hs; omega)
    octogesimalMixed_cert_ok octogesimalMixed_sz_ok

end TruthMines.ShannonCapacitySevenCycle
