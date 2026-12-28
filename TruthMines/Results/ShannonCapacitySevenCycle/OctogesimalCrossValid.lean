module

public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarSoundness
public import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalCrossData
import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalCrossCert
import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveCrossValid
import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerValid

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

/-- Demand-pruned `21`-state projection of the `23`-state width-`80` associative unification shape
`U80` (global shape `44 = 45 + 35`, retaining reachable states `{0..5, 8..22}` and omitting
unreferenced `U80` states `6` and `7`, i.e., `P[15][7]` and `P[15][8]`). -/
theorem octogesimalCross_valid : ValidShape 80 21 octogesimalCrossSizes octogesimalCrossSepByA :=
  validShape_of_directProduct (by decide) fortyFiveCross_valid midThirtyFiveTower_valid octogesimalCross_direct_ok

end TruthMines.ShannonCapacitySevenCycle
