module

public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveCrossData
public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalCrossData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem octogesimalCross_direct_ok :
    checkDirectProductShape 28 386 21 fortyFiveCrossSizes midThirtyFiveTowerSizes octogesimalCrossSizes
      fortyFiveCrossSepByA midThirtyFiveTowerSepByA octogesimalCrossRowsPacked octogesimalCrossSepUpper octogesimalCrossSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
