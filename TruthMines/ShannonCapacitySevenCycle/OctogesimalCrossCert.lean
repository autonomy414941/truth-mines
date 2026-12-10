import TruthMines.ShannonCapacitySevenCycle.FortyFiveCrossData
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
import TruthMines.ShannonCapacitySevenCycle.OctogesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem octogesimalCross_direct_ok :
    checkDirectProductShape 28 386 21 fortyFiveCrossSizes midThirtyFiveTowerSizes octogesimalCrossSizes
      fortyFiveCrossSepByA midThirtyFiveTowerSepByA octogesimalCrossRowsPacked octogesimalCrossSepUpper octogesimalCrossSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
