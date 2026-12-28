module

public import TruthMines.Results.ShannonCapacitySevenCycle.FiftyFiveRefinedMixedData
public import TruthMines.Results.ShannonCapacitySevenCycle.HundredThirtyFiveChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalMixedData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem hundredThirtyFiveChain_direct_ok :
    checkDirectProductShape 28 21 43 octogesimalMixedSizes fiftyFiveRefinedMixedSizes hundredThirtyFiveChainSizes
      octogesimalMixedSepByA fiftyFiveRefinedMixedSepByA hundredThirtyFiveChainRowsPacked hundredThirtyFiveChainSepUpper hundredThirtyFiveChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
