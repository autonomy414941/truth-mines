module

public import TruthMines.Results.ShannonCapacitySevenCycle.FiveHundredEightyChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalMixedData
public import TruthMines.Results.ShannonCapacitySevenCycle.SixHundredSixtyChainData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem sixHundredSixtyChain_direct_ok :
    checkDirectProductShape 28 23 7 octogesimalMixedSizes fiveHundredEightyChainSizes sixHundredSixtyChainSizes
      octogesimalMixedSepByA fiveHundredEightyChainSepByA sixHundredSixtyChainRowsPacked sixHundredSixtyChainSepUpper sixHundredSixtyChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
