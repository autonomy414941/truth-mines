module

public import TruthMines.Results.ShannonCapacitySevenCycle.FourHundredEightyFiveChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.FourHundredFiveChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalMixedData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fourHundredEightyFiveChain_direct_ok :
    checkDirectProductShape 28 164 58 octogesimalMixedSizes fourHundredFiveChainSizes fourHundredEightyFiveChainSizes
      octogesimalMixedSepByA fourHundredFiveChainSepByA fourHundredEightyFiveChainRowsPacked fourHundredEightyFiveChainSepUpper fourHundredEightyFiveChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
