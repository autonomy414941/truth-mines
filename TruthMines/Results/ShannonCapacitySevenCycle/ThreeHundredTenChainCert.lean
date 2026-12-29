module

public import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalMixedData
public import TruthMines.Results.ShannonCapacitySevenCycle.ThreeHundredTenChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.TwoHundredThirtyChainData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem threeHundredTenChain_direct_ok :
    checkDirectProductShape 28 106 113 octogesimalMixedSizes twoHundredThirtyChainSizes threeHundredTenChainSizes
      octogesimalMixedSepByA twoHundredThirtyChainSepByA threeHundredTenChainRowsPacked threeHundredTenChainSepUpper threeHundredTenChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
