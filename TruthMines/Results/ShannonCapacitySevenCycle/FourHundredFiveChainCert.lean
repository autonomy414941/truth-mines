module

public import TruthMines.Results.ShannonCapacitySevenCycle.FiftyFiveMixedData
public import TruthMines.Results.ShannonCapacitySevenCycle.FourHundredFiveChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.ThreeHundredFiftyChainData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fourHundredFiveChain_direct_ok :
    checkDirectProductShape 28 43 164 fiftyFiveMixedSizes threeHundredFiftyChainSizes fourHundredFiveChainSizes
      fiftyFiveMixedSepByA threeHundredFiftyChainSepByA fourHundredFiveChainRowsPacked fourHundredFiveChainSepUpper fourHundredFiveChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
