module

public import TruthMines.Results.ShannonCapacitySevenCycle.FiftyFiveMixedData
public import TruthMines.Results.ShannonCapacitySevenCycle.FiveHundredEightyChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.FiveHundredTwentyFiveChainData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fiveHundredEightyChain_direct_ok :
    checkDirectProductShape 28 11 23 fiftyFiveMixedSizes fiveHundredTwentyFiveChainSizes fiveHundredEightyChainSizes
      fiftyFiveMixedSepByA fiveHundredTwentyFiveChainSepByA fiveHundredEightyChainRowsPacked fiveHundredEightyChainSepUpper fiveHundredEightyChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
