module

public import TruthMines.Results.ShannonCapacitySevenCycle.FiftyFiveMixedData
public import TruthMines.Results.ShannonCapacitySevenCycle.HundredSeventyFiveChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.TwoHundredThirtyChainData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem twoHundredThirtyChain_direct_ok :
    checkDirectProductShape 28 21 106 fiftyFiveMixedSizes hundredSeventyFiveChainSizes twoHundredThirtyChainSizes
      fiftyFiveMixedSepByA hundredSeventyFiveChainSepByA twoHundredThirtyChainRowsPacked twoHundredThirtyChainSepUpper twoHundredThirtyChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
