module

public import TruthMines.Results.ShannonCapacitySevenCycle.HundredSeventyFiveChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.HundredThirtyFiveChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalMixedData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem hundredSeventyFiveChain_direct_ok :
    checkDirectProductShape 19 43 21 quadragesimalMixedSizes hundredThirtyFiveChainSizes hundredSeventyFiveChainSizes
      quadragesimalMixedSepByA hundredThirtyFiveChainSepByA hundredSeventyFiveChainRowsPacked hundredSeventyFiveChainSepUpper hundredSeventyFiveChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
