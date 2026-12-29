module

public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalMixedData
public import TruthMines.Results.ShannonCapacitySevenCycle.ThreeHundredFiftyChainData
public import TruthMines.Results.ShannonCapacitySevenCycle.ThreeHundredTenChainData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem threeHundredFiftyChain_direct_ok :
    checkDirectProductShape 19 113 43 quadragesimalMixedSizes threeHundredTenChainSizes threeHundredFiftyChainSizes
      quadragesimalMixedSepByA threeHundredTenChainSepByA threeHundredFiftyChainRowsPacked threeHundredFiftyChainSepUpper threeHundredFiftyChainSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
