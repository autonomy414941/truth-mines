module

public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalMixedData
public import TruthMines.Results.ShannonCapacitySevenCycle.SevenHundredRootData
public import TruthMines.Results.ShannonCapacitySevenCycle.SixHundredSixtyChainData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem sevenHundredRoot_direct_ok :
    checkDirectProductShape 19 7 1 quadragesimalMixedSizes sixHundredSixtyChainSizes sevenHundredRootSizes
      quadragesimalMixedSepByA sixHundredSixtyChainSepByA sevenHundredRootRowsPacked sevenHundredRootSepUpper sevenHundredRootSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
