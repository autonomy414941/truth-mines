module

public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalNarrowData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalNarrow_direct_ok :
    checkDirectProductShape 386 107 19 midThirtyFiveTowerSizes quinticPowerSizes quadragesimalNarrowSizes
      midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalNarrowRowsPacked quadragesimalNarrowSepUpper quadragesimalNarrowSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
