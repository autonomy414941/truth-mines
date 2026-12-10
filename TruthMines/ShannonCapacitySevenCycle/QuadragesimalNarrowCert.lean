import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalNarrowData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalNarrow_direct_ok :
    checkDirectProductShape 386 107 19 midThirtyFiveTowerSizes quinticPowerSizes quadragesimalNarrowSizes
      midThirtyFiveTowerSepByA quinticPowerSepByA quadragesimalNarrowRowsPacked quadragesimalNarrowSepUpper quadragesimalNarrowSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
