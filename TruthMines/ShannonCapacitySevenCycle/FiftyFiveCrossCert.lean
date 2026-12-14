import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData
import TruthMines.ShannonCapacitySevenCycle.FiftyFiveCrossData
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fiftyFiveCross_direct_ok :
    checkDirectProductShape 30 1295 20 fortyFiveBridgeSizes decicPrimarySizes fiftyFiveCrossSizes
      fortyFiveBridgeSepByA decicPrimarySepByA fiftyFiveCrossRowsPacked fiftyFiveCrossSepUpper fiftyFiveCrossSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
