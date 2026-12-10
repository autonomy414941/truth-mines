import TruthMines.ShannonCapacitySevenCycle.FiftyFiveCrossData
import TruthMines.ShannonCapacitySevenCycle.FiftyFiveMixedData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fiftyFiveMixed_cert_ok :
    checkMixedShape 28 [20] [fiftyFiveCrossSizes] [fiftyFiveCrossSepByA]
      fiftyFiveMixedMixedRowsList fiftyFiveMixedSizesList fiftyFiveMixedSepUpper fiftyFiveMixedSepByA = true := by
  decide +kernel

theorem fiftyFiveMixed_sz_ok :
    checkListMatchesBST fiftyFiveMixedSizesList fiftyFiveMixedSizes 0 = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
