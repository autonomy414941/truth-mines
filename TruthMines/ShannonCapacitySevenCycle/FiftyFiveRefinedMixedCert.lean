import TruthMines.ShannonCapacitySevenCycle.FiftyFiveMixedData
import TruthMines.ShannonCapacitySevenCycle.FiftyFiveRefinedMixedData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fiftyFiveRefinedMixed_cert_ok :
    checkMixedShape 21 [28] [fiftyFiveMixedSizes] [fiftyFiveMixedSepByA]
      fiftyFiveRefinedMixedMixedRowsList fiftyFiveRefinedMixedSizesList fiftyFiveRefinedMixedSepUpper fiftyFiveRefinedMixedSepByA = true := by
  decide +kernel

theorem fiftyFiveRefinedMixed_sz_ok :
    checkListMatchesBST fiftyFiveRefinedMixedSizesList fiftyFiveRefinedMixedSizes 0 = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
