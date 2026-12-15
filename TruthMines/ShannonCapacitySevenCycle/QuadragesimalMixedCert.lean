import TruthMines.ShannonCapacitySevenCycle.QuadragesimalMixedData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalNarrowData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalMixed_cert_ok :
    checkMixedShape 19 [19] [quadragesimalNarrowSizes] [quadragesimalNarrowSepByA]
      quadragesimalMixedMixedRowsList quadragesimalMixedSizesList quadragesimalMixedSepUpper quadragesimalMixedSepByA = true := by
  decide +kernel

theorem quadragesimalMixed_sz_ok :
    checkListMatchesBST quadragesimalMixedSizesList quadragesimalMixedSizes 0 = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
