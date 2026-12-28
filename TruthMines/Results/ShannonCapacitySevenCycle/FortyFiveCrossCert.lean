module

public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveCrossData
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveCrossSplitData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveCross_cert_ok :
    checkMixedShape 28 [64] [fortyFiveCrossSplitSizes] [fortyFiveCrossSplitSepByA]
      fortyFiveCrossMixedRowsList fortyFiveCrossSizesList fortyFiveCrossSepUpper fortyFiveCrossSepByA = true := by
  decide +kernel

theorem fortyFiveCross_sz_ok :
    checkListMatchesBST fortyFiveCrossSizesList fortyFiveCrossSizes 0 = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
