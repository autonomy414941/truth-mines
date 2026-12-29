module

public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeData
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridge_cert_ok :
    checkMixedShape 30 [76] [fortyFiveBridgeSplitSizes] [fortyFiveBridgeSplitSepByA]
      fortyFiveBridgeMixedRowsList fortyFiveBridgeSizesList fortyFiveBridgeSepUpper fortyFiveBridgeSepByA = true := by
  decide +kernel

theorem fortyFiveBridge_sz_ok :
    checkListMatchesBST fortyFiveBridgeSizesList fortyFiveBridgeSizes 0 = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
