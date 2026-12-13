import TruthMines.ShannonCapacitySevenCycle.OctogesimalCrossData
import TruthMines.ShannonCapacitySevenCycle.OctogesimalMixedData
import TruthMines.ShannonCapacitySevenCycle.OctogesimalSquareData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem octogesimalMixed_cert_ok :
    checkMixedShape 28 [2, 21] [octogesimalSquareSizes, octogesimalCrossSizes] [octogesimalSquareSepByA, octogesimalCrossSepByA]
      octogesimalMixedMixedRowsList octogesimalMixedSizesList octogesimalMixedSepUpper octogesimalMixedSepByA = true := by
  decide +kernel

theorem octogesimalMixed_sz_ok :
    checkListMatchesBST octogesimalMixedSizesList octogesimalMixedSizes 0 = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
