import TruthMines.ShannonCapacitySevenCycle.OctogesimalSquareData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalSymmetricData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem octogesimalSquare_direct_ok :
    checkDirectProductShape 6 6 2 quadragesimalSymmetricSizes quadragesimalSymmetricSizes octogesimalSquareSizes
      quadragesimalSymmetricSepByA quadragesimalSymmetricSepByA octogesimalSquareRowsPacked octogesimalSquareSepUpper octogesimalSquareSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
