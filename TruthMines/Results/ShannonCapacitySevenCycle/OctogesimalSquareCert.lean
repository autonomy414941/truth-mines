module

public import TruthMines.Results.ShannonCapacitySevenCycle.OctogesimalSquareData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalSymmetricData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem octogesimalSquare_direct_ok :
    checkDirectProductShape 6 6 2 quadragesimalSymmetricSizes quadragesimalSymmetricSizes octogesimalSquareSizes
      quadragesimalSymmetricSepByA quadragesimalSymmetricSepByA octogesimalSquareRowsPacked octogesimalSquareSepUpper octogesimalSquareSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
