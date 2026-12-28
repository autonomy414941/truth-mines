module

public import TruthMines.Results.ShannonCapacitySevenCycle.DecicPrimaryData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalSymmetricData
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalPrimaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalSymmetric_direct_ok :
    checkDirectProductShape 1229 1295 6 trigesimalPrimarySizes decicPrimarySizes quadragesimalSymmetricSizes
      trigesimalPrimarySepByA decicPrimarySepByA quadragesimalSymmetricRowsPacked quadragesimalSymmetricSepUpper quadragesimalSymmetricSepByA = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
