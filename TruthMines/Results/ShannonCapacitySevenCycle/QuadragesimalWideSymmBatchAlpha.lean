module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalWide_symm_Alpha_ok :
    checkBwSymmBlockBatch 818 quadragesimalWideSepByA quadragesimalWideSymmBlocks_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
