module

public import TruthMines.Results.ShannonCapacitySevenCycle.BitwiseSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.VigesimalPrimaryMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.VigesimalPrimaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalPrimary_symm_Lambda_ok :
    checkBwSymmBlockBatch 4728 vigesimalPrimarySepByA vigesimalPrimarySymmBlocks_Lambda = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
