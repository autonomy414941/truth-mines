module

public import TruthMines.Results.TripleCoverings13Blocks.FourOverlapDagData

/-!
# Kernel Verification of the Upper Slice of the Four-Overlap Refutation DAG
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TripleCoverings13Blocks

theorem fourOverlapDag_upper_valid : checkDagSlice fourOverlapDag 0 21 = true := by
  decide +kernel

end TruthMines.Results.TripleCoverings13Blocks
