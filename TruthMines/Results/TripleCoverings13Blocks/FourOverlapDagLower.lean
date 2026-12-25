module

public import TruthMines.Results.TripleCoverings13Blocks.FourOverlapDagUpper

/-!
# Kernel Verification of the Lower Slice and Full Four-Overlap Refutation DAG
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TripleCoverings13Blocks

theorem fourOverlapDag_lower_valid : checkDagSlice fourOverlapDag 21 20 = true := by
  decide +kernel

theorem fourOverlapDag_valid : checkDag fourOverlapDag = true :=
  checkDag_of_slices fourOverlapDag 21 20 fourOverlapDag_length.symm
    fourOverlapDag_upper_valid fourOverlapDag_lower_valid

end TruthMines.Results.TripleCoverings13Blocks
