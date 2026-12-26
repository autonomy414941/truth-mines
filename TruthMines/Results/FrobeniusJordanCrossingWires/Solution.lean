/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FrobeniusJordanCrossingWires.Statement
import TruthMines.Results.FrobeniusJordanCrossingWires.FrobeniusJordanFiltration
import TruthMines.Results.FrobeniusJordanCrossingWires.CliqueCompression
import TruthMines.Results.FrobeniusJordanCrossingWires.TwoPartitionBarrier

/-!
# Solutions for Frobenius–Jordan Crossing-Wire Compression, Sharpened Clique Compression, and the Balanced Two-Partition `C₄`-Incidence Barrier

Tactic-free entry point binding each `Claim.*` specification in
`TruthMines.Results.FrobeniusJordanCrossingWires.Statement` to its machine-checked proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

public theorem frobeniusJordanCrossingFiltrationAndCut :
    Claim.frobeniusJordanCrossingFiltrationAndCut :=
  frobenius_jordan_crossing_filtration_and_cut_holds

public theorem sharpenedCliqueCompressionBeyondNineteenTwentieths :
    Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths :=
  sharpened_clique_compression_beyond_nineteen_twentieths_holds

public theorem balancedTwoPartitionRectangleBarrier :
    Claim.balancedTwoPartitionRectangleBarrier :=
  balanced_two_partition_rectangle_barrier_holds

end TruthMines.Results.FrobeniusJordanCrossingWires
