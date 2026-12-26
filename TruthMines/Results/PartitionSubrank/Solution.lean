module

public import TruthMines.Results.PartitionSubrank.Statement
import TruthMines.Results.PartitionSubrank.Box
import TruthMines.Results.PartitionSubrank.Subrank
import TruthMines.Results.PartitionSubrank.Extremal
import TruthMines.Results.PartitionSubrank.Complete
import TruthMines.Results.PartitionSubrank.Ramsey
import TruthMines.Results.PartitionSubrank.Boxes
import TruthMines.Results.PartitionSubrank.Rectangular

/-!
# Solutions for Partition Rank from Subrank and Multilinear Ramsey Numbers
-/

namespace TruthMines.Results.PartitionSubrank

public theorem bound : Claim.bound :=
  fun hn T h => bound_proof hn T h

public theorem universal : Claim.universal :=
  fun h => universal_proof h

public theorem subrank_bound : Claim.subrank_bound :=
  fun hn T => subrank_bound_proof hn T

public theorem diagonal_full : Claim.diagonal_full :=
  fun K _ hn N => diagonal_full_proof K hn N

public theorem extremal : Claim.extremal :=
  fun K _ hn r hr => extremal_proof K hn r hr

public theorem ordered_bound : Claim.ordered_bound :=
  fun hn hr T h => ordered_bound_proof hn hr T h

public theorem ordered_ramsey : Claim.ordered_ramsey :=
  fun hn T hd => ordered_ramsey_proof hn T hd

public theorem box_ramsey : Claim.box_ramsey :=
  fun hn F hd => box_ramsey_proof hn F hd

public theorem alternating_ramsey : Claim.alternating_ramsey :=
  fun hn F hd => alternating_ramsey_proof hn F hd

public theorem rectangular_ramsey : Claim.rectangular_ramsey :=
  fun hn F hd => rectangular_ramsey_proof hn F hd

end TruthMines.Results.PartitionSubrank
