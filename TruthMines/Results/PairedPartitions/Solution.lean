module

public import TruthMines.Results.PairedPartitions.Statement
public import TruthMines.Results.PairedPartitions.Packing
public import TruthMines.Results.PairedPartitions.Expansion

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

public theorem criterion : Claim.criterion := criterion_bound

public theorem family : Claim.family := family_bound

public theorem expansion : Claim.expansion := expansion_bound

end TruthMines.Results.PairedPartitions
