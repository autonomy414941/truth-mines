module

public import TruthMines.Results.LocalCarving.Statement
public import TruthMines.Results.LocalCarving.Approximation
public import TruthMines.Results.LocalCarving.Uncrossing

noncomputable section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

public theorem resolution : Claim.resolution := resolution_bound

public theorem approximation : Claim.approximation := approximation_bound

public theorem uncrossing : Claim.uncrossing := uncrossing_bound

end TruthMines.Results.LocalCarving
