module

public import TruthMines.Results.MinimumComparisonSorting.Statement
import TruthMines.Results.MinimumComparisonSorting.RefractoryBoundaryPenetration

set_option autoImplicit false

namespace TruthMines.Results.MinimumComparisonSorting

open TruthMines.MinimumComparisonSorting

public theorem refractoryIslandPenetrationAt89 : Claim.refractoryIslandPenetrationAt89 :=
  ⟨minSortingComparisons_89_le, minSortingComparisons_89_lt_fordJohnson⟩

public theorem refractoryUpperEndpointPenetration : Claim.refractoryUpperEndpointPenetration :=
  fun r _ => minSortingComparisons_dilated_batch4_le r

end TruthMines.Results.MinimumComparisonSorting
