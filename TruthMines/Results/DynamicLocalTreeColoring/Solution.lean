module

public import TruthMines.Results.DynamicLocalTreeColoring.Statement
import TruthMines.Results.DynamicLocalTreeColoring.ForestLemmas
import TruthMines.Results.DynamicLocalTreeColoring.DiagonalShift

/-!
# Proofs of `dynamic-LOCAL` 3-Coloring Claims on Unrooted Trees
-/

namespace TruthMines.Results.DynamicLocalTreeColoring

public theorem exists_tree_completion : Claim.exists_tree_completion :=
  fun hn P => exists_tree_completionImpl hn P

public theorem nonempty_dynamicLocalThreeColorAlg_self :
    Claim.nonempty_dynamicLocalThreeColorAlg_self :=
  fun n => nonempty_dynamicLocalThreeColorAlg_selfImpl n

public theorem dynamic_tree_three_coloring_tower_lower_bound :
    Claim.dynamic_tree_three_coloring_tower_lower_bound :=
  fun hn h => dynamic_tree_three_coloring_tower_lower_boundImpl hn h

public theorem no_constant_locality_dynamic_tree_three_coloring :
    Claim.no_constant_locality_dynamic_tree_three_coloring :=
  no_constant_locality_dynamic_tree_three_coloringImpl

end TruthMines.Results.DynamicLocalTreeColoring
