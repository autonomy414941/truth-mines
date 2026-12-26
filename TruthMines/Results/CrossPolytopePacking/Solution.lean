module

public import TruthMines.Results.CrossPolytopePacking.Statement
import TruthMines.Results.CrossPolytopePacking.Density
import TruthMines.Results.CrossPolytopePacking.Packing
import TruthMines.Results.CrossPolytopePacking.Abc

/-!
# Solutions for Translative Cross-Polytope Packing and Exceptional `abc` Triples
-/

namespace TruthMines.Results.CrossPolytopePacking

public theorem cross_polytope_density : Claim.cross_polytope_density :=
  cross_polytope_density_proof

public theorem cross_polytope_packing : Claim.cross_polytope_packing :=
  cross_polytope_packing_proof

public theorem exceptional_log : Claim.exceptional_log :=
  fun hκ hlt A => exceptional_log_proof hκ hlt A

public theorem infinitely_many_exceptional : Claim.infinitely_many_exceptional :=
  fun hκ hlt => infinitely_many_exceptional_proof hκ hlt

public theorem infinitely_many_exceptional_67807 : Claim.infinitely_many_exceptional_67807 :=
  infinitely_many_exceptional_67807_proof

end TruthMines.Results.CrossPolytopePacking
