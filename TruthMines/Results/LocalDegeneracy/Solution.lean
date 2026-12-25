module

public import TruthMines.Results.LocalDegeneracy.Statement
import TruthMines.Results.LocalDegeneracy.Bounds

/-!
# Proofs for List Coloring with Degeneracy and Maximum Degree Bounds
-/

namespace TruthMines.Results.LocalDegeneracy

universe u v

public theorem list_coloring : Claim.list_coloring.{u, v} :=
  @list_coloring_proof.{u, v}

public theorem colorable : Claim.colorable.{u} :=
  @colorable_proof.{u}

end TruthMines.Results.LocalDegeneracy
