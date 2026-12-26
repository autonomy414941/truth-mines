module

public import TruthMines.Results.CliqueFreeFractional.Statement
import TruthMines.Results.CliqueFreeFractional.Main

/-!
# Solution for Sublinear Fractional Coloring of Clique-Free Degenerate Graphs
-/

namespace TruthMines.Results.CliqueFreeFractional

public theorem fractional_coloring.{u} : Claim.fractional_coloring.{u} :=
  fun r hr {_} he => fractional_coloring_proof.{u} r hr he

end TruthMines.Results.CliqueFreeFractional
