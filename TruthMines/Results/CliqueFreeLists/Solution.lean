module

public import TruthMines.Results.CliqueFreeLists.Statement
import TruthMines.Results.CliqueFreeLists.Main

/-!
# Solution for List Coloring of Small Clique-Free Degenerate Graphs
-/

namespace TruthMines.Results.CliqueFreeLists

public theorem list_coloring.{u, v} : Claim.list_coloring.{u, v} :=
  fun r hr {_} he => list_coloring_proof.{u, v} r hr he

public theorem exponential_order.{u} : Claim.exponential_order.{u} :=
  fun r hr => exponential_order_proof.{u} r hr

end TruthMines.Results.CliqueFreeLists
