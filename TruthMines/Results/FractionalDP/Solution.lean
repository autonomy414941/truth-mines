module

public import TruthMines.Results.FractionalDP.Statement
import TruthMines.Results.FractionalDP.Bounds

/-!
# Solution for Fractional DP-Coloring of Fan-Free Degenerate Graphs
-/

namespace TruthMines.Results.FractionalDP

public theorem density.{u, v} : Claim.density.{u, v} :=
  fun hd hx hl degen free => density_proof.{u, v} hd hx hl degen free

public theorem fractional_dp.{u, v} : Claim.fractional_dp.{u, v} :=
  fun t {_} hε => fractional_dp_proof.{u, v} t hε

end TruthMines.Results.FractionalDP
