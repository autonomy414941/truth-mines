module

public import TruthMines.Results.HypercubeC6Turan.Statement
import TruthMines.Results.HypercubeC6Turan.Main

/-!
# Proofs for the Hypercube `C₆` Edge Turán Density
-/

set_option autoImplicit false

namespace TruthMines.Results.HypercubeC6Turan

/-- Proof of `Claim.hypercubeC6EdgeDensityBound` from `hypercube_c6_edge_density_le`. -/
public theorem hypercubeC6EdgeDensityBound : Claim.hypercubeC6EdgeDensityBound :=
  fun _ hn _ _ hG => hypercube_c6_edge_density_le hn hG

/-- Proof of `Claim.hypercubeC6FiniteBeatsBaber` from `hypercube_c6_edge_density_lt_baber`. -/
public theorem hypercubeC6FiniteBeatsBaber : Claim.hypercubeC6FiniteBeatsBaber :=
  fun _ hn _ _ hG => hypercube_c6_edge_density_lt_baber hn hG

/-- Proof of `Claim.hypercubeC6AsymptoticDensityBound` from `hypercube_c6_eventually_lt`. -/
public theorem hypercubeC6AsymptoticDensityBound : Claim.hypercubeC6AsymptoticDensityBound :=
  hypercube_c6_eventually_lt

end TruthMines.Results.HypercubeC6Turan
