module

public import TruthMines.Results.HypercubeC10Turan.Statement
import TruthMines.Results.HypercubeC10Turan.Main

/-!
# Proofs for the Hypercube `C₁₀` Edge Turán Density and Pejić's Question
-/

set_option autoImplicit false

namespace TruthMines.Results.HypercubeC10Turan

/-- Disproof of `PejicHypercubeC10EqualsC6Question`: `π_□(C₁₀) ≠ π_□(C₆)`. -/
public theorem pejicHypercubeC10EqualsC6Question_disproved :
    Claim.pejicHypercubeC10EqualsC6Question_disproved :=
  pejic_c10_ne_c6_turan_density

/-- Proof of `Claim.hypercubeC10EdgeDensityBound` from `hypercube_c10_edge_density_le_exact_const`. -/
public theorem hypercubeC10EdgeDensityBound : Claim.hypercubeC10EdgeDensityBound :=
  fun _ hn _ _ hG => hypercube_c10_edge_density_le_exact_const hn hG

/-- Proof of `Claim.hypercubeC10AsymptoticExactBound` from `hypercube_c10_asymptotic_exact_bound`. -/
public theorem hypercubeC10AsymptoticExactBound : Claim.hypercubeC10AsymptoticExactBound :=
  hypercube_c10_asymptotic_exact_bound

/-- Proof of `Claim.hypercubeC10EventualSub27Percent`. -/
public theorem hypercubeC10EventualSub27Percent : Claim.hypercubeC10EventualSub27Percent :=
  ⟨6494827315204, fun _ hn _ _ hG => hypercube_c10_edge_density_lt_27_percent hn hG⟩

/-- Proof of `Claim.conderHypercubeC6LowerBound` from `conder_c6_lower_bound`. -/
public theorem conderHypercubeC6LowerBound : Claim.conderHypercubeC6LowerBound :=
  fun _ hn => conder_c6_lower_bound hn

end TruthMines.Results.HypercubeC10Turan
