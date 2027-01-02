module

public import TruthMines.Complexity.DepthThreeInnerProductCircuits.Statement
import TruthMines.Complexity.DepthThreeInnerProductCircuits.Proof.Lower
import TruthMines.Complexity.DepthThreeInnerProductCircuits.Proof.Upper

/-!
# Proofs for Depth-Three Bounded-Fan-In Circuit Bounds for Inner Product (`k ≥ 3`)
-/

namespace TruthMines.Complexity.DepthThreeInnerProductCircuits

/-- Non-trivial `Σ_3^3` circuit lower bound for Inner Product (`k = 3`). -/
public theorem innerProduct_sigma3_three_lower : Claim.innerProduct_sigma3_three_lower :=
  fun hn C hk hcomp => innerProduct_sigma3_three_lower_proof hn C hk hcomp

/-- All-`k` `Σ_3^k` circuit lower bound for Inner Product (`k ≥ 2`, advancing `k ≥ 4`). -/
public theorem innerProduct_sigma3_all_k_lower : Claim.innerProduct_sigma3_all_k_lower :=
  fun hk2 hn C hk hcomp => innerProduct_sigma3_all_k_lower_proof hk2 hn C hk hcomp

/-- Improved `Σ_3^3` circuit upper bound for Inner Product (`k = 3`). -/
public theorem innerProduct_sigma3_three_upper : Claim.innerProduct_sigma3_three_upper :=
  fun n hn => innerProduct_sigma3_three_upper_proof n hn

end TruthMines.Complexity.DepthThreeInnerProductCircuits
