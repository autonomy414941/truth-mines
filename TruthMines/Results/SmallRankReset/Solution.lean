module

public import TruthMines.Results.SmallRankReset.Statement
import TruthMines.Results.SmallRankReset.Threshold

/-!
# Proofs for Superlinear Reset Thresholds of Small-Rank Automata
-/

namespace TruthMines.Results.SmallRankReset

public theorem modular_resetThreshold : Claim.modular_resetThreshold :=
  fun hr hrn hcop => modular_resetThreshold_proof hr hrn hcop

public theorem padded_resetThreshold : Claim.padded_resetThreshold :=
  fun hr hrm hmn hcop => padded_resetThreshold_proof hr hrm hmn hcop

public theorem small_rank_strongly_connected_family : Claim.small_rank_strongly_connected_family :=
  fun r hr => small_rank_strongly_connected_family_proof r hr

public theorem small_rank_all_orders_lower_bound : Claim.small_rank_all_orders_lower_bound :=
  fun n hn => small_rank_all_orders_lower_bound_proof n hn

end TruthMines.Results.SmallRankReset
