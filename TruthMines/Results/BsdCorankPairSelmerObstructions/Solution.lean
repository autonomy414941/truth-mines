module

public import TruthMines.Results.BsdCorankPairSelmerObstructions.Statement
import TruthMines.Results.BsdCorankPairSelmerObstructions.UnconditionalCorankPairShaAndClassRank

set_option autoImplicit false

namespace TruthMines.Results.BsdCorankPairSelmerObstructions

public theorem dasDeMondalTheorem1_2ClassCongruence_false :
    Claim.dasDeMondalTheorem1_2ClassCongruence_false := by
  intro h
  rcases dasDeMondal_theorem1_2_counterexample_verified_aux with
    ⟨ht_ev, ht_ge, hinj, hmod5, hq_p, hq_m, hne_q, _, _, hrank, hleg, hcong, _, hnot_cong⟩
  exact hnot_cong (h 4 dasDeMondalCounterexamplePrimes dasDeMondalCounterexamplePrimes_prime_and_mod8.1
    131 hq_p ht_ev ht_ge hinj hmod5 hq_m hne_q hrank hleg hcong)

public theorem dasDeMondal_theorem1_2_counterexample_verified :
    Claim.dasDeMondal_theorem1_2_counterexample_verified := by
  rcases dasDeMondal_theorem1_2_counterexample_verified_aux with
    ⟨ht_ev, ht_ge, hinj, hmod5, hq_p, hq_m, hne_q, hsqP, hsqn, hrank, hleg, hcong, hpt, hnot_cong⟩
  exact ⟨dasDeMondalCounterexamplePrimes_prime_and_mod8.1, hq_p,
    ht_ev, ht_ge, hinj, hmod5, hq_m, hne_q, hsqP, hsqn, hrank, hleg, hcong, hpt, hnot_cong⟩

public theorem freeRankPair_twin_2035 : Claim.freeRankPair_twin_2035 :=
  freeRankPair_twin_2035_aux

public theorem freeRankPair_3790603195 : Claim.freeRankPair_3790603195 :=
  freeRankPair_3790603195_aux

public theorem adelicTwoCoveringSoluble_diagonal_family :
    Claim.adelicTwoCoveringSoluble_diagonal_family :=
  fun hP_pos hq_pos hP_mod8 hP_primes hq_primes =>
    adelicTwoCoveringSoluble_diagonal_family_aux hP_pos hq_pos hP_mod8 hP_primes hq_primes

public theorem adelicTwoCoveringSoluble_25715 : Claim.adelicTwoCoveringSoluble_25715 :=
  adelicTwoCoveringSoluble_25715_aux

public theorem adelicTwoCoveringSoluble_414859355 : Claim.adelicTwoCoveringSoluble_414859355 :=
  adelicTwoCoveringSoluble_414859355_aux

end TruthMines.Results.BsdCorankPairSelmerObstructions
