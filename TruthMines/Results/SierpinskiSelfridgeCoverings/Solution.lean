module

public import TruthMines.Results.SierpinskiSelfridgeCoverings.Statement
import TruthMines.Results.SierpinskiSelfridgeCoverings.SelfridgeCandidateOrderBounds

/-!
# Solutions for the Sierpiński Number Problem and Selfridge's Conjecture
-/

set_option autoImplicit false

namespace TruthMines.Results.SierpinskiSelfridgeCoverings

public theorem selfridgeCandidatesHighOrderCoveringBarrier :
    Claim.selfridgeCandidatesHighOrderCoveringBarrier :=
  ⟨fun _ _ hk hcov => exists_prime_multOrderTwo_gt_300_all_candidates hk hcov,
   fun _ _ hk hcov => four_selfridge_candidates_order_ge_99008 hk hcov,
   fun _ _ hk hcov => zero_loop_polignac_candidates_card_ge_7574 hk hcov⟩

public theorem quintillionCubicOrderCoveringBoundLowestCandidate :
    Claim.quintillionCubicOrderCoveringBoundLowestCandidate :=
  fun _ hcov => card_primes_cube_order_covering_21181 hcov

public theorem unconditionalQuadraticOrderCoveringBoundPenultimateCandidate :
    Claim.unconditionalQuadraticOrderCoveringBoundPenultimateCandidate :=
  fun _ hcov => card_primes_sq_order_covering_55459 hcov

public theorem landmarkBrierAndFourthPowerSierpinskiFamilies :
    Claim.landmarkBrierAndFourthPowerSierpinskiFamilies :=
  ⟨isSierpinskiNumber_selfridge,
   ⟨prime_mendelsohn, isSierpinskiNumber_mendelsohn⟩,
   isRieselNumber_riesel,
   isBrierNumber_clavier_progression,
   (fun m => (isSierpinskiNumber_filaseta_izotov_fourth_power m).1)⟩

end TruthMines.Results.SierpinskiSelfridgeCoverings
