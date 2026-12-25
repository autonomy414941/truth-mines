module

public import TruthMines.Results.RieselNumberProblem.Statement
import TruthMines.Results.RieselNumberProblem.PrimeGridRieselCandidateBarriers

/-!
# Solutions for the Riesel Number Problem
-/

set_option autoImplicit false

namespace TruthMines.Results.RieselNumberProblem

open TruthMines.Results.SierpinskiSelfridgeCoverings

public theorem rieselMinimumCoveringCardinalityBarrier :
    Claim.rieselMinimumCoveringCardinalityBarrier :=
  ⟨fun _ _ hk h => six_le_card_of_isRieselPrimeCoveringSet hk h,
   fun _ _ h => six_le_card_of_isPrimeCoveringSet h,
   card_6_riesel_covering_landmark⟩

public theorem oddSquareProgressionRieselFamily :
    Claim.oddSquareProgressionRieselFamily :=
  fun t => isRieselNumber_odd_sq_progression t

public theorem primeGridRieselCandidatesOrderBarrier :
    Claim.primeGridRieselCandidatesOrderBarrier :=
  ⟨fun _ h => card_primes_sq_dvd_multOrderTwo_23669_ge h,
   fun _ h => card_primes_sq_dvd_multOrderTwo_31859_ge h,
   fun _ h => card_primes_cube_dvd_multOrderTwo_81041_ge h,
   fun _ h => card_primes_cube_dvd_multOrderTwo_121889_ge h,
   fun _ h => card_primes_cube_dvd_multOrderTwo_129007_ge h⟩

end TruthMines.Results.RieselNumberProblem
