module

public import TruthMines.Results.PrimitiveWeirdPrimePowers.Statement
import TruthMines.Results.PrimitiveWeirdPrimePowers.LargestPrimeSquareWitnesses
import TruthMines.Results.PrimitiveWeirdPrimePowers.HaslerPrimitivityCriterion
import TruthMines.Results.PrimitiveWeirdPrimePowers.OddWeirdFactorBounds

set_option autoImplicit false

namespace TruthMines.Results.PrimitiveWeirdPrimePowers

public theorem primitiveWeirdLargestPrimeSquaredSettlement :
    Claim.primitiveWeirdLargestPrimeSquaredSettlement := by
  rcases witness_70385835920384_primitiveWeird with ⟨hpw, hmax, hsq, _⟩
  refine ⟨⟨70385835920384, hpw, by rwa [hmax]⟩, hpw, by rwa [hmax], ?_⟩
  intro k p q e hk hp hq hp3 hpq he hpw'
  rcases sharp_threshold_two_pow_prime_prime_pow hk hp hq hp3 hpq he hpw' with
    ⟨he2, _, hom, hmin⟩
  exact ⟨he2, hom, hmin⟩

public theorem twoPowPrimePrimeCubeObstruction :
    Claim.twoPowPrimePrimeCubeObstruction :=
  fun _ _ _ _ hk hp hq hp3 hpq he =>
    ⟨not_isPrimitiveAbundant_two_pow_prime_prime_pow hk hp hq hp3 hpq he,
     not_isPrimitiveWeird_two_pow_prime_prime_pow hk hp hq hp3 hpq he⟩

public theorem haslerWeirdPrimitivityReductionAndThreePrimeSettlement :
    Claim.haslerWeirdPrimitivityReductionAndThreePrimeSettlement := by
  refine ⟨fun _ hw hno => hasler_primitivity_iff_of_no_odd_prime_sq_lt_max hw hno, ?_⟩
  intro k p q b c hk hb1 hb2 hc1 hp hq hp3 hpq hw
  rcases hasler_primitivity_iff_two_pow_prime_le_sq_prime_pow hk hb1 hb2 hc1 hp hq hp3 hpq hw with
    ⟨hmax, hiff⟩
  rwa [hmax]

end TruthMines.Results.PrimitiveWeirdPrimePowers
