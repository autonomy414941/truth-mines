module

public import TruthMines.Results.PrimePolynomialPowerFree.Statement
import TruthMines.Results.PrimePolynomialPowerFree.Results

/-!
# Proofs of Power-Free Polynomial Value Claims at Prime Arguments
-/

namespace TruthMines.Results.PrimePolynomialPowerFree

public theorem family_progression_power_free : Claim.family_progression_power_free :=
  fun hℱ hk hq ha => family_progression_power_free_proof hℱ hk hq ha

public theorem family_progression_positivity_dichotomy :
    Claim.family_progression_positivity_dichotomy :=
  fun hℱ hk hq ha => family_progression_positivity_dichotomy_proof hℱ hk hq ha

public theorem prime_power_free : Claim.prime_power_free :=
  fun hF hk => prime_power_free_proof hF hk

public theorem prime_squarefree_values : Claim.prime_squarefree_values :=
  fun hF => prime_squarefree_values_proof hF

public theorem prime_squarefree_dichotomy : Claim.prime_squarefree_dichotomy :=
  fun hF => prime_squarefree_dichotomy_proof hF

end TruthMines.Results.PrimePolynomialPowerFree
