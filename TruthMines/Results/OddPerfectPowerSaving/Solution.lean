module

public import TruthMines.Results.OddPerfectPowerSaving.Statement
import TruthMines.Results.OddPerfectPowerSaving.Main

/-!
# Solutions for the Polynomial Power-Saving Bound on Prime Divisors of Odd Perfect Numbers
-/

namespace TruthMines.Results.OddPerfectPowerSaving

public theorem prime_divisor_power_saving : Claim.prime_divisor_power_saving :=
  prime_divisor_power_saving_proof

public theorem largest_prime_factor_power_saving : Claim.largest_prime_factor_power_saving :=
  largest_prime_factor_power_saving_proof

end TruthMines.Results.OddPerfectPowerSaving
