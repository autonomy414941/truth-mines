module

public import TruthMines.Results.ProuhetTarryEscott11.Statement
import TruthMines.Results.ProuhetTarryEscott11.TriadicLowerBound
import TruthMines.Results.ProuhetTarryEscott11.TriadicSharpnessSolution

/-!
# Solutions for the Ideal Prouhet–Tarry–Escott Problem at Size 11 (`ℤ_[3]` Resolution)
-/

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscott11

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

public theorem padic3_pow_6_dvd_of_isIdealPtePolyPair11 :
    Claim.padic3_pow_6_dvd_of_isIdealPtePolyPair11 :=
  fun h => padic3_pow_6_dvd_of_isIdealPtePolyPair11_proof h

public theorem triadic_size11_ideal_pte_power_dvd_iff :
    Claim.triadic_size11_ideal_pte_power_dvd_iff :=
  triadic_size11_ideal_pte_power_dvd_iff_proof

public theorem triadicIdealPte11SharpnessTheorem : Claim.triadicIdealPte11SharpnessTheorem :=
  ⟨triadic_size11_ideal_pte_power_dvd_iff_proof,
    ⟨triadicSharpnessRoots, ((-178 * 3 ^ 6 : ℤ) : ℤ_[3]),
      triadicSharpnessRoots_isIdealPtePolyPair,
      triadicSharpnessRoots_hasVanishingOddMomentsUpTo4,
      triadicSharpnessRoots_hasEqualPowerSumsUpTo10,
      fun _ _ hij => triadicSharpnessRoots_pairwise_distinct hij,
      triadicSharpnessRoots_ne_neg,
      triadicSharpness_constant_padic_valuation.1,
      triadicSharpness_constant_padic_valuation.2⟩⟩

end TruthMines.Results.ProuhetTarryEscott11
