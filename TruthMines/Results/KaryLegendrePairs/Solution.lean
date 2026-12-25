module

public import TruthMines.Results.KaryLegendrePairs.Statement
import TruthMines.Results.KaryLegendrePairs.MainTheorems

set_option autoImplicit false

namespace TruthMines.Results.KaryLegendrePairs

public theorem odd_prime_pow_theorem5_and_butsonHadamard :
    Claim.odd_prime_pow_theorem5_and_butsonHadamard :=
  @odd_prime_pow_theorem5_and_butsonHadamard_aux

public theorem butsonHadamard_of_pow_2 : Claim.butsonHadamard_of_pow_2 :=
  @butsonHadamard_of_pow_2_aux

public theorem negOneIn2Subgroup_odd_theorem5_and_butsonHadamard :
    Claim.negOneIn2Subgroup_odd_theorem5_and_butsonHadamard :=
  @negOneIn2Subgroup_odd_theorem5_and_butsonHadamard_aux

public theorem negOneIn2Subgroup_even_theorem5_and_butsonHadamard :
    Claim.negOneIn2Subgroup_even_theorem5_and_butsonHadamard :=
  @negOneIn2Subgroup_even_theorem5_and_butsonHadamard_aux

public theorem butsonHadamard_of_lt_14 : Claim.butsonHadamard_of_lt_14 :=
  @butsonHadamard_of_lt_14_aux

public theorem norm_2_barrier_witnesses : Claim.norm_2_barrier_witnesses :=
  norm_2_barrier_witnesses_aux

public theorem oddPrimePowLegendreButson_proved : Claim.oddPrimePowLegendreButson_proved :=
  oddPrimePowLegendreButson_proved_aux

public theorem negOneIn2SubgroupLegendreButson_proved :
    Claim.negOneIn2SubgroupLegendreButson_proved :=
  negOneIn2SubgroupLegendreButson_proved_aux

end TruthMines.Results.KaryLegendrePairs
