module

public import TruthMines.Results.MetacyclicGroupDeterminants.Statement
import TruthMines.Results.MetacyclicGroupDeterminants.MainTheorems

set_option autoImplicit false

namespace TruthMines.Results.MetacyclicGroupDeterminants

public theorem metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved :
    Claim.metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved :=
  fun _ _ hpGe =>
    ⟨not_isGroupDeterminant_pow_two_mul_add_three_aux hpGe,
     not_isGroupDeterminant_neg_pow_two_mul_add_three_aux hpGe⟩

public theorem metacyclicGroupDeterminantDivisibilityThreshold_proved :
    Claim.metacyclicGroupDeterminantDivisibilityThreshold_proved :=
  fun _ _ hodd F hdvd => dvd_pow_two_mul_add_three_of_dvd_groupDet_aux hodd F hdvd

public theorem dvd_pow_two_mul_add_three_of_dvd_groupDet :
    Claim.dvd_pow_two_mul_add_three_of_dvd_groupDet :=
  fun hodd F hdvd => dvd_pow_two_mul_add_three_of_dvd_groupDet_aux hodd F hdvd

public theorem not_isGroupDeterminant_pow_two_mul_add_three :
    Claim.not_isGroupDeterminant_pow_two_mul_add_three :=
  fun hpGe => not_isGroupDeterminant_pow_two_mul_add_three_aux hpGe

public theorem not_isGroupDeterminant_neg_pow_two_mul_add_three :
    Claim.not_isGroupDeterminant_neg_pow_two_mul_add_three :=
  fun hpGe => not_isGroupDeterminant_neg_pow_two_mul_add_three_aux hpGe

end TruthMines.Results.MetacyclicGroupDeterminants
