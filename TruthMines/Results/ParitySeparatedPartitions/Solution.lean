module

public import TruthMines.Results.ParitySeparatedPartitions.Statement
import TruthMines.Results.ParitySeparatedPartitions.MainTheorems

/-!
# Solution for Parity-Separated Integer Partitions
-/

set_option autoImplicit false

namespace TruthMines.Results.ParitySeparatedPartitions

public theorem paritySeparatedEvenBiasBW :
    Claim.paritySeparatedEvenBiasBW :=
  fun _ heven hn => even_bw_q_ed_ou_lt_q_od_eu heven hn

public theorem paritySeparatedOddBiasAndrews :
    Claim.paritySeparatedOddBiasAndrews :=
  fun _ hodd hn => odd_andrews_q_od_eu_lt_q_ed_ou hodd hn

public theorem paritySeparatedRatioFiveEvenAndrews :
    Claim.paritySeparatedRatioFiveEvenAndrews :=
  fun _ heven hn => even_andrews_5_mul_q_od_eu_lt_q_eu_od heven hn

public theorem paritySeparatedRatioTwoBW :
    Claim.paritySeparatedRatioTwoBW :=
  fun _ hn => bw_two_mul_p_ed_ou_lt_p_ou_ed hn

public theorem paritySeparatedUpperHalfBoundBW :
    Claim.paritySeparatedUpperHalfBoundBW :=
  fun _ hn => q_ed_ou_bw_le_partCount_half hn

public theorem paritySeparatedRatioFiveOddAndrews :
    Claim.paritySeparatedRatioFiveOddAndrews :=
  fun _ hodd hn => odd_andrews_5_mul_q_od_eu_lt_q_eu_od hodd hn

public theorem paritySeparatedEvenBiasAndrews :
    Claim.paritySeparatedEvenBiasAndrews :=
  fun _ heven hn => even_andrews_q_od_eu_lt_q_ed_ou heven hn

public theorem paritySeparatedRatioFiveAllGe61Andrews :
    Claim.paritySeparatedRatioFiveAllGe61Andrews :=
  fun _ hn => andrews_5_mul_q_od_eu_lt_q_eu_od_of_ge_61 hn

public theorem paritySeparatedFourMulQOdEuLtPartCountHalf :
    Claim.paritySeparatedFourMulQOdEuLtPartCountHalf :=
  fun _ heven hn => even_andrews_4_mul_q_od_eu_lt_partCount_half heven hn

public theorem paritySeparatedSharpBoundaryWitnesses :
    Claim.paritySeparatedSharpBoundaryWitnesses :=
  sharp_boundary_witnesses

end TruthMines.Results.ParitySeparatedPartitions
