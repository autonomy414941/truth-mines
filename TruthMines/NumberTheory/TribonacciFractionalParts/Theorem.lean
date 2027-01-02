module

public import TruthMines.NumberTheory.TribonacciFractionalParts.Statement
import TruthMines.NumberTheory.TribonacciFractionalParts.Proof.FractionalPartAsymptotics

set_option autoImplicit false

namespace TruthMines.NumberTheory.TribonacciFractionalParts

public theorem cloitreTribonacci_lower_2_div_5_iff : Claim.cloitreTribonacci_lower_2_div_5_iff :=
  tribonacciFractSum_lower_2_div_5_reduction

public theorem tribonacciFractSumAboveTwoDivFiveTendsto :
    Claim.tribonacciFractSumAboveTwoDivFiveTendsto :=
  tribonacciFractSum_above_2_div_5_tendsto

public theorem tribonacciFractSumAsymptoticWindow : Claim.tribonacciFractSumAsymptoticWindow :=
  fun hε => tribonacciFractSum_asymptotic_window hε

public theorem tribonacciFractSumPointwiseL1LowerBound :
    Claim.tribonacciFractSumPointwiseL1LowerBound :=
  fun ω _ hε => tribonacciFractSum_pointwise_L1_lower_bound ω hε

end TruthMines.NumberTheory.TribonacciFractionalParts
