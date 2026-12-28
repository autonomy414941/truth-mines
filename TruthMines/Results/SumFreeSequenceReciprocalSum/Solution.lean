module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.Statement
import TruthMines.Results.SumFreeSequenceReciprocalSum.MainBounds

/-!
# Solution for Upper Bounds on Erdős's Sum-Free Sequence Reciprocal Sum Constants

Proves all 3 settled `Claim.*` theorems declared in
`TruthMines.Results.SumFreeSequenceReciprocalSum.Statement` from the pure-kernel
sharded branch-and-bound certificates and lifting theorems in `MainBounds` and
`LiftingAndRestrictedBounds`.
-/

set_option autoImplicit false

namespace TruthMines.Results.SumFreeSequenceReciprocalSum

open TruthMines.SumFreeSequenceReciprocalSum

/-- Proof of `Claim.sumFreeReciprocalConstantAtMost2_68_proved`. -/
public theorem sumFreeReciprocalConstantAtMost2_68_proved :
    Claim.sumFreeReciprocalConstantAtMost2_68_proved :=
  sumFreeReciprocalConstant_le_67_div_25

/-- Proof of `Claim.finiteSumFreeReciprocalSumSub2_68_proved`. -/
public theorem finiteSumFreeReciprocalSumSub2_68_proved :
    Claim.finiteSumFreeReciprocalSumSub2_68_proved :=
  fun _ hF => finsetReciprocalSum_lt_67_div_25 hF

/-- Proof of `Claim.restrictedSumFreeReciprocalConstantAtMost2_15_proved`. -/
public theorem restrictedSumFreeReciprocalConstantAtMost2_15_proved :
    Claim.restrictedSumFreeReciprocalConstantAtMost2_15_proved :=
  sumFreeReciprocalConstantGe2_le_43_div_20

end TruthMines.Results.SumFreeSequenceReciprocalSum
