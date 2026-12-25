module

public import TruthMines.Results.SelfDualConverseSharpness.Statement
import TruthMines.Results.SelfDualConverseSharpness.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.SelfDualConverseSharpness

public theorem adrian_stevens_conjecture_3_10_refuted_and_sharp :
    Claim.adrian_stevens_conjecture_3_10_refuted_and_sharp :=
  fun {_ _ _} hN3 hNodd hpN F {_ _} hψF par =>
    adrian_stevens_conjecture_3_10_refuted_and_sharp_aux hN3 hNodd hpN F hψF par

public theorem adrian_stevens_counterexample_Qp5_GL6 :
    Claim.adrian_stevens_counterexample_Qp5_GL6 :=
  fun par => adrian_stevens_counterexample_Qp5_GL6_aux par

end TruthMines.Results.SelfDualConverseSharpness
