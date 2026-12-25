module

public import TruthMines.Results.FusionSystemDadeCancellation.Statement
import TruthMines.Results.FusionSystemDadeCancellation.Main

set_option autoImplicit false

namespace TruthMines.Results.FusionSystemDadeCancellation

open FusionSystemOn

public theorem abstractFusionSystemDadeCancellation :
    Claim.abstractFusionSystemDadeCancellation :=
  fun _ _ _ _ _ _ F hPGrp hNt hSat hNS _ w_d α d cRepsF chReps cRepsN =>
    klls_conjecture_2_12_dade F hPGrp hNt hSat hNS w_d α d cRepsF chReps cRepsN

public theorem abstractFusionSystemKnorrRobinsonCancellation :
    Claim.abstractFusionSystemKnorrRobinsonCancellation :=
  fun _ _ _ _ _ _ F hPGrp hNt hSat hNS _ wStar α cRepsF chReps cRepsN kF kN hKF hKN =>
    klls_conjecture_2_11_knorr_robinson F hPGrp hNt hSat hNS wStar α cRepsF chReps cRepsN kF kN hKF hKN

public theorem abstractLocalWeightAlternatingSum :
    Claim.abstractLocalWeightAlternatingSum :=
  fun _ _ _ _ _ _ F hPGrp hNt hSat hNS _ zLocal α cRepsF chReps cRepsN =>
    local_weight_alternating_sum F hPGrp hNt hSat hNS zLocal α cRepsF chReps cRepsN

end TruthMines.Results.FusionSystemDadeCancellation
