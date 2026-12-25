module

public import TruthMines.Results.PlanarSignUncertainty.Statement
import TruthMines.Results.PlanarSignUncertainty.PlanarUpperBoundCertificate

/-!
# Proof Entry Point for Planar Positive Sign Uncertainty
-/

set_option autoImplicit false

namespace TruthMines.Results.PlanarSignUncertainty

/-- Proof of `Claim.planarSignUncertaintyUpperBound_proved` (`A₊(2) ≤ 3021 / 4000`). -/
public theorem planarSignUncertaintyUpperBound_proved :
    Claim.planarSignUncertaintyUpperBound_proved :=
  planarSignUncertaintyPlus_le

end TruthMines.Results.PlanarSignUncertainty
