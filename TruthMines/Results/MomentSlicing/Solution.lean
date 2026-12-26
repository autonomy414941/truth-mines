module

public import TruthMines.Results.MomentSlicing.Statement
import TruthMines.Results.MomentSlicing.Endpoint

/-!
# Solution: Inverse sliced transport under polynomial tails
-/

noncomputable section

namespace TruthMines.Results.MomentSlicing

public theorem endpoint : Claim.endpoint :=
  fun hm hd hv hq hμ hν => TruthMines.MomentSlicing.endpoint hm hd hv hq hμ hν

public theorem first_moment : Claim.first_moment :=
  fun hm hd hv hq hμ hν h₁ h₂ => TruthMines.MomentSlicing.first_moment hm hd hv hq hμ hν h₁ h₂

end TruthMines.Results.MomentSlicing
