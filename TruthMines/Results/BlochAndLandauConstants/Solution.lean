module

public import TruthMines.Results.BlochAndLandauConstants.Statement
import TruthMines.Results.BlochAndLandauConstants.MainTheorem

/-!
# Solution for Bloch's and Landau's Constants
-/

set_option autoImplicit false

namespace TruthMines.Results.BlochAndLandauConstants

public theorem blochConstantChenGauthierBound :
    Claim.blochConstantChenGauthierBound :=
  blochConstant_lower_bound

public theorem blochConstantImprovedRadicalBound :
    Claim.blochConstantImprovedRadicalBound :=
  blochConstant_lower_bound_improved

public theorem blochConstantCertifiedRationalBound :
    Claim.blochConstantCertifiedRationalBound :=
  blochConstant_ge_rational

public theorem locallyUnivalentBlochConstantCertifiedRationalBound :
    Claim.locallyUnivalentBlochConstantCertifiedRationalBound :=
  locallyUnivalentBlochConstant_ge_rational

public theorem univalentBlochConstantCertifiedRationalBound :
    Claim.univalentBlochConstantCertifiedRationalBound :=
  univalentBlochConstant_ge_rational

public theorem landauConstantCertifiedRationalBound :
    Claim.landauConstantCertifiedRationalBound :=
  landauConstant_ge_rational

end TruthMines.Results.BlochAndLandauConstants
