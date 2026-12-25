module

public import TruthMines.Results.PermRootParity.Statement
import TruthMines.Results.PermRootParity.SufficiencyClassification

set_option autoImplicit false

namespace TruthMines.Results.PermRootParity

public theorem signedRootCount_eq_zero_dvd : Claim.signedRootCount_eq_zero_dvd :=
  fun hk hc hT => signedRootCount_eq_zero_dvd_aux hk hc hT

public theorem riveraSignedRootDivisibility : Claim.riveraSignedRootDivisibility :=
  fun _ _ hk _ hc hT => signedRootCount_eq_zero_dvd_aux hk hc hT

public theorem signedRootExactPadicValuation : Claim.signedRootExactPadicValuation :=
  fun _ _ _ _ hk =>
    ⟨fun hc hdvd => padicValInt_signedRootCount_eq_of_dvd hk hc hdvd,
     fun hc hdvd => padicValInt_signedRootCount_eq_of_dvd_sub_one hk hc hdvd⟩

public theorem smooth2And3SignedRootZeros : Claim.smooth2And3SignedRootZeros :=
  fun _ _ _ ha hc => signedRootCount_2_3_smooth_eq_zero_iff ha hc

public theorem smallSufficiencySignedRootZeros : Claim.smallSufficiencySignedRootZeros :=
  fun _ _ hk hc => signedRootCount_eq_zero_iff_dvd_of_mem_small hk hc

public theorem signedRootSufficiencyExactSet : Claim.signedRootSufficiencyExactSet :=
  fun _ hc => forall_dvd_signedRootCount_eq_zero_iff hc

public theorem canonicalProductSignedRootZeros : Claim.canonicalProductSignedRootZeros :=
  fun _ hc => signedRootCount_mul_pred_eq_zero_iff hc

end TruthMines.Results.PermRootParity
