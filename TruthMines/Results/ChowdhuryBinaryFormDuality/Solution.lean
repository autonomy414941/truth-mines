module

public import TruthMines.Results.ChowdhuryBinaryFormDuality.Statement
import TruthMines.Results.ChowdhuryBinaryFormDuality.FrobeniusSlackAndThresholdExcess
import TruthMines.Results.ChowdhuryBinaryFormDuality.HigherDimDualDegreeOneRigidity
import TruthMines.Results.ChowdhuryBinaryFormDuality.SubArcTransferAndGeneralRigidity

/-!
# Solutions for Characteristic-Free Local GRS Binary-Form Duality and Frobenius-Socle Slack
-/

set_option autoImplicit false

namespace TruthMines.Results.ChowdhuryBinaryFormDuality

public theorem characteristicFreeLocalBinaryFormDuality :
    Claim.characteristicFreeLocalBinaryFormDuality :=
  fun _ _ _ _ _ _ hm _ hv y => chowdhury_leftKernel_iff_local_binaryForm hm hv y

public theorem projectivePlaneDualDegreeOneConicCriterion :
    Claim.projectivePlaneDualDegreeOneConicCriterion :=
  ⟨fun _ _ hTwo _ _ hm _ hv =>
      chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_liesOnPlaneConic hTwo hm hv,
   fun _ _ _ _ _ _ hb hm _ hv =>
      chowdhury_dualDegreeOne_charTwo_nonzero_leftKernel hb hm hv,
   fun _ _ _ _ _ hb hm v y =>
      chowdhury_higherDim_dualDegreeOne_zeroExcess_charThree_leftKernel_iff hb hm v y⟩

public theorem universalGaleComplementKernelAndFunctorialTransfers :
    Claim.universalGaleComplementKernelAndFunctorialTransfers :=
  ⟨fun _ _ _ hb _ hv =>
      ⟨galeComplementKernelVec_in_leftKernel hb _, galeComplementKernelVec_ne_zero_of_isArc hv⟩,
   fun _ _ _ _ _ _ _ _ hb hm hmSub _ hv _ hJ _ hy =>
      subArc_leftKernel_transfer hb hm hmSub hv hJ hy,
   fun _ _ _ _ _ _ hb hm _ hv w _ hcPivot _ hy =>
      contracted_leftKernel_transfer hb hm hv w hcPivot hy⟩

public theorem firstOpen_frobeniusSlack_eq_zero_iff :
    Claim.firstOpen_frobeniusSlack_eq_zero_iff :=
  fun p h hp hpNeTwo hh => firstOpen_frobeniusSlack_eq_zero_iff_proof p h hp hpNeTwo hh

public theorem charThree_firstOpen_level_nrc_rank_deficient.{u} :
    Claim.charThree_firstOpen_level_nrc_rank_deficient.{u} :=
  fun _ _ _ _ hk _ hv => charThree_firstOpen_level_nrc_rank_deficient_proof hk hv

end TruthMines.Results.ChowdhuryBinaryFormDuality
