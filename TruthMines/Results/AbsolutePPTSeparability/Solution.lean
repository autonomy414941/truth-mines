module

public import TruthMines.Results.AbsolutePPTSeparability.Statement
import TruthMines.Results.AbsolutePPTSeparability.Main

/-!
# Solution for Absolutely PPT Quantum States
-/

set_option autoImplicit false

namespace TruthMines.Results.AbsolutePPTSeparability

public theorem allDimensionWernerStatesAPPTCharacterization :
    Claim.allDimensionWernerStatesAPPTCharacterization :=
  fun _ hn α => wernerState_isAbsolutelyPPT_iff hn α

public theorem allDimensionTraceNormCovarianceMatrixAPPTNonDetection.{u, v} :
    Claim.allDimensionTraceNormCovarianceMatrixAPPTNonDetection.{u, v} := by
  intro _ _ _ _ _ _ _ _ hm hn _ hρ _ _ hA hB
  exact nuclearNorm_crossCovarianceMatrix_sq_le_of_isAbsolutelyPPT hm hn hρ hA hB

public theorem wernerStateLowerBoundaryIsAbsolutelyPPT :
    Claim.wernerStateLowerBoundaryIsAbsolutelyPPT := by
  intro _ hn
  exact wernerState_lowerBoundary_isAbsolutelyPPT hn

public theorem wernerStateLowerBoundarySatisfiesCovarianceMatrixCriterion.{u, v} :
    Claim.wernerStateLowerBoundarySatisfiesCovarianceMatrixCriterion.{u, v} := by
  intro _ _ _ _ _ _ _ hn _ _ hA hB
  exact wernerState_lowerBoundary_satisfies_covarianceMatrixCriterion hn hA hB

end TruthMines.Results.AbsolutePPTSeparability
