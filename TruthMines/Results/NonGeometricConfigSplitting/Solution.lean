module

public import TruthMines.Results.NonGeometricConfigSplitting.Statement
import TruthMines.Results.NonGeometricConfigSplitting.BilinearThreeByFourWitness

/-!
# Solutions for Multicolor Capped-Averaging and Directed-Overlap Splitting
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NonGeometricConfigSplitting

public theorem coherentConfig_directed_overlap_splitting.{u, v} :
    Claim.coherentConfig_directed_overlap_splitting.{u, v} :=
  @coherentConfig_directed_overlap_splitting_proof.{u, v}

public theorem coherentConfig_multicolor_averaging_splitting.{u, v} :
    Claim.coherentConfig_multicolor_averaging_splitting.{u, v} :=
  @coherentConfig_multicolor_averaging_splitting_proof.{u, v}

public theorem bilinear3x4Rank4PCC_fusion_not_srg :
    Claim.bilinear3x4Rank4PCC_fusion_not_srg :=
  @bilinear3x4Rank4PCC_fusion_not_srg_proof

public theorem bilinear3x4Rank4PCC_satisfies_averaging_hypotheses :
    Claim.bilinear3x4Rank4PCC_satisfies_averaging_hypotheses :=
  @bilinear3x4Rank4PCC_satisfies_averaging_hypotheses_proof

public theorem bilinear3x4Rank4PCC_logarithmic_splitting :
    Claim.bilinear3x4Rank4PCC_logarithmic_splitting :=
  @bilinear3x4Rank4PCC_logarithmic_splitting_proof

public theorem bilinear3x4Rank4PCC_enters_averaging_regime :
    Claim.bilinear3x4Rank4PCC_enters_averaging_regime :=
  @bilinear3x4Rank4PCC_enters_averaging_regime_proof

end TruthMines.Results.NonGeometricConfigSplitting
