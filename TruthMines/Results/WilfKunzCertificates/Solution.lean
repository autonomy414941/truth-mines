module

public import TruthMines.Results.WilfKunzCertificates.Statement
import TruthMines.Results.WilfKunzCertificates.Main

/-!
# Proofs for Strict Asymptotic Wilf Density Gap and Zhai's Limiting Density
-/

namespace TruthMines.Results.WilfKunzCertificates

public theorem strict_wilf_density_gap : Claim.strict_wilf_density_gap :=
  fun S hS he hm_gt hc_gt => strict_wilf_density_gap_aux S hS he hm_gt hc_gt

public theorem strict_wilf_density_gap_real : Claim.strict_wilf_density_gap_real :=
  fun S hS he hm_gt hc_gt => strict_wilf_density_gap_real_aux S hS he hm_gt hc_gt

public theorem finiteWilfCounterexamplesAtFixedEmbeddingDim_proved :
    Claim.finiteWilfCounterexamplesAtFixedEmbeddingDim_proved :=
  finite_wilf_counterexamples_fixed_embedding_dim

public theorem zhaiLimitingDensityEqualsInverseEmbeddingDim_refuted :
    Claim.zhaiLimitingDensityEqualsInverseEmbeddingDim_refuted :=
  zhaiLimitingDensityEqualsInverseEmbeddingDim_refuted_aux

public theorem zhai_limit_exists_and_ge : Claim.zhai_limit_exists_and_ge :=
  fun he => zhai_limit_exists_and_ge_aux he

public theorem zhai_limit_ne_inv : Claim.zhai_limit_ne_inv :=
  fun he _ hL => zhai_limit_ne_inv_aux he hL

end TruthMines.Results.WilfKunzCertificates
