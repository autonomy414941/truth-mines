module

public import TruthMines.Results.QueensCompletionThreshold.Statement
import TruthMines.Results.QueensCompletionThreshold.LowMomentCompletion
import TruthMines.Results.QueensCompletionThreshold.MomentDual

/-!
# Proofs for the `n`-Queens Completion Threshold `qc(n)`
-/

set_option autoImplicit false

namespace TruthMines.Results.QueensCompletionThreshold

public theorem queensCompletionThreshold_affine : Claim.queensCompletionThreshold_affine :=
  queensCompletionThreshold_affine_proof

public theorem queensCompletionThreshold_lt_of_lowMomentTemplate :
    Claim.queensCompletionThreshold_lt_of_lowMomentTemplate :=
  queensCompletionThreshold_lt_of_lowMomentTemplate_proof

public theorem eventually_queensCompletionThreshold_lt_of_lowMomentTemplate :
    Claim.eventually_queensCompletionThreshold_lt_of_lowMomentTemplate :=
  eventually_queensCompletionThreshold_lt_of_lowMomentTemplate_proof

public theorem queensCompletionThreshold_lt_53_div_250_of_ge :
    Claim.queensCompletionThreshold_lt_53_div_250_of_ge :=
  queensCompletionThreshold_lt_53_div_250_of_ge_proof

public theorem eventually_queensCompletionThreshold_lt_53_div_250 :
    Claim.eventually_queensCompletionThreshold_lt_53_div_250 :=
  eventually_queensCompletionThreshold_lt_53_div_250_proof

public theorem queensLinfMoment_dual_lower_bound : Claim.queensLinfMoment_dual_lower_bound :=
  fun hQ => queensLinfMoment_dual_lower_bound_proof hQ

public theorem central_moment_test_barrier : Claim.central_moment_test_barrier :=
  fun hQ hm hn hfit α hgap => central_moment_test_barrier_proof hQ hm hn hfit α hgap

public theorem linf_moment_lower_bound_5_div_8 : Claim.linf_moment_lower_bound_5_div_8 :=
  fun hQ => linf_moment_lower_bound_5_div_8_proof hQ

public theorem isFullQueensConfig_polyaProduct : Claim.isFullQueensConfig_polyaProduct :=
  fun hT q => isFullQueensConfig_polyaProduct_proof hT q

public theorem queensLinfMoment_polyaProduct_le : Claim.queensLinfMoment_polyaProduct_le :=
  fun hT q => queensLinfMoment_polyaProduct_le_proof hT q

public theorem queensCompletionThreshold_lt_of_central_moment :
    Claim.queensCompletionThreshold_lt_of_central_moment :=
  fun hT hm hfit hlinear hgap =>
    queensCompletionThreshold_lt_of_central_moment_proof hT hm hfit hlinear hgap

end TruthMines.Results.QueensCompletionThreshold
