module

public import TruthMines.Results.ApproxUnionClosed.Statement
import TruthMines.Results.ApproxUnionClosed.BlockConstructions

set_option autoImplicit false

namespace TruthMines.Results.ApproxUnionClosed

public theorem approxKUnionClosedAllRegimesPositiveFrequency :
    Claim.approxKUnionClosedAllRegimesPositiveFrequency :=
  fun _ hk _ hc0 hc1 =>
    let hspec := approxKUnionClosedConst_spec hk hc0 hc1
    ⟨hspec.1, hspec.2.2.2.2,
     fun _ hε => exists_card_threshold_approxKUnionClosed hk hc0 hc1 hε⟩

public theorem approxUnionClosedHalfSandwichAndBenchmarks :
    Claim.approxUnionClosedHalfSandwichAndBenchmarks :=
  ⟨approxUnionClosedConst_one,
   fun _ _ _ hcard huc => exists_freq_ge_of_unionClosed hcard huc,
   approxUnionClosedConst_9_div_10_gt,
   approxUnionClosedConst_4_div_5_gt,
   approxUnionClosedConst_1_div_2_sandwich,
   approxUnionClosedConst_1_div_4_gt,
   fun _ hm => approxUnionClosedConst_inv_nat_le hm⟩

public theorem meanConstrainedMultivariateEntropySharpInequality :
    Claim.meanConstrainedMultivariateEntropySharpInequality :=
  fun _ _ _ hk _ hx₀0 hx₀1 hge s w val hwnn hws hvm hm =>
    mean_constrained_multivariate_entropy_bound hk hx₀0 hx₀1 hge s w val hwnn hws hvm hm

end TruthMines.Results.ApproxUnionClosed
