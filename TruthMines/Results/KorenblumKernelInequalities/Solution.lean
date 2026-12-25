module

public import TruthMines.Results.KorenblumKernelInequalities.Statement
import TruthMines.Results.KorenblumKernelInequalities.MomentCriterion

/-!
# Proofs for Korenblum Kernel Inequalities
-/

namespace TruthMines.Results.KorenblumKernelInequalities

public theorem sampled_variation : Claim.sampled_variation :=
  fun hc hc1 ht ht1 hs h => sampled_variation_proof hc hc1 ht ht1 hs h

public theorem kernel_iff_kernel_and_circle : Claim.kernel_iff_kernel_and_circle :=
  fun hc hc1 hs => kernel_iff_kernel_and_circle_proof hc hc1 hs

public theorem kernel_implies_three_circle : Claim.kernel_implies_three_circle :=
  fun hc hc1 ht ht1 hsum hd hs hl hsl =>
    kernel_implies_three_circle_proof hc hc1 ht ht1 hsum hd hs hl hsl

public theorem kernel_iff_all_tests : Claim.kernel_iff_all_tests :=
  fun hc hc1 hsum => kernel_iff_all_tests_proof hc hc1 hsum

public theorem kernel_mono : Claim.kernel_mono :=
  fun hc hcb hb hsum hd => kernel_mono_proof hc hcb hb hsum hd

public theorem cutoff_bounds : Claim.cutoff_bounds :=
  cutoff_bounds_proof

public theorem coefficient_obstruction : Claim.coefficient_obstruction :=
  coefficient_obstruction_proof

public theorem no_moment_criterion : Claim.no_moment_criterion :=
  fun hc hc1 μ ν _ _ hμ =>
    no_moment_criterion_proof hc hc1 μ ν hμ

end TruthMines.Results.KorenblumKernelInequalities
