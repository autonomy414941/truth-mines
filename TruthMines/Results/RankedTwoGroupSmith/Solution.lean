module

public import TruthMines.Results.RankedTwoGroupSmith.Statement
import TruthMines.Results.RankedTwoGroupSmith.Cayley
import TruthMines.Results.RankedTwoGroupSmith.Discrepancy

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical

public theorem ranked_elementary_divisors : Claim.ranked_elementary_divisors := by
  intro g m r t n e v a C hs ha he hC
  rw [cokernelCard_eq_kernelCard]
  simpa [Group, Module.finrank_fintype_fun_eq_card] using
    ranked_kernel_profile n e v a C hs ha he hC

public theorem ranked_cayley_laplacian : Claim.ranked_cayley_laplacian :=
  cayley_laplacian_profile

public theorem ranked_character_discrepancy : Claim.ranked_character_discrepancy :=
  character_discrepancy_profile

end TruthMines.Results.RankedTwoGroupSmith
