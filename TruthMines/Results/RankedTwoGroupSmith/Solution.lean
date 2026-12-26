module

public import TruthMines.Results.RankedTwoGroupSmith.Statement
import TruthMines.Results.RankedTwoGroupSmith.Cayley

namespace TruthMines.Results.RankedTwoGroupSmith

public theorem ranked_cayley_laplacian : Claim.ranked_cayley_laplacian := by
  intro g n w a e h
  rw [matrixCokernelCard_eq_kernelCard,cayley_kernelCard_eq_ringLaplacian]
  rw [← kernelCard_ringEquiv (AddMonoidAlgebra.mapDomainRingEquiv (Coeff n) e.toAddEquiv),
    ringLaplacian_transport]
  simpa using aggregate_kernel_profile g n 0 (w ∘ e.symm) a h

end TruthMines.Results.RankedTwoGroupSmith
