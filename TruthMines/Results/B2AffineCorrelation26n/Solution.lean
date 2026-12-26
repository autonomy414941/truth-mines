module

public import TruthMines.Results.B2AffineCorrelation26n.Statement
import TruthMines.Results.B2AffineCorrelation26n.PureAffineSplitting

/-!
# Proof Entrypoint for `TruthMines.Results.B2AffineCorrelation26n`

Exports tactic-free witnesses for both theorems declared in `Statement.lean`:
- `b2_pureAffine_subspace_partition_26n : Claim.b2_pureAffine_subspace_partition_26n`
- `b2_affineExtractor_correlation_bound_26n : Claim.b2_affineExtractor_correlation_bound_26n`
-/

@[expose] public section

namespace TruthMines.Results.B2AffineCorrelation26n

theorem b2_pureAffine_subspace_partition_26n :
    Claim.b2_pureAffine_subspace_partition_26n :=
  b2_pureAffine_subspace_partition_26n_holds

theorem b2_affineExtractor_correlation_bound_26n :
    Claim.b2_affineExtractor_correlation_bound_26n :=
  b2_affineExtractor_correlation_bound_26n_holds

end TruthMines.Results.B2AffineCorrelation26n
