module

public import TruthMines.Results.AffineInvariance.Statement
import TruthMines.Results.AffineInvariance.Main

/-!
# Proofs for Sharp Order of Almost Affine Invariance
-/

namespace TruthMines.Results.AffineInvariance

public theorem sharp_affine_invariance : Claim.sharp_affine_invariance :=
  sharp_affine_invariance_proof

end TruthMines.Results.AffineInvariance
