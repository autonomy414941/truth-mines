module

public import TruthMines.Results.RankedReconstruction.Statement
import TruthMines.Results.RankedReconstruction.Main

/-!
# Proofs for one-subdivision marked reconstruction
-/

namespace TruthMines.Results.RankedReconstruction

public theorem barycentric_reconstruction : Claim.barycentric_reconstruction :=
  fun _ _ _ F G hn hF hR hStar hG g => barycentric_marked_reconstruction F G hn hF hR hStar hG g

end TruthMines.Results.RankedReconstruction
