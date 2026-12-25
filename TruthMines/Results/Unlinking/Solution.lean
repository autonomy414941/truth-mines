module

public import TruthMines.Results.Unlinking.Statement
import TruthMines.Results.Unlinking.Main

namespace TruthMines.Results.Unlinking

public theorem unlink_nonconstant : Claim.unlink_nonconstant :=
  fun hp hq hd he hp' hq' hi => unlink_nonconstant_proof hp hq hd he hp' hq' hi

public theorem homogeneous_unlinking : Claim.homogeneous_unlinking :=
  fun p q hp hq hi => homogeneous_unlinking_proof p q hp hq hi

end TruthMines.Results.Unlinking
