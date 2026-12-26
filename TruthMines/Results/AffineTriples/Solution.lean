module

public import TruthMines.Results.AffineTriples.Statement
import TruthMines.Results.AffineTriples.Main

namespace TruthMines.Results.AffineTriples

public theorem bounded_remainder : Claim.bounded_remainder :=
  fun n => bounded_remainder_aux n

public theorem eventual_exact : Claim.eventual_exact :=
  fun n hn => eventual_exact_aux n hn

end TruthMines.Results.AffineTriples
