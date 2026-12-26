module

public import TruthMines.Results.SharpSlice.Statement
import TruthMines.Results.SharpSlice.Sharp

/-!
# Solutions for the Sharp Slice-Rank Loss under Scalar Extension
-/

namespace TruthMines.Results.SharpSlice

public theorem examples : Claim.examples :=
  fun F _ _ {_ _ _} _ hp hd hn => examples_proof F hp hd hn

public theorem sharp : Claim.sharp :=
  fun F _ _ E _ _ _ {_} _ hd {_} hc h => sharp_proof F E hd hc h

end TruthMines.Results.SharpSlice
