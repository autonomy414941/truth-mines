module

public import TruthMines.Results.MaynardEnlargedCeiling.Statement
import TruthMines.Results.MaynardEnlargedCeiling.PairBound

/-!
# Solutions for the 50-Site Threshold for the Enlarged Maynard Simplex
-/

set_option autoImplicit false

namespace TruthMines.Results.MaynardEnlargedCeiling

public theorem enlargedMaynardConstant_le_of_pairCertificate :
    Claim.enlargedMaynardConstant_le_of_pairCertificate :=
  fun {_} hm {_} he he' cert => enlargedMaynardConstant_le_of_pairCertificate_proof hm he he' cert

end TruthMines.Results.MaynardEnlargedCeiling
