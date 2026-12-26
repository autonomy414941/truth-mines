module

public import TruthMines.Results.TorusShaping.Statement
import TruthMines.Results.TorusShaping.Main

/-!
# Solutions for Unrestricted Torus Approximation of Hamming Weight Profiles
-/

namespace TruthMines.Results.TorusShaping

public theorem cubeRoot_profiles : Claim.cubeRoot_profiles :=
  cubeRoot_profiles_proof

public theorem not_bhlrConjecture5 : Claim.not_bhlrConjecture5 :=
  not_bhlrConjecture5_proof

end TruthMines.Results.TorusShaping
