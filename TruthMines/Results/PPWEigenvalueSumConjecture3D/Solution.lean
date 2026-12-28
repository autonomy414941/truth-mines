module

public import TruthMines.Results.PPWEigenvalueSumConjecture3D.Statement
import TruthMines.Results.PPWEigenvalueSumConjecture3D.Main

/-!
# Proofs for the Three-Dimensional Payne–Pólya–Weinberger Eigenvalue Sum Conjecture
-/

set_option autoImplicit false

namespace TruthMines.Results.PPWEigenvalueSumConjecture3D

public theorem three_dim_ppw_eigenvalue_sum_conjecture :
    Claim.three_dim_ppw_eigenvalue_sum_conjecture :=
  fun hCert {_} S => TruthMines.PPWEigenvalueSumConjecture3D.three_dim_ppw_eigenvalue_sum_conjecture hCert S

end TruthMines.Results.PPWEigenvalueSumConjecture3D
