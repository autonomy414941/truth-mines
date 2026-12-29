module

public import TruthMines.Results.PPWEigenvalueSumConjecture.Statement
import TruthMines.Results.PPWEigenvalueSumConjecture.Main

/-!
# Proofs for the Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture
-/

set_option autoImplicit false

namespace TruthMines.Results.PPWEigenvalueSumConjecture

public theorem planar_ppw_eigenvalue_sum_conjecture :
    Claim.planar_ppw_eigenvalue_sum_conjecture :=
  fun hCert {_} S => TruthMines.PPWEigenvalueSumConjecture.planar_ppw_eigenvalue_sum_conjecture hCert S

public theorem planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate :
    Claim.planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate :=
  fun hCert {_} S hAB => TruthMines.PPWEigenvalueSumConjecture.planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate hCert S hAB

end TruthMines.Results.PPWEigenvalueSumConjecture
