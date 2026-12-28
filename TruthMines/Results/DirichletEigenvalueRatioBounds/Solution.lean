module

public import TruthMines.Results.DirichletEigenvalueRatioBounds.Statement
import TruthMines.Results.DirichletEigenvalueRatioBounds.MainBounds

/-!
# Proofs for Planar Dirichlet Laplacian Eigenvalue Ratio Bounds
-/

set_option autoImplicit false

namespace TruthMines.Results.DirichletEigenvalueRatioBounds

public theorem planar_dirichlet_eigenvalue_ratio_bounds :
    Claim.planar_dirichlet_eigenvalue_ratio_bounds :=
  fun S hAB => TruthMines.DirichletEigenvalueRatioBounds.planar_dirichlet_eigenvalue_ratio_bounds S hAB

public theorem planar_dirichlet_third_eigenvalue_ratio_lt :
    Claim.planar_dirichlet_third_eigenvalue_ratio_lt :=
  fun S hAB => TruthMines.DirichletEigenvalueRatioBounds.planar_dirichlet_third_eigenvalue_ratio_lt S hAB

public theorem planar_dirichlet_sum_eigenvalue_ratio_lt :
    Claim.planar_dirichlet_sum_eigenvalue_ratio_lt :=
  fun S hAB => TruthMines.DirichletEigenvalueRatioBounds.planar_dirichlet_sum_eigenvalue_ratio_lt S hAB

public theorem planar_dirichlet_reciprocal_gap_sum_ratio_lt :
    Claim.planar_dirichlet_reciprocal_gap_sum_ratio_lt :=
  fun S hAB hRG => TruthMines.DirichletEigenvalueRatioBounds.planar_dirichlet_reciprocal_gap_sum_ratio_lt S hAB hRG

public theorem planar_dirichlet_reciprocal_gap_sum_ratio_le :
    Claim.planar_dirichlet_reciprocal_gap_sum_ratio_le :=
  fun S hAB hRG => TruthMines.DirichletEigenvalueRatioBounds.planar_dirichlet_reciprocal_gap_sum_ratio_le S hAB hRG

end TruthMines.Results.DirichletEigenvalueRatioBounds
