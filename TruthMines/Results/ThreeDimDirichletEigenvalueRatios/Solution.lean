module

public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.Statement
import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.MainBounds3D

/-!
# Proofs for Three-Dimensional Dirichlet Laplacian Eigenvalue Ratios
-/

set_option autoImplicit false

namespace TruthMines.Results.ThreeDimDirichletEigenvalueRatios

public theorem third_to_first_eigenvalue_ratio_lt_3d :
    Claim.third_to_first_eigenvalue_ratio_lt_3d :=
  fun S => TruthMines.ThreeDimDirichletEigenvalueRatios.third_to_first_eigenvalue_ratio_lt_3d S

public theorem fourth_to_first_eigenvalue_ratio_lt_3d :
    Claim.fourth_to_first_eigenvalue_ratio_lt_3d :=
  fun S => TruthMines.ThreeDimDirichletEigenvalueRatios.fourth_to_first_eigenvalue_ratio_lt_3d S

public theorem ppw_three_term_sum_lt_3d :
    Claim.ppw_three_term_sum_lt_3d :=
  fun S hx_hi => TruthMines.ThreeDimDirichletEigenvalueRatios.ppw_three_term_sum_lt_3d S hx_hi

public theorem ppw_three_term_sum_lt_of_ashbaugh_benguria_3d :
    Claim.ppw_three_term_sum_lt_of_ashbaugh_benguria_3d :=
  fun S hAB => TruthMines.ThreeDimDirichletEigenvalueRatios.ppw_three_term_sum_lt_of_ashbaugh_benguria_3d S hAB

end TruthMines.Results.ThreeDimDirichletEigenvalueRatios
