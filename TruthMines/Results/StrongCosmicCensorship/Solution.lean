module

public import TruthMines.Results.StrongCosmicCensorship.Statement
import TruthMines.Results.StrongCosmicCensorship.Main

/-!
# Proofs for Strong Cosmic Censorship and Cauchy-Horizon Inextendibility
-/

set_option autoImplicit false

namespace TruthMines.Results.StrongCosmicCensorship

public theorem nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico :
    Claim.nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico :=
  @TruthMines.StrongCosmicCensorship.nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico

public theorem nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc :
    Claim.nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc :=
  @TruthMines.StrongCosmicCensorship.nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc

public theorem polarized_double_null_curvature_obstruction_W1p :
    Claim.polarized_double_null_curvature_obstruction_W1p :=
  @TruthMines.StrongCosmicCensorship.polarized_double_null_curvature_obstruction_W1p

public theorem one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp.{u_1, u_2} :
    Claim.one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp.{u_1, u_2} :=
  @TruthMines.StrongCosmicCensorship.one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp.{u_1, u_2}

public theorem one_sided_cauchy_horizon_curvature_inextendibility_W1s.{u_1} :
    Claim.one_sided_cauchy_horizon_curvature_inextendibility_W1s.{u_1} :=
  @TruthMines.StrongCosmicCensorship.one_sided_cauchy_horizon_curvature_inextendibility_W1s.{u_1}

end TruthMines.Results.StrongCosmicCensorship
