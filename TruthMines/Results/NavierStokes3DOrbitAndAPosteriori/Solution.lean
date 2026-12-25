module

public import TruthMines.Results.NavierStokes3DOrbitAndAPosteriori.Statement
import TruthMines.Results.NavierStokes3DOrbitAndAPosteriori.OctahedralFourierLatticeAndSphericalConjecture
import TruthMines.Results.NavierStokes3DOrbitAndAPosteriori.FacePatchShellBarrierAndSymmetricStretching
import TruthMines.Results.NavierStokes3DOrbitAndAPosteriori.CriticalSpaceAPosterioriAndGlobalRestart

/-!
# Solution: 3D Navier–Stokes Octahedral Orbit Stretching and A Posteriori Grönwall Criteria
-/

set_option autoImplicit false

namespace TruthMines.Results.NavierStokes3DOrbitAndAPosteriori

public theorem kiriukhinSphericalIncidenceAndFacePatchResolution :
    Claim.kiriukhinSphericalIncidenceAndFacePatchResolution :=
  ⟨card_orbitSet_cubicLattice,
   fun _ hN => kiriukhin_conjecture_13_5_settled hN,
   ⟨diagonalOrbitTriadSum_sphericalLattice_radius_two,
    fun _ hN => kiriukhin_conjecture_diagonal_interpretation_settled hN⟩,
   not_exists_linear_patchShellRadii_bound⟩

public theorem deterministicOrbitStretchingAndOnsagerThreshold :
    Claim.deterministicOrbitStretchingAndOnsagerThreshold :=
  ⟨fun _ hD _ _ hs hM _ hdiv hsob =>
     uniform_sobolev_ge_one_orbitStretching_bounds hD hs hM hdiv hsob,
   kiriukhin_remark_5_9_unit_enstrophy_worst_case_settled,
   fun _ hN _ _ hs0 hs1 hM =>
     onsager_one_third_orbit_subcriticality_dichotomy hN hs0 hs1 hM⟩

public theorem sharpenedBGTConditionComparison : Claim.sharpenedBGTConditionComparison :=
  fun _ _ _ _ _ hT' hB₁ hB₂ hA hM => bgt_condition42_strict_subsumption hT' hB₁ hB₂ hA hM

public theorem sharpened_bgt_two_factor_criterion : Claim.sharpened_bgt_two_factor_criterion :=
  fun hT' hA hB₁ hB₂ hg₁ hg₂ hα hg₁_nn hg₂_nn hα_nn hprefix hcond =>
    sharpened_bgt_two_factor_criterion_aux hT' hA hB₁ hB₂ hg₁ hg₂ hα hg₁_nn hg₂_nn hα_nn hprefix hcond

end TruthMines.Results.NavierStokes3DOrbitAndAPosteriori
