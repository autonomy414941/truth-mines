module

public import TruthMines.Analysis.PlanarQuasiconvexQuartics.Statement
import TruthMines.Analysis.PlanarQuasiconvexQuartics.Proof.Anisotropic
import TruthMines.Analysis.PlanarQuasiconvexQuartics.Proof.Symmetric

set_option autoImplicit false

/-!
# Theorems on Planar Quasiconvex Quartics and Symmetric Strain Energies
-/

namespace TruthMines.Analysis.PlanarQuasiconvexQuartics

public theorem rankOneConvex_anisoDM_iff :
    Claim.rankOneConvex_anisoDM_iff :=
  rankOneConvex_anisoDM_iff_proof

public theorem quasiconvex_anisoDM_iff :
    Claim.quasiconvex_anisoDM_iff :=
  quasiconvex_anisoDM_iff_proof

public theorem quasiconvex_anisoDM_iff_rankOneConvex :
    Claim.quasiconvex_anisoDM_iff_rankOneConvex :=
  quasiconvex_anisoDM_iff_rankOneConvex_proof

public theorem quasiconvex_not_polyconvex_at_sharp_boundary :
    Claim.quasiconvex_not_polyconvex_at_sharp_boundary :=
  quasiconvex_not_polyconvex_at_sharp_boundary_proof

public theorem not_in_biGL2_isotropic_plus_polyconvex_cone :
    Claim.not_in_biGL2_isotropic_plus_polyconvex_cone :=
  not_in_biGL2_isotropic_plus_polyconvex_cone_claim_proof

public theorem symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant :
    Claim.symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant :=
  symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant_proof

public theorem symmetricRankOneConvex_symStrainQuartic_iff :
    Claim.symmetricRankOneConvex_symStrainQuartic_iff :=
  symmetricRankOneConvex_symStrainQuartic_iff_proof

public theorem symmetricQuasiconvex_symStrainQuartic_iff :
    Claim.symmetricQuasiconvex_symStrainQuartic_iff :=
  symmetricQuasiconvex_symStrainQuartic_iff_proof

public theorem symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff :
    Claim.symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff :=
  symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff_proof

end TruthMines.Analysis.PlanarQuasiconvexQuartics
