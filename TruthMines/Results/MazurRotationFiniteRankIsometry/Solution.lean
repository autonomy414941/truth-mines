module

public import TruthMines.Results.MazurRotationFiniteRankIsometry.Statement
import TruthMines.Results.MazurRotationFiniteRankIsometry.Main

/-!
# Solution for Convex-Transitive and Maximal Norms with a Finite-Rank Isometry
-/

namespace TruthMines.Results.MazurRotationFiniteRankIsometry

public theorem innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry.{u_1, u_2} :
    Claim.innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry.{u_1, u_2} :=
  fun 𝕜 _ _ _ _ _ _ hct T hT hfin =>
    innerProductSpaceable_of_convexTransitive_of_finiteRank_isometry_proof 𝕜 hct T hT hfin

public theorem innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry.{u_1, u_2} :
    Claim.innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry.{u_1, u_2} :=
  fun 𝕜 _ _ _ _ htrans T hT hfin =>
    innerProductSpaceable_of_almostTransitive_of_finiteRank_isometry_proof 𝕜 htrans T hT hfin

public theorem innerProductSpaceable_of_maximalNorm_of_finiteRank_isometry.{u_1} :
    Claim.innerProductSpaceable_of_maximalNorm_of_finiteRank_isometry.{u_1} :=
  @innerProductSpaceable_of_maximalNorm_of_finiteRank_isometry_proof.{u_1}

public theorem innerProductSpaceable_iff_convexTransitive_and_finiteRank_isometry.{u_1} :
    Claim.innerProductSpaceable_iff_convexTransitive_and_finiteRank_isometry.{u_1} :=
  fun X _ _ _ =>
    innerProductSpaceable_iff_convexTransitive_and_finiteRank_isometry_proof X

end TruthMines.Results.MazurRotationFiniteRankIsometry
