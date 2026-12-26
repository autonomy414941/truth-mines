module

public import TruthMines.Results.ShortestShadowPathsOnCubes.Statement
import TruthMines.Results.ShortestShadowPathsOnCubes.GraphDistance
import TruthMines.Results.ShortestShadowPathsOnCubes.EndpointCatalog
import TruthMines.Results.ShortestShadowPathsOnCubes.RealizedFaces

namespace TruthMines.Results.ShortestShadowPathsOnCubes

public theorem shortestCubeShadow : Claim.shortestCubeShadow :=
  shortestShadowPaths_aux

public theorem cubeShadowCatalogs : Claim.cubeShadowCatalogs :=
  endpointCatalog_aux

public theorem exposed_iff_box_hull : Claim.exposed_iff_box_hull :=
  fun P _ hF => exposed_iff_box_hull_aux P hF

public theorem extremePoints_body : Claim.extremePoints_body :=
  fun P => extremePoints_body_aux P

public theorem exposed_edge_segment : Claim.exposed_edge_segment :=
  fun P _ _ h => exposed_edge_segment_aux P h

end TruthMines.Results.ShortestShadowPathsOnCubes
