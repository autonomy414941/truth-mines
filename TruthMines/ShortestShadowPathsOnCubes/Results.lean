import TruthMines.Questions
import TruthMines.ShortestShadowPathsOnCubes.RealizedFaces
import TruthMines.ShortestShadowPathsOnCubes.GraphDistance
import TruthMines.ShortestShadowPathsOnCubes.EndpointCatalog

namespace TruthMines

theorem shortestCubeShadow : ShortestCubeShadow :=
  ShortestShadowPathsOnCubes.shortestShadowPaths

theorem cubeShadowCatalogs : CubeShadowCatalogs :=
  ShortestShadowPathsOnCubes.endpointCatalog

end TruthMines
