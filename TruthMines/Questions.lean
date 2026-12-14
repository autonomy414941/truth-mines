import TruthMines.ShortestShadowPathsOnCubes.Questions

/-! Statements for shortest cube shadows. Import this file to use the challenges
without importing their solutions. -/

namespace TruthMines

/-- Theorem 1. A prescribed objective admits an auxiliary objective realizing the
distance from any starting vertex to its maximizing face. -/
def ShortestCubeShadow : Prop := ShortestShadowPathsOnCubes.ShortestPathStatement

/-- Theorem 2. Two catalogs of objectives realize every ordered pair of vertices,
with the differing coordinates traversed in a single prescribed order. -/
def CubeShadowCatalogs : Prop := ShortestShadowPathsOnCubes.EndpointCatalogStatement

end TruthMines
