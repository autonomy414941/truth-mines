import TruthMines.Frontier
import TruthMines.ShortestShadowPathsOnCubes.Questions

/-! Statements for shortest cube shadows. Import this file to use the challenges
without importing their solutions. -/

namespace TruthMines

/-- Theorem 1. A prescribed objective admits an auxiliary objective realizing the
distance from any starting vertex to its maximizing face. -/
@[open_question, search_keys "simplex method" "shortest shadow paths on cubes" "Black Open Problem 3.5"]
def ShortestCubeShadow : Prop := ShortestShadowPathsOnCubes.ShortestPathStatement

/-- Theorem 2. Two catalogs of objectives realize every ordered pair of vertices,
with the differing coordinates traversed in a single prescribed order. -/
@[open_question, search_keys "simultaneous endpoint catalogs" "shadow vertex" "combinatorial cube"]
def CubeShadowCatalogs : Prop := ShortestShadowPathsOnCubes.EndpointCatalogStatement

end TruthMines
