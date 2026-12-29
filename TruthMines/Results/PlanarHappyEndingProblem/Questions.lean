module

public import TruthMines.Results.PlanarHappyEndingProblem.Statement

/-!
# Open Frontier Questions for the Planar Happy Ending Problem (`ES(n)`)

All seventeen settled explicit and general upper-bound claims live in `Statement.lean` and
`Solution.lean`.
-/

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

/-! ## Open frontier questions -/

/-- **Planar Happy Ending Heptagon Conjecture (`ES(7) = 33`)**:
every general-position set of `33` points in `ℝ²` contains `7` points in convex position. -/
def PlanarHappyEndingHeptagonConjecture : Prop :=
  ErdosSzekeresForcing 7 33

/-- **Full Erdős–Szekeres Convex Polygon Conjecture (`ES(k) = 2^(k - 2) + 1`)**:
for every `k ≥ 3`, every general-position set of `2^(k - 2) + 1` points in `ℝ²` contains
`k` points in convex position. -/
def ErdosSzekeresConvexPolygonConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ErdosSzekeresForcing k (2 ^ (k - 2) + 1)

end TruthMines.Results.PlanarHappyEndingProblem
