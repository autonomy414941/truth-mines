module

public import TruthMines.Results.BermondThomassenDisjointCycles.Statement

/-!
# Open Cases of the Bermond–Thomassen Conjecture

The settled universal and small-`k` out-degree threshold bounds live in `Statement.lean` and
`Solution.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BermondThomassenDisjointCycles

/-- **The Bermond–Thomassen Conjecture (1981)**:
for every integer `k ≥ 1`, every finite nonempty simple loopless digraph with minimum out-degree
at least `2 * k - 1` contains `k` pairwise vertex-disjoint directed cycles. -/
def BermondThomassenConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ValidOutDegreeThreshold k (2 * k - 1)

/-- **Smallest Open Case of the Bermond–Thomassen Conjecture (`k = 4`, `f(4) = 7`)**:
every finite nonempty simple loopless digraph with minimum out-degree at least `7` contains
`4` pairwise vertex-disjoint directed cycles. -/
def BermondThomassenFourConjecture : Prop :=
  ValidOutDegreeThreshold 4 7

end TruthMines.Results.BermondThomassenDisjointCycles
