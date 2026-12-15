import TruthMines.BermondThomassenDisjointCycles.UniversalLinearBound

/-!
# Named Questions and Frontier for the Bermond–Thomassen Conjecture

Registers the settled universal and small-`k` out-degree threshold theorems proved in
`TruthMines.BermondThomassenDisjointCycles`, alongside the remaining open Bermond–Thomassen
conjecture (`f(k) = 2k - 1` for all `k ≥ 1`, and its smallest open case `f(4) = 7`), for
`#frontier` and `#frontier_json`.
-/

namespace TruthMines.BermondThomassenDisjointCycles

/-- **Universal Linear Bound `f(k) ≤ 13k` for the Bermond–Thomassen Conjecture**:
for every integer `k ≥ 1`, every finite nonempty simple loopless digraph with minimum out-degree
at least `13 * k` contains `k` pairwise vertex-disjoint directed cycles (improving Bucić's
`18 * k` all-`k` bound and crossing below the `16 * k` uniform-splitting barrier). -/
def BermondThomassenUniversalThirteenLinearBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ValidOutDegreeThreshold k (13 * k)

theorem bermondThomassenUniversalThirteenLinearBound_proved :
    BermondThomassenUniversalThirteenLinearBound :=
  validOutDegreeThreshold_thirteen_mul

/-- **Four Vertex-Disjoint Directed Cycles at Minimum Out-Degree `16` (`f(4) ≤ 16`)**:
every finite nonempty simple loopless digraph with minimum out-degree at least `16` contains
`4` pairwise vertex-disjoint directed cycles. -/
def BermondThomassenFourLeSixteen : Prop :=
  ValidOutDegreeThreshold 4 16

theorem bermondThomassenFourLeSixteen_proved :
    BermondThomassenFourLeSixteen :=
  validOutDegreeThreshold_four_sixteen

/-- **Five Vertex-Disjoint Directed Cycles at Minimum Out-Degree `22` (`f(5) ≤ 22`)**:
every finite nonempty simple loopless digraph with minimum out-degree at least `22` contains
`5` pairwise vertex-disjoint directed cycles. -/
def BermondThomassenFiveLeTwentytwo : Prop :=
  ValidOutDegreeThreshold 5 22

theorem bermondThomassenFiveLeTwentytwo_proved :
    BermondThomassenFiveLeTwentytwo :=
  validOutDegreeThreshold_five_twentytwo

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

end TruthMines.BermondThomassenDisjointCycles
