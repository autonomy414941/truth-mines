module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Statements for the Order of 4-Chromatic Graphs of Large Odd Girth

States `Claim.order_gt` and `Claim.order_bound` improving the leading constant in the
quadratic order lower bound for 4-chromatic graphs of odd girth at least `2k + 1`.
-/

@[expose] public section

open SimpleGraph

namespace TruthMines.Results.OddGirthOrder

/-- If all odd cycles have length at least `2k + 1` and the graph is not `3`-colorable,
its order is strictly greater than `1005100 * ⌊(k - 1) / 1000⌋²`. -/
def Claim.order_gt.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ},
    100001 ≤ k →
    (∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 2 * k + 1 ≤ p.length) →
    ¬ G.Colorable 3 →
    1005100 * ((k - 1) / 1000) ^ 2 < Fintype.card V

/-- A fixed improvement over a leading coefficient of one in the quadratic order bound for
`4`-chromatic graphs of odd girth at least `2k + 1`. -/
def Claim.order_bound.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ},
    21000000 ≤ k →
    (∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 2 * k + 1 ≤ p.length) →
    4 ≤ G.chromaticNumber →
    201 * k ^ 2 ≤ 200 * Fintype.card V

end TruthMines.Results.OddGirthOrder
