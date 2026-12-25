module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs

/-!
# Statements for Minimally Unit-Tough Graphs (Universal Slope Bound & Regular-Graph Dichotomy)

Defines `compCount`, `IsUnitTough`, `IsMinimallyUnitTough`, and `boundaryCard`, together with the
universal sub-`1/3` minimum-degree upper bound `100 * G.minDegree < 33 * |V| + 600` (strictly
improving Katona–Soltész–Varga's `n / 3 + 1` for `n > 1500`) and the regular-graph exclusions and
dichotomy (settling Kriesell's conjecture for regular graphs of degree at most four).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.KriesellMinimallyTough

open SimpleGraph

/-- Number of connected components of `G` after deleting the vertex finset `cut`. -/
noncomputable def compCount {V : Type*} (G : SimpleGraph V) (cut : Finset V) : ℕ :=
  Nat.card (G.induce {v : V | v ∉ cut}).ConnectedComponent

/-- A finite simple graph is unit-tough if every vertex cut leaving at least two components has
cardinality at least the resulting number of components. -/
def IsUnitTough {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ cut : Finset V, 2 ≤ compCount G cut → compCount G cut ≤ cut.card

/-- A finite simple graph is minimally unit-tough if it is unit-tough and deleting any edge
destroys unit-toughness. -/
def IsMinimallyUnitTough {V : Type*} (G : SimpleGraph V) : Prop :=
  IsUnitTough G ∧ ∀ e ∈ G.edgeSet, ¬ IsUnitTough (G.deleteEdges {e})

/-- Number of edges of `G` with exactly one end in `X`, counted as ordered pairs `(x, y)` with
`x ∈ X`, `y ∉ X` and `x` adjacent to `y`. -/
def boundaryCard {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : ℕ :=
  (G.interedges X Xᶜ).card

/-- **Universal Sub-One-Over-Three Minimum-Degree Bound for Minimally Unit-Tough Graphs:**
Every minimally unit-tough finite simple graph on a nonempty vertex set satisfies
`100 * G.minDegree < 33 * Fintype.card V + 600`. -/
def Claim.kriesellUniversalSlopeBound_proved : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMinimallyUnitTough G → 100 * G.minDegree < 33 * Fintype.card V + 600

/-- **Universal Minimum-Degree Upper Bound (`minDegree` rational form).** -/
def Claim.minimally_unit_tough_minDegree_lt_rat.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    IsMinimallyUnitTough G → (G.minDegree : ℚ) < (33 / 100 : ℚ) * (Fintype.card V : ℚ) + 6

/-- **Strict Asymptotic Improvement over Katona–Soltész–Varga (`n / 3 + 1`).** -/
def Claim.minimally_unit_tough_strictly_improves_ksv : Prop :=
  ∀ n : ℕ, 1500 < n → (33 / 100 : ℚ) * (n : ℚ) + 6 < (n : ℚ) / 3 + 1

/-- **No cubic graph is minimally unit-tough.** -/
def Claim.not_isMinimallyUnitTough_of_isRegularOfDegree_three.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ¬ IsMinimallyUnitTough G

/-- **No 4-regular graph is minimally unit-tough.** -/
def Claim.not_isMinimallyUnitTough_of_isRegularOfDegree_four.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 4 → ¬ IsMinimallyUnitTough G

/-- **Kriesell's conjecture for regular graphs of degree at most four.** -/
def Claim.minDegree_eq_two_of_regular_of_isMinimallyUnitTough.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ),
    G.IsRegularOfDegree r → r ≤ 4 → 3 ≤ Fintype.card V → IsMinimallyUnitTough G → G.minDegree = 2

/-- **Regular minimally unit-tough dichotomy:** degree two, or degree `r ≥ 5` with a vertex cut
having strictly between `2` and `r` boundary edges. -/
def Claim.regular_isMinimallyUnitTough_dichotomy.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ),
    G.IsRegularOfDegree r → 3 ≤ Fintype.card V → IsMinimallyUnitTough G →
    r = 2 ∨ (5 ≤ r ∧ ∃ X : Finset V, 2 < boundaryCard G X ∧ boundaryCard G X < r)

end TruthMines.Results.KriesellMinimallyTough
