module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Twisted prisms of graph polytopes

The two height layers have opposite signs in every coordinate, as in Freij, Henze,
Schmitt and Ziegler, *Face numbers of centrally symmetric polytopes produced from
split graphs*, Definitions 2.1–2.3 (https://arxiv.org/abs/1201.5790).
-/

@[expose] public section

namespace TruthMines.KalaiGraphPrisms

variable {V : Type*}

/-- The edge relaxation, including the upper bounds at isolated vertices. -/
def fractionalStable (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ ⦃i j⦄, G.Adj i j → x i + x j ≤ 1}

/-- The convex hull of incidence vectors of stable sets. -/
def stableSetPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ {x | (∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ ⦃i j⦄, G.Adj i j → x i = 0 ∨ x j = 0}

/-- The upper copy of a base and the negative of that copy. -/
def layers (A : Set (V → ℝ)) : Set (ℝ × (V → ℝ)) :=
  {p | (p.1 = 1 ∧ p.2 ∈ A) ∨ (p.1 = -1 ∧ -p.2 ∈ A)}

/-- The twisted prism over a base in the coordinate space on the vertices. -/
def twistedPrism (A : Set (V → ℝ)) : Set (ℝ × (V → ℝ)) :=
  convexHull ℝ (layers A)

/-- The Hansen polytope of a graph. -/
def hansen (G : SimpleGraph V) : Set (ℝ × (V → ℝ)) :=
  twistedPrism (stableSetPolytope G)

/-- All nonempty exposed faces. The zero functional includes the whole polytope. -/
def faces (P : Set (ℝ × (V → ℝ))) : Set (Set (ℝ × (V → ℝ))) :=
  {F | F.Nonempty ∧ IsExposed ℝ P F}

end TruthMines.KalaiGraphPrisms
