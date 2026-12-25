module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statement: Kalai's face bound for twisted graph prisms

States `Claim.kalai_fractionalStable` and `Claim.kalai_hansen_bipartite`:
Kalai's `3^d` lower bound on nonempty exposed faces holds for the twisted prism
over the fractional stable-set polytope of every finite simple graph, and hence
for the Hansen polytope of every finite bipartite graph.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

universe u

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

/-- Kalai's conjectured minimum for the twisted prism over the fractional
stable-set polytope of an arbitrary finite simple graph. -/
def Claim.kalai_fractionalStable : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    3 ^ (Fintype.card V + 1) ≤ (faces (twistedPrism (fractionalStable G))).ncard

/-- For bipartite graphs this gives the face bound for the Hansen polytope. -/
def Claim.kalai_hansen_bipartite : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    G.IsBipartite → 3 ^ (Fintype.card V + 1) ≤ (faces (hansen G)).ncard

end TruthMines.Results.KalaiGraphPrisms
