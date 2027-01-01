module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TruthMines.Core.Combinatorics.WellCoveredGraphs

/-!
# Statements for Well-Covered Cartesian Squares

Defines `IsCluster` and declares the seven classification claims for well-covered Cartesian
squares `G □ G` and their distance powers, settling Question 1.2 of Ma, Vu, and Zhang
(`arXiv:2611.03956`).
-/

@[expose] public section

open TruthMines.Core.Combinatorics.WellCoveredGraphs

namespace TruthMines.Results.WellCoveredCartesianSquares

/-- Adjacency is transitive on distinct vertices: every connected component is complete. -/
def IsCluster {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z

/-- Theorem 1, "only if" direction: if `G □ G` is well-covered, adjacency in `G` is transitive
on distinct vertices. -/
def Claim.isCluster_of_isWellCovered_square.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), IsWellCovered (G □ G) → IsCluster G

/-- Theorem 1, "if" direction: if every component of `G` is complete, `G □ G` is well-covered. -/
def Claim.isWellCovered_square_of_isCluster.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, IsCluster G → IsWellCovered (G □ G)

/-- Theorem 1 (cluster form): `G □ G` is well-covered iff `IsCluster G`. -/
def Claim.isWellCovered_square_iff_isCluster.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), IsWellCovered (G □ G) ↔ IsCluster G

/-- Theorem 1 (reachability form): `G □ G` is well-covered iff any two distinct vertices joined
by a walk are adjacent. -/
def Claim.isWellCovered_square_iff.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    IsWellCovered (G □ G) ↔ ∀ x y, G.Reachable x y → x ≠ y → G.Adj x y

/-- Corollary 2: for connected `G`, `G □ G` is well-covered iff `G = ⊤`. -/
def Claim.isWellCovered_square_iff_eq_top.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
    G.Connected → (IsWellCovered (G □ G) ↔ G = ⊤)

/-- Question 1.2 of Ma, Vu, and Zhang: if `G` is connected and every power of `G □ G` is
well-covered, then `G = ⊤`. -/
def Claim.eq_top_of_hasWellCoveredPowers_square.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
    G.Connected → HasWellCoveredPowers (G □ G) → G = ⊤

/-- Corollary 3: for connected `G`, `G □ G` has well-covered powers iff `G = ⊤`. -/
def Claim.hasWellCoveredPowers_square_iff_eq_top.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
    G.Connected → (HasWellCoveredPowers (G □ G) ↔ G = ⊤)

end TruthMines.Results.WellCoveredCartesianSquares
