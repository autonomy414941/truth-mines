module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TruthMines.Core.Combinatorics.WellCoveredGraphs

/-!
# Statements for Well-Covered Prisms of Triangle-Free Graphs

Declares the five classification claims for well-covered prisms `G □ K₂` of finite
triangle-free graphs, proving Hartnell–Rall–Wash Conjecture 4.1 without the `C₄` hypothesis.
-/

@[expose] public section

open TruthMines.Core.Combinatorics.WellCoveredGraphs

namespace TruthMines.Results.WellCoveredPrisms

/-- Theorem A: if the prism of a triangle-free graph `G` is well-covered, then every isolatable
vertex of `G` has no neighbour. -/
def Claim.not_adj_of_isIsolatable_of_isWellCovered_prism.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
    G.CliqueFree 3 → IsWellCovered (G □ (⊤ : SimpleGraph Bool)) →
    ∀ {x : V}, IsIsolatable G x → ∀ y : V, ¬G.Adj x y

/-- Corollary B (Hartnell–Rall–Wash Conjecture 4.1 without `C₄`): a connected triangle-free
graph with at least two vertices whose prism is well-covered has no isolatable vertex. -/
def Claim.not_isIsolatable_of_isWellCovered_prism.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [Nontrivial V] {G : SimpleGraph V},
    G.Connected → G.CliqueFree 3 → IsWellCovered (G □ (⊤ : SimpleGraph Bool)) →
    ∀ x : V, ¬IsIsolatable G x

/-- Proposition 12: if every isolatable vertex of a triangle-free graph `G` has no neighbour,
then the prism of `G` is well-covered. -/
def Claim.isWellCovered_prism_of_isolatable_imp_isolated.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
    G.CliqueFree 3 → (∀ x, IsIsolatable G x → ∀ y, ¬G.Adj x y) →
    IsWellCovered (G □ (⊤ : SimpleGraph Bool))

/-- Theorem C: the prism of a triangle-free graph `G` is well-covered iff every isolatable
vertex of `G` has no neighbour. -/
def Claim.isWellCovered_prism_iff.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
    G.CliqueFree 3 →
    (IsWellCovered (G □ (⊤ : SimpleGraph Bool)) ↔ ∀ x, IsIsolatable G x → ∀ y, ¬G.Adj x y)

/-- Theorem C, second part: the prism of a connected triangle-free graph `G` with at least two
vertices is well-covered iff `G` has no isolatable vertex. -/
def Claim.isWellCovered_prism_iff_of_connected.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [Nontrivial V] {G : SimpleGraph V},
    G.Connected → G.CliqueFree 3 →
    (IsWellCovered (G □ (⊤ : SimpleGraph Bool)) ↔ ∀ x, ¬IsIsolatable G x)

end TruthMines.Results.WellCoveredPrisms
