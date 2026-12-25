module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log

/-!
# Statements for the Logarithmic Transition from Three Colors to Four

Declares the local edge-deletion budget predicate (`DeletionBound`) and the three main
claims (`Claim.colorable_three`, `Claim.eventually_colorable_three`,
`Claim.logarithmic_threshold`).
-/

@[expose] public noncomputable section

open SimpleGraph

namespace TruthMines.Results.LogBipartisation

/-- On each finite vertex set, delete at most the prescribed number of
edges to get a bipartite graph. Edges here are unordered pairs. -/
def DeletionBound {V : Type*} (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ X : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f X.card ∧
    ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).Colorable 2

/-- A logarithmic local edge deletion bound forces three-colorability. -/
def Claim.colorable_three.{u} : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V},
    DeletionBound G (fun n => Nat.log 2 n / 16384) → G.Colorable 3

/-- If the logarithmic bound holds from some order on, finitely many
edge deletions make the graph three-colorable. -/
def Claim.eventually_colorable_three.{u} : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} (N : ℕ),
    (∀ X : Finset V, N ≤ X.card → ∃ E : Finset (Sym2 V),
      E.card ≤ Nat.log 2 X.card / 16384 ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).Colorable 2) →
    ∃ F : Finset (Sym2 V), (G.deleteEdges (F : Set (Sym2 V))).Colorable 3

/-- An eventual budget of ⌊log₂ n⌋ / 16384 forces three colors after
finite edge deletion. With budget 20 ⌊log₂ n⌋ there is a countable
four-colorable graph requiring four colors after any finite edge deletion. -/
def Claim.logarithmic_threshold.{u} : Prop :=
  ∀ (V : Type u),
    (∀ (G : SimpleGraph V) (N : ℕ),
      (∀ X : Finset V, N ≤ X.card → ∃ E : Finset (Sym2 V),
        E.card ≤ Nat.log 2 X.card / 16384 ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).Colorable 2) →
      ∃ F : Finset (Sym2 V), (G.deleteEdges (F : Set (Sym2 V))).Colorable 3) ∧
    (∃ G : SimpleGraph (ℕ × ℕ × ℕ), G.Colorable 4 ∧
      DeletionBound G (fun n => 20 * Nat.log 2 n) ∧
      ∀ F : Finset (Sym2 (ℕ × ℕ × ℕ)),
        ¬ (G.deleteEdges (F : Set (Sym2 (ℕ × ℕ × ℕ)))).Colorable 3)

end TruthMines.Results.LogBipartisation
