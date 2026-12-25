module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.Real.Sqrt

/-!
# Statements for Coloring Products of Tournaments

Declares tournaments, the undirected categorical product of two tournaments, and the
asymptotic coloring upper bound `(2 - √2 + ε) n` (`Claim.tournament_bound`).
-/

@[expose] public noncomputable section

open scoped Classical

namespace TruthMines.Results.TournamentProduct

structure Tournament (V : Type) where
  Arc : V → V → Prop
  loopless : ∀ v, ¬ Arc v v
  direction : ∀ u v, u ≠ v → (Arc u v ↔ ¬ Arc v u)

/-- The undirected graph underlying the directed categorical product. -/
def product {V W : Type} (S : Tournament V) (T : Tournament W) : SimpleGraph (V × W) where
  Adj u v := (S.Arc u.1 v.1 ∧ T.Arc u.2 v.2) ∨ (S.Arc v.1 u.1 ∧ T.Arc v.2 u.2)
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := S.loopless u.1 (h.elim And.left And.left)

/-- For every positive error and every sufficiently large n there are two n-vertex
tournaments whose product can be colored with at most `(2 - √2 + ε) n` colors. -/
def Claim.tournament_bound : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (S T : Tournament (Fin n)) (k : ℕ),
      (product S T).Colorable k ∧ (k : ℝ) ≤ (2 - Real.sqrt 2 + ε) * n

end TruthMines.Results.TournamentProduct
