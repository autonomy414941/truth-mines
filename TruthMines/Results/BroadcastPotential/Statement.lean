module

public import TruthMines.Core.GameTheory.ShapleyNetworkDesign
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Option

/-!
# Statements for Broadcast Potential Lower Bound

Declares the asymptotic lower bound `Claim.potentialOptimal_lower` for the
potential-optimal price of stability in undirected broadcast games.
-/

@[expose] public section

namespace TruthMines.Results.BroadcastPotential

open TruthMines.Core.GameTheory Real

/-- An asymptotic lower bound with all game and minimization quantifiers
explicit. The player set is `I`, the root is `none`, and player `i` starts at
`some i`. All logarithms are natural. -/
def Claim.potentialOptimal_lower : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (G : ShapleyNetworkGame (Option I) I),
    Fintype.card I = n ∧ G.src = some ∧ (∀ i, G.dst i = none) ∧
    (∀ e ∈ G.graph.edgeSet, 0 < G.cost e) ∧ 0 < G.optSocialCost ∧
    0 < log (log (log n)) ∧
    (∃ σ : G.Profile, ∀ τ, G.rosenthalPotential σ ≤ G.rosenthalPotential τ) ∧
    ∀ σ : G.Profile, (∀ τ, G.rosenthalPotential σ ≤ G.rosenthalPotential τ) →
      G.IsPureNash σ ∧
      log (log n) / (768 * log (log (log n))) ≤ G.socialCost σ / G.optSocialCost

end TruthMines.Results.BroadcastPotential
