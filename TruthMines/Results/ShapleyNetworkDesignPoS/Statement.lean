module

public import TruthMines.Core.GameTheory.ShapleyNetworkDesign

/-!
# Statements for Improved Lower Bounds on the Price of Stability of Undirected Shapley Network Design Games

Declares the two headline lower-bound claims on `priceOfStability` for finite simple undirected
Shapley network design games with distinct player terminals and strictly positive edge costs.
-/

@[expose] public section

namespace TruthMines.Results.ShapleyNetworkDesignPoS

open TruthMines.Core.GameTheory

/-- There exists a finite simple undirected Shapley network design game with distinct player
terminals, strictly positive edge costs, and positive optimal social cost satisfying
`7 / 3 < priceOfStability`. -/
def Claim.exists_shapleyNetworkGame_pos_gt_seven_thirds : Prop :=
  ∃ (V Player : Type) (_ : Fintype V) (_ : DecidableEq V)
    (_ : Fintype Player) (_ : DecidableEq Player)
    (G : ShapleyNetworkGame V Player),
    (∀ i : Player, G.src i ≠ G.dst i) ∧
    (∀ e ∈ G.graph.edgeSet, 0 < G.cost e) ∧
    0 < G.optSocialCost ∧
    (7 : ℝ) / 3 < G.priceOfStability

/-- For every `δ > 0`, there exists a finite simple undirected Shapley network design game with
distinct player terminals, strictly positive edge costs, and positive optimal social cost
satisfying `39745444 / 17025863 - δ ≤ priceOfStability`. -/
def Claim.exists_shapleyNetworkGame_pos_ge_sub : Prop :=
  ∀ {δ : ℝ}, 0 < δ →
    ∃ (V Player : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype Player) (_ : DecidableEq Player)
      (G : ShapleyNetworkGame V Player),
      (∀ i : Player, G.src i ≠ G.dst i) ∧
      (∀ e ∈ G.graph.edgeSet, 0 < G.cost e) ∧
      0 < G.optSocialCost ∧
      (39745444 : ℝ) / 17025863 - δ ≤ G.priceOfStability

end TruthMines.Results.ShapleyNetworkDesignPoS
