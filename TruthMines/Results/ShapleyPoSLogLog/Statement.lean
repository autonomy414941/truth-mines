module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.GameTheory.ShapleyNetworkDesign

/-!
# Statements for the `O(log log n)` Price of Stability for General Undirected Shapley Network Design Games

Defines the logarithmic scales `logScale`, `logLogScale`, and the explicit constant `shapleyPoSConst`,
together with the four universe-polymorphic headline claims:

* `Claim.rosenthalMinimizerSocialCostLeLogLog`
* `Claim.bestNashSocialCostLeLogLog`
* `Claim.priceOfStabilityLeLogLog`
* `Claim.existsConstPriceOfStabilityLeLogLog`
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyPoSLogLog

open TruthMines.Core.GameTheory

/-- Scale `L(n) = log (n + 3)`. -/
noncomputable def logScale (n : ℕ) : ℝ := Real.log ((n : ℝ) + 3)

/-- Doubly-logarithmic scale `ℓ(n) = log (log (n + 3) + 2)`. -/
noncomputable def logLogScale (n : ℕ) : ℝ := Real.log (logScale n + 2)

/-- The explicit universal constant `C` in the `O(log log n)` price-of-stability upper bound. -/
noncomputable def shapleyPoSConst : ℝ :=
  let C : ℝ := (2 : ℝ) ^ 38 + 200
  20 * C * C + 8 * C * (5 : ℝ) + 24 * C

/-- **Main social-cost bound for global potential minimizers**:
For every undirected Shapley network design game `G` with `n` players, every global minimizer `σ`
of Rosenthal's potential satisfies
`socialCost σ ≤ shapleyPoSConst * logLogScale n * socialCost τ`
for every feasible profile `τ`. -/
def Claim.rosenthalMinimizerSocialCostLeLogLog.{u, v} : Prop :=
  ∀ {V : Type u} {Player : Type v} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player) (σ τ : G.Profile),
    (∀ ρ : G.Profile, G.rosenthalPotential σ ≤ G.rosenthalPotential ρ) →
    G.socialCost σ ≤ shapleyPoSConst * logLogScale (Fintype.card Player) * G.socialCost τ

/-- **Best pure Nash social cost bound**:
For every undirected Shapley network design game `G` with `n` players,
`bestNashSocialCost G ≤ shapleyPoSConst * logLogScale n * optSocialCost G`. -/
def Claim.bestNashSocialCostLeLogLog.{u, v} : Prop :=
  ∀ {V : Type u} {Player : Type v} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player),
    G.bestNashSocialCost ≤
      shapleyPoSConst * logLogScale (Fintype.card Player) * G.optSocialCost

/-- **O(log log n) Price of Stability upper bound** for general undirected Shapley network design
games with arbitrary terminal pairs. -/
def Claim.priceOfStabilityLeLogLog.{u, v} : Prop :=
  ∀ {V : Type u} {Player : Type v} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player),
    G.priceOfStability ≤ shapleyPoSConst * logLogScale (Fintype.card Player)

/-- **Unfolded existential form of the O(log log n) Price of Stability upper bound**:
There exists a universal constant `C > 0` such that every general undirected Shapley network
design game `G` with `n` players satisfies
`priceOfStability G ≤ C * log (log (n + 3) + 2)`. -/
def Claim.existsConstPriceOfStabilityLeLogLog.{u, v} : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} {Player : Type v} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
      (G : ShapleyNetworkGame V Player),
      G.priceOfStability ≤ C * Real.log (Real.log ((Fintype.card Player : ℝ) + 3) + 2)

end TruthMines.Results.ShapleyPoSLogLog
