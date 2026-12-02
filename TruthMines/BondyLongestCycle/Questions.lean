import TruthMines.Frontier
import TruthMines.BondyLongestCycle.Main

/-!
# Named Questions and Frontier for Bondy's 1980 Longest-Cycle Conjecture

This module registers our self-contained Lean 4 formalizations of the minimum-degree version of
Bondy's 1980 longest-cycle theorem at `k = 4` for all finite graph orders `n` (in both Ma–Ning–Zhao's
local `4`-triple-system form and the global `4`-connected form, proving Menger's theorem, Fan's
average-degree path theorem, Ma–Ning–Zhao Theorems 4.1 and 6.1, and the local circumference bound
from scratch without appealing to external circumference theorems), together with open local
follow-up questions for `k = 5` and the Ore-type degree-sum formulation.

## Settled
* `LocalBondyLongestCycleFour` (**proved**): proved unconditionally for every finite simple graph
  and every `4`-triple system `(G, cyc, comp)` with `Fintype.card V + 12 ≤ 5 * degBound` by
  `localBondyLongestCycleFour_proved`.
* `GlobalBondyLongestCycleFour` (**proved**): proved unconditionally for every `4`-connected finite
  simple graph `G` with `Fintype.card V + 12 ≤ 5 * G.minDegree` and every longest cycle `cyc` by
  `globalBondyLongestCycleFour_proved`.

## Open
* `LocalBondyLongestCycleFiveAllOrders`: Ma–Ning–Zhao's local `5`-triple-system version of Bondy's
  conjecture across all finite graph orders (for `n ≥ 155`, `n + 20 ≤ 6 * degBound` already forces
  `degBound ≥ 30`, where Ma–Ning–Zhao's local Jung proof applies, leaving `n ≤ 154` in the local
  triple-system setting; note that Mazur has a public ProofAtlas Lean formalization of the global
  minimum-degree statement for all `k ≥ 1`).
* `BondyOreTypeLongestCycleFour`: Bondy's original 1980 Ore-type degree-sum conjecture at `k = 4`
  (`σ_5(G) ≥ n + 12` on every independent set of `5` vertices) for all finite graph orders `n`.
-/

set_option autoImplicit false

namespace TruthMines.BondyLongestCycle

open SimpleGraph Finset

/-- **Local Bondy's 1980 Longest-Cycle Conjecture for `k = 4` (all `n`)**:
for every finite simple graph `G` on `V`, every `4`-triple system `(G, cyc, comp)`, and every
`degBound : ℕ` with `∀ v ∈ comp, degBound ≤ G.degree v` and `Fintype.card V + 12 ≤ 5 * degBound`,
every simple path in `comp` has at most `3` vertices (`maxPathVertices G comp ≤ 3`). -/
@[open_question, search_keys "Bondy" "longest cycle" "triple system" "Ma" "Ning" "Zhao" "2606.03696" "Fan" "Jung"]
def LocalBondyLongestCycleFour : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cyc : List V) (comp : Finset V) (degBound : ℕ),
    IsTripleSystem G cyc comp 4 →
    (∀ v ∈ comp, degBound ≤ G.degree v) →
    Fintype.card V + 12 ≤ 5 * degBound →
    maxPathVertices G comp ≤ 3

/-- Unconditional formal proof of `LocalBondyLongestCycleFour`. -/
theorem localBondyLongestCycleFour_proved : LocalBondyLongestCycleFour := by
  intro _ _ _ _ _ _ _ _ hSys hDeg hOrder
  exact local_bondy_longest_cycle_four hSys hDeg hOrder

/-- **Global Bondy's 1980 Longest-Cycle Conjecture for `k = 4` (all `n`)**:
for every `4`-connected finite simple graph `G` on `V` with `Fintype.card V + 12 ≤ 5 * G.minDegree`
and every longest cycle `cyc` of `G`, every simple path in `G - V(cyc)` has at most `3` vertices. -/
@[open_question, search_keys "Bondy" "longest cycle" "4-connected" "Ma" "Ning" "Zhao" "2606.03696" "Fan" "Jung"]
def GlobalBondyLongestCycleFour : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cyc : List V),
    IsVertexConnected G 4 →
    Fintype.card V + 12 ≤ 5 * G.minDegree →
    IsLongestCycle G cyc →
    ∀ path : List V, PathInSubgraph G (Finset.univ \ cyc.toFinset) path → path.length ≤ 3

/-- Unconditional formal proof of `GlobalBondyLongestCycleFour`. -/
theorem globalBondyLongestCycleFour_proved : GlobalBondyLongestCycleFour := by
  intro _ _ _ _ _ _ hConn hOrder hLong
  exact global_bondy_longest_cycle_four_minDegree hConn hOrder hLong

/-- **Open question (local `k = 5`, all `n`)**:
for every `5`-triple system `(G, cyc, comp)` with `∀ v ∈ comp, degBound ≤ G.degree v` and
`Fintype.card V + 20 ≤ 6 * degBound`, does `maxPathVertices G comp ≤ 4` hold for all finite
orders (including the remaining local range `n ≤ 154`, since `n ≥ 155` already forces
`degBound ≥ 30`)? -/
@[open_question, search_keys "Bondy" "longest cycle" "5-connected" "triple system" "Nagayama" "Ma" "Ning" "Zhao" "2606.03696"]
def LocalBondyLongestCycleFiveAllOrders : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cyc : List V) (comp : Finset V) (degBound : ℕ),
    IsTripleSystem G cyc comp 5 →
    (∀ v ∈ comp, degBound ≤ G.degree v) →
    Fintype.card V + 20 ≤ 6 * degBound →
    maxPathVertices G comp ≤ 4

/-- **Open question (Bondy's original 1980 Ore-type degree-sum conjecture at `k = 4`)**:
for every `4`-connected finite simple graph `G` on `V` such that every independent set `indep` of
`5` vertices has degree sum `∑ v ∈ indep, G.degree v ≥ Fintype.card V + 12`, and every longest
cycle `cyc` of `G`, does every simple path in `G - V(cyc)` have at most `3` vertices? -/
@[open_question, search_keys "Bondy" "longest cycle" "Ore-type" "degree sum" "4-connected" "independent set"]
def BondyOreTypeLongestCycleFour : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cyc : List V),
    IsVertexConnected G 4 →
    (∀ indep : Finset V, indep.card = 5 →
      (∀ u ∈ indep, ∀ v ∈ indep, ¬ G.Adj u v) →
      Fintype.card V + 12 ≤ ∑ v ∈ indep, G.degree v) →
    IsLongestCycle G cyc →
    ∀ path : List V, PathInSubgraph G (Finset.univ \ cyc.toFinset) path → path.length ≤ 3

end TruthMines.BondyLongestCycle
