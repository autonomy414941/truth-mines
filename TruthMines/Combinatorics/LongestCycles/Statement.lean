module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card

/-!
# Definitions and Claims for Voss's 1991 Conjecture on Longest Cycles and `D_ℓ`-Cycles

This module defines vertex `k`-connectivity, cycle lengths, circumference, vertices outside a
walk, and Veldman's `D_ℓ`-cycles for finite simple graphs, matching the exact conventions of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph` (`IsKConnected`, `cycleLengths`,
`circumference`) and `FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles` (`offWalk`),
as well as Section 7.2 of Ma–Ning–Zhao (`arXiv:2606.03696v1`, indexed by OpenAlex as
*International Mathematics Research Notices* 2026(21), `rnag249`,
`doi:10.1093/imrn/rnag249`; only `arXiv:2606.03696v1` was read directly here), citing
H.-J. Voss, *Cycles and Bridges in Graphs*, Kluwer Academic Publishers / VEB Deutscher Verlag
der Wissenschaften, 1991, p. 151.

In Section 7.2 of `arXiv:2606.03696v1`, Ma–Ning–Zhao report that the conjecture was proved for
`2 ≤ k ≤ 4` (citing Voss 1991, p. 151) and prove a refutation for all `k ≥ 6` via
`K_{2k} ∨ (K_{1, 2k} ∪ 2k K₃)`, without mentioning `k = 5`. Note that their Introduction states
Jung's conjecture in terms of path order (`G - V(C)` contains a path on at least `k - 1` vertices)
and reports it verified for `k ≤ 6`; the star-based counterexamples in `Counterexample.lean`
specifically refute the component-order (`D_{k-1}`-cycle) wording stated in Section 7.2 of
`arXiv:2606.03696v1`.
-/

@[expose] public section

namespace TruthMines.Combinatorics.LongestCycles

open SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and stays connected after removing any
set of fewer than `k` vertices. Matches `SimpleGraph.IsKConnected` in `FormalConjectures`. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- The set of lengths of cycles in `G`. Matches `SimpleGraph.cycleLengths` in
`FormalConjectures`. -/
def cycleLengths {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {m | ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- The circumference of a finite simple graph: the length of a longest cycle (or `0` if `G` is
acyclic). Matches `SimpleGraph.circumference` in `FormalConjectures`. -/
noncomputable def circumference {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup (cycleLengths G)

/-- The set of vertices not visited by a walk `w`. Matches `offWalk` in
`FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles`. -/
def offWalk {V : Type*} {a b : V} {G : SimpleGraph V} (w : G.Walk a b) : Set V :=
  {v | v ∉ w.support}

/-- A cycle `C` in `G` is a `D_ℓ`-cycle (Veldman 1983; Voss 1991, p. 151, as stated in
Ma–Ning–Zhao `arXiv:2606.03696v1`, Section 7.2) if every connected component of `G - V(C)` has
fewer than `ℓ` vertices. -/
def IsDlCycle {V : Type*} [Fintype V] {G : SimpleGraph V} {a : V}
    (C : G.Walk a a) (ℓ : ℕ) : Prop :=
  ∀ c : (G.induce (offWalk C)).ConnectedComponent, c.supp.ncard < ℓ

/-- **Voss's 1991 Conjecture for connectivity `k`** (Voss 1991, p. 151, as stated in Ma–Ning–Zhao
`arXiv:2606.03696v1`, Section 7.2): If `G` is a `k`-connected finite simple graph with
`δ(G) ≥ r ≥ 2k`, then every longest cycle `C` of `G` is either a `D_{k-1}`-cycle (every component
of `G - V(C)` has order `< k - 1`) or has length at least `k(r - k + 2)`. -/
def VossConjecture (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 2 * k ≤ r → IsKConnected G k → r ≤ G.minDegree →
    ∀ (u : V) (C : G.Walk u u), C.IsCycle → C.length = circumference G →
      IsDlCycle C (k - 1) ∨ k * (r - k + 2) ≤ C.length

/-! ## Settled questions -/

/-- **Voss's 1991 Conjecture at `k = 5`** (`VossConjecture 5`): If `G` is a `5`-connected finite
simple graph with `δ(G) ≥ r ≥ 10`, then every longest cycle `C` of `G` is either a `D₄`-cycle
(every component of `G - V(C)` has order `< 4`) or has length at least `5(r - 3)`. -/
def VossConjectureAtFive : Prop :=
  VossConjecture 5

/-- **Refutation of Voss's 1991 Conjecture for All `k ≥ 5`**: `VossConjecture k` is false for
every integer `k ≥ 5`. (See `voss_conjecture_counterexample_all_ge_five` in `Counterexample.lean`
for the stronger parametric statement covering all `r ≥ max (2 * k) 12`, arbitrary `D_ℓ`
thresholds `ℓ : ℕ`, and every cycle of `vossGraph (r - 1) (max 2 ℓ)`.) -/
def VossConjectureFailsForAllKGeFive : Prop :=
  ∀ k : ℕ, 5 ≤ k → ¬ VossConjecture k

/-! ## Claims -/

/-- Refutation of `VossConjectureAtFive` (`¬ VossConjecture 5`). -/
def Claim.vossConjectureAtFive_disproved : Prop :=
  ¬ VossConjectureAtFive

/-- Uniform refutation of `VossConjecture k` for every `k ≥ 5`. -/
def Claim.vossConjectureFailsForAllKGeFive : Prop :=
  VossConjectureFailsForAllKGeFive

end TruthMines.Combinatorics.LongestCycles
