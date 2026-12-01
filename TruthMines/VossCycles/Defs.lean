import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card

/-!
# Definitions for Voss's 1991 Conjecture on Longest Cycles and `D_ℓ`-Cycles

This module defines vertex `k`-connectivity, cycle lengths, circumference, vertices outside a
walk, and Veldman's `D_ℓ`-cycles for finite simple graphs, matching the exact conventions of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph` (`IsKConnected`, `cycleLengths`,
`circumference`) and `FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles` (`offWalk`),
as well as Section 7.2 of Ma–Ning–Zhao (`arXiv:2606.03696v1`).
-/

set_option autoImplicit false

namespace TruthMines.VossCycles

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

/-- In a finite graph, `c.supp.ncard` coincides with `Fintype.card c.supp`. -/
lemma connectedComponent_supp_ncard_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c.supp] :
    c.supp.ncard = Fintype.card c.supp := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Every cycle in a finite graph has length at most `Fintype.card V`. -/
lemma cycle_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {a : V}
    (C : G.Walk a a) (hC : C.IsCycle) : C.length ≤ Fintype.card V := by
  have hnodup : C.support.tail.Nodup := hC.support_nodup
  have hlen : C.support.tail.length = C.length := by
    rw [List.length_tail, C.length_support]; omega
  rw [← hlen]
  exact hnodup.length_le_card

/-- If `m` is an upper bound on all cycle lengths in `G` and is attained by some cycle, then
`circumference G = m`. -/
lemma circumference_eq_of_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (h_att : ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ C.length = m)
    (h_ub : ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length ≤ m) :
    circumference G = m := by
  unfold circumference
  have hmem : m ∈ cycleLengths G := h_att
  have hbdd : BddAbove (cycleLengths G) := ⟨m, fun _ ⟨_, _, hC, hlen⟩ => hlen ▸ h_ub _ _ hC⟩
  exact le_antisymm (csSup_le ⟨m, hmem⟩ fun _ ⟨_, _, hC, hlen⟩ => hlen ▸ h_ub _ _ hC)
    (le_csSup hbdd hmem)

end TruthMines.VossCycles
