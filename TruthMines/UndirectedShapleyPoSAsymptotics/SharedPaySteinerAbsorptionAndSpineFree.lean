/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.SteinerBranchAbsorptionAndCoalescing

/-!
# Shared-Pay Internal Steiner-Branch Absorption, Intermediate `IsEoptLocalMin` Super-Edge Arborescences, and Coalesced-Spine Disjointness

Closes the active-tree closeness vs. internal-Steiner reversal gap and extracts canonical degree-`2`
super-edge arborescences and coalesced-spine visitor disjointness for general undirected multicast
Shapley network design games:

1. **Universal Discrete-Concavity Harmonic Inequality (`harmonicSum_concavity_ineq`) & Shared-Pay
   Internal Steiner-Branch Absorption (`rosenthalPotential_steinerBranchSharedPayAbsorb_sub_le`,
   `scheduled_steinerBranch_sharedPay_abandon_or_absorb`,
   `sharedPay_le_of_walkEdgeCost_and_boundedLoad`)**:
   Proves `H(b + s) - H(L) ≤ (s - r) / L` for all `b + r ≤ L`, `0 < L`, `s : ℕ`. Because every edge
   `e ∈ (P_br_pre t).edges.toFinset ⊆ pathEdgeFinset (σ_fr (q t))` already carries positive load
   `1 ≤ edgeLoad σ_fr e`, both the uncollected prefix share of `q t` and the reversed traversal of
   `D t` along `(P_br_pre t).reverse` charge against the **Shapley shared payment**
   `∑ e ∈ (P_br_pre t).edges.toFinset, cost e / edgeLoad σ_fr e` rather than the raw walk cost
   `walkEdgeCost (P_br_pre t)`. Consequently, standard factor-`2` active-tree closeness
   (`walkEdgeCost (P_br_pre t) ≤ 2 · C`) combined with bounded low-load (`≤ 128`) prefix cost
   (`≤ (1 / 64) · C`) automatically yields shared payment `< (1 / 32) · C` and strict potential drop
   `Φ(τ_abs) - Φ(σ_act) < -(3 / 8) · M · walkEdgeCost W_mid` for all `M ≥ K ≥ 25`.

2. **Intermediate `IsEoptLocalMin` Enriched Super-Edge Arborescence Extraction
   (`exists_isEoptLocalMin_posCost_enriched_superEdge_forest`)**:
   Lifts `exists_multicast_posCost_enriched_superEdge_forest` via
   `isPureNash_restrictProfile_eoptActiveSubgraph` from final pure Nash equilibria to **every**
   intermediate `IsEoptLocalMin E_opt σ` state of a strictly positive-cost multicast game, proving
   that every intermediate `IsEoptLocalMin` state automatically decomposes into an edge-disjoint
   simple-path uniform-load degree-`2` super-edge arborescence `(d_tree, B, parent, W)` without
   `MakeTree` cycle-breaking.

3. **Coalesced-Spine Visitor Disjointness & Unique-Witness Collapse
   (`disjoint_superEdge_visitors_of_eopt_shortcut_min`,
   `same_witness_close_superEdges_card_le_one_of_shortcut_min`)**:
   At every `E_opt`-confined coalition-minimal profile `σ` (`∀ τ, EoptConfined E_opt σ τ → Φ(σ) ≤ Φ(τ)`),
   any two distinct active super-edges `u₁, u₂ ∈ B` whose witnesses `q₁, q₂` are linked by an
   `E_opt`-confined connector `Q : src q₁ → src q₂` satisfying
   `walkEdgeCost (takeUntil u₁) + walkEdgeCost Q + walkEdgeCost (takeUntil u₂) < min (walkCost (W u₁)) (walkCost (W u₂))`
   have **strictly disjoint visitor sets** (`Disjoint (visitors u₁) (visitors u₂)`), eliminating
   ancestor-descendant crowding along coalesced degree-`2` Steiner spines and collapsing same-witness
   multiplicity on `(1 / 3)`-close same-class super-edges from `512` down to `1`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

/-! ## 1. Universal Discrete-Concavity Share-Charging & Shared-Pay Steiner-Branch Absorption -/

section SharedPaySteinerBranchAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma walk_toFinset_subset_edgeFinset_sps
    {u v : V} (w : G.graph.Walk u v) :
    w.edges.toFinset ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet w (List.mem_toFinset.mp he)

private lemma harmonicSum_sub_ge_div_sps {b : ℕ} :
    ∀ {r L : ℕ}, b + r ≤ L → (r : ℝ) / (L : ℝ) ≤ harmonicSum L - harmonicSum b
  | 0, L, hbr => by
      simp only [Nat.add_zero] at hbr
      have hm : harmonicSum b ≤ harmonicSum L := harmonicSum_mono hbr
      simp only [Nat.cast_zero, zero_div]
      linarith
  | r + 1, L, hbr => by
      have ih := harmonicSum_sub_ge_div_sps (r := r) (L := b + r) le_rfl
      have hbr_le_L : ((b + r : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : b + r ≤ L)
      have h1 : (r : ℝ) / (L : ℝ) ≤ harmonicSum (b + r) - harmonicSum b := by
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hbr_pos : (0 : ℝ) < ((b + r : ℕ) : ℝ) := by
            have : 0 < b + r := by omega
            positivity
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg r) hbr_pos hbr_le_L).trans ih
      have hstep :
          harmonicSum (b + (r + 1)) - harmonicSum (b + r) = 1 / ((b + r + 1 : ℕ) : ℝ) := by
        have heq : harmonicSum (b + (r + 1)) = harmonicSum (b + r) + 1 / ((b + r + 1 : ℕ) : ℝ) := by
          rw [← Nat.add_assoc]; rfl
        linarith
      have hinv : 1 / (L : ℝ) ≤ 1 / ((b + r + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbr)
      have hmono : harmonicSum (b + (r + 1)) ≤ harmonicSum L := harmonicSum_mono hbr
      have hadd_div : ((r + 1 : ℕ) : ℝ) / (L : ℝ) = (r : ℝ) / (L : ℝ) + 1 / (L : ℝ) := by
        push_cast; rw [add_div]
      linarith

private lemma harmonicSum_add_sub_le_div_of_pos_sps {L : ℕ} (hL : 0 < L) :
    ∀ d : ℕ, harmonicSum (L + d) - harmonicSum L ≤ (d : ℝ) / (L : ℝ)
  | 0 => by simp
  | d + 1 => by
      have ih := harmonicSum_add_sub_le_div_of_pos_sps hL d
      have hsucc :
          harmonicSum (L + (d + 1)) = harmonicSum (L + d) + 1 / ((L + d + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hinv : 1 / ((L + d + 1 : ℕ) : ℝ) ≤ 1 / (L : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast hL)
          (by exact_mod_cast (by omega : L ≤ L + d + 1))
      have hdiv : ((d + 1 : ℕ) : ℝ) / (L : ℝ) = (d : ℝ) / (L : ℝ) + 1 / (L : ℝ) := by
        push_cast; rw [add_div]
      linarith

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] in
/-- **Universal Discrete-Concavity Harmonic Inequality**:
For any loads `L', b, r, s, L : ℕ` satisfying `L' ≤ b + s`, `b + r ≤ L`, and `0 < L` (with **no**
order restriction between `s` and `r` or `b + s` and `L`),
`harmonicSum L' - harmonicSum L ≤ ((s : ℝ) - (r : ℝ)) / (L : ℝ)`. -/
theorem harmonicSum_concavity_ineq {L' b r s L : ℕ}
    (hL' : L' ≤ b + s) (hbr : b + r ≤ L) (hL : 0 < L) :
    harmonicSum L' - harmonicSum L ≤ ((s : ℝ) - (r : ℝ)) / (L : ℝ) := by
  have hm1 : harmonicSum L' ≤ harmonicSum (b + s) := harmonicSum_mono hL'
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  by_cases hle : b + s ≤ L
  · have heq : (b + s) + (L - (b + s)) = L := Nat.add_sub_of_le hle
    have hlow := harmonicSum_sub_ge_div_sps (b := b + s) (r := L - (b + s)) (L := L) (by omega)
    have hnum_le : -(((L - (b + s) : ℕ) : ℝ)) ≤ (s : ℝ) - (r : ℝ) := by
      have hcast : ((L - (b + s) : ℕ) : ℝ) = (L : ℝ) - ((b : ℝ) + (s : ℝ)) := by
        rw [Nat.cast_sub hle, Nat.cast_add]
      have hbr_r : (b : ℝ) + (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast hbr
      linarith
    have hdiv_le :
        -(((L - (b + s) : ℕ) : ℝ) / (L : ℝ)) ≤ ((s : ℝ) - (r : ℝ)) / (L : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hnum_le (le_of_lt hL_pos_r)
    linarith
  · have hlt : L ≤ b + s := by omega
    have hup := harmonicSum_add_sub_le_div_of_pos_sps hL (b + s - L)
    rw [Nat.add_sub_of_le hlt] at hup
    have hnat : b + s - L ≤ s := by omega
    have hnum_le : ((b + s - L : ℕ) : ℝ) ≤ (s : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub hlt, Nat.cast_add]
      have hbr_r : (b : ℝ) + (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast hbr
      linarith
    have hdiv_le :
        ((b + s - L : ℕ) : ℝ) / (L : ℝ) ≤ ((s : ℝ) - (r : ℝ)) / (L : ℝ) :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hL_pos_r)
    linarith

/-- **Factor-`2` Active-Tree Closeness + Bounded-Load Prefix → `(1 / 32)` Shared-Pay Bridge**:
Even when a prefix walk `P_pre` has raw cost up to `2 * C` (`γ = 1 / 2` active-tree closeness),
if the edges of `P_pre` with load `≤ 128` have total raw cost at most `(1 / 64) * C`, then the
Shapley shared payment `∑ e ∈ P_pre.edges.toFinset, cost e / edgeLoad σ e` is strictly below
`(1 / 32) * C` (since `1 / 64 + 2 / 129 < 1 / 32`). -/
theorem sharedPay_le_of_walkEdgeCost_and_boundedLoad
    (σ : G.Profile) {u v : V} (P_pre : G.graph.Walk u v) {C : ℝ} (hC : 0 ≤ C)
    (hraw : G.walkEdgeCost P_pre ≤ 2 * C)
    (hlow :
      (∑ e ∈ P_pre.edges.toFinset.filter (fun e ↦ G.edgeLoad σ e ≤ 128), G.cost e) ≤
        (1 / 64 : ℝ) * C) :
    (∑ e ∈ P_pre.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) ≤ (1 / 32 : ℝ) * C := by
  let E_le := P_pre.edges.toFinset.filter (fun e ↦ G.edgeLoad σ e ≤ 128)
  let E_gt := P_pre.edges.toFinset.filter (fun e ↦ ¬ (G.edgeLoad σ e ≤ 128))
  have hsplit :=
    sum_filter_add_sum_filter_not P_pre.edges.toFinset (fun e ↦ G.edgeLoad σ e ≤ 128)
      (fun e ↦ G.cost e / (G.edgeLoad σ e : ℝ))
  have hle_part :
      (∑ e ∈ E_le, G.cost e / (G.edgeLoad σ e : ℝ)) ≤ (1 / 64 : ℝ) * C := by
    have h1 : (∑ e ∈ E_le, G.cost e / (G.edgeLoad σ e : ℝ)) ≤ ∑ e ∈ E_le, G.cost e := by
      refine sum_le_sum fun e _ ↦ ?_
      by_cases h0 : G.edgeLoad σ e = 0
      · rw [h0, Nat.cast_zero, div_zero]
        exact G.cost_nonneg e
      · have h1r : (1 : ℝ) ≤ (G.edgeLoad σ e : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero h0)
        calc G.cost e / (G.edgeLoad σ e : ℝ)
            ≤ G.cost e / 1 := div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
          _ = G.cost e := div_one _
    exact h1.trans hlow
  have hgt_part :
      (∑ e ∈ E_gt, G.cost e / (G.edgeLoad σ e : ℝ)) ≤ (2 / 129 : ℝ) * C := by
    have h1 :
        (∑ e ∈ E_gt, G.cost e / (G.edgeLoad σ e : ℝ)) ≤
          ∑ e ∈ E_gt, (1 / 129 : ℝ) * G.cost e := by
      refine sum_le_sum fun e he ↦ ?_
      have hgt : 129 ≤ G.edgeLoad σ e := by
        have hnot := (mem_filter.mp he).2
        omega
      have h129 : (129 : ℝ) ≤ (G.edgeLoad σ e : ℝ) := by exact_mod_cast hgt
      calc G.cost e / (G.edgeLoad σ e : ℝ)
          ≤ G.cost e / 129 :=
            div_le_div_of_nonneg_left (G.cost_nonneg e) (by norm_num) h129
        _ = (1 / 129 : ℝ) * G.cost e := by ring
    have h2 : (∑ e ∈ E_gt, G.cost e) ≤ G.walkEdgeCost P_pre := by
      unfold ShapleyNetworkGame.walkEdgeCost
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ ↦ G.cost_nonneg e)
    rw [← mul_sum] at h1
    have h3 : (1 / 129 : ℝ) * (∑ e ∈ E_gt, G.cost e) ≤ (1 / 129 : ℝ) * (2 * C) :=
      mul_le_mul_of_nonneg_left (h2.trans hraw) (by norm_num)
    linarith
  linarith

private lemma harmonicSum_add_le_sps (b : ℕ) :
    ∀ s : ℕ, harmonicSum (b + s) ≤ harmonicSum b + harmonicSum s
  | 0 => by
      have h0 : harmonicSum 0 = 0 := rfl
      simp [h0]
  | s + 1 => by
      have ih := harmonicSum_add_le_sps b s
      have hlhs :
          harmonicSum (b + (s + 1)) = harmonicSum (b + s) + 1 / ((b + s + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hrhs :
          harmonicSum (s + 1) = harmonicSum s + 1 / ((s + 1 : ℕ) : ℝ) := rfl
      have hinv : 1 / ((b + s + 1 : ℕ) : ℝ) ≤ 1 / ((s + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : s + 1 ≤ b + s + 1))
      linarith

private lemma harmonicSum_mid_ineq_sps {L' b r s M L : ℕ}
    (hL' : L' ≤ b + s) (hb : 1 ≤ b) (hsM : s ≤ M) (hbr : b + r ≤ L) :
    harmonicSum L' - harmonicSum L ≤
      (harmonicSum (M + 1) - 1) - (r : ℝ) / (L : ℝ) := by
  have h1 : harmonicSum L' - harmonicSum b ≤ harmonicSum (M + 1) - 1 :=
    ((sub_le_sub_right (harmonicSum_mono hL') _).trans
      (harmonicSum_add_sub_le_succ_sub_one_of_pos hb s)).trans
      (sub_le_sub_right (harmonicSum_mono (Nat.add_le_add_right hsM 1)) 1)
  have h2 := harmonicSum_sub_ge_div_sps hbr
  linarith

/-- **Shared-Pay Internal Steiner-Branch Descendant-Closed Absorption Potential Theorem**:
Upgrades `rosenthalPotential_steinerBranchTourChainAbsorb_sub_le` using
`harmonicSum_concavity_ineq`: whenever `(P_br_pre t).edges.toFinset ⊆ pathEdgeFinset (σ (q t))`
(`t < K`), the penalty from `P_br_pre t` is `2 * |D t| * (∑ e ∈ (P_br_pre t).edges.toFinset, cost e / edgeLoad σ e)`
(**Shapley shared payment**, NOT raw `walkEdgeCost`!). -/
theorem rosenthalPotential_steinerBranchSharedPayAbsorb_sub_le
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K : ℕ) (q : ℕ → Player) (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
    (E_br_suf : ℕ → Finset (Sym2 V))
    (Q_conn : ∀ h : ℕ,
      G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂))
    (hi_not_D : ∀ t < K, i ∉ D t)
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hbr_pre_sub : ∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (q t)))
    (hqt_decomp : ∀ t < K,
      G.pathEdgeFinset (σ (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t)
    (hin_sub : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hsuf_sub : ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
      E_br_suf t ⊆ G.pathEdgeFinset (σ p))
    (hin_disj : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) :
    let M := ∑ t ∈ range K, (D t).card
    G.rosenthalPotential
        (G.steinerBranchTourChainAbsorbProfile σ W_pre W_mid P_suf K q w_br P_br_pre
          Q_conn D hdst P_in) -
        G.rosenthalPotential σ ≤
      (∑ t ∈ range K,
          ((D t).card : ℝ) *
            ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
              G.playerCost σ (q t))) +
        (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
        (∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) +
        harmonicSum M * G.walkEdgeCost W_pre +
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid := by
  let M : ℕ := ∑ t ∈ range K, (D t).card
  let σ' :=
    G.steinerBranchTourChainAbsorbProfile σ W_pre W_mid P_suf K q w_br P_br_pre Q_conn D hdst P_in
  let S_all : Finset Player := (range K).biUnion D
  have hpw_disj : (↑(range K) : Set ℕ).PairwiseDisjoint D := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact hD_disj (mem_range.mp (mem_coe.mp ht₁)) (mem_range.mp (mem_coe.mp ht₂)) hne
  have hS_all_card : S_all.card = M := card_biUnion hpw_disj
  have hi_not_S : i ∉ S_all := by
    intro hiS
    rcases mem_biUnion.mp hiS with ⟨t, ht, hiD⟩
    exact hi_not_D t (mem_range.mp ht) hiD
  let isInEdge : Sym2 V → Player → Prop := fun e p ↦
    ∃ (t : ℕ) (ht : t < K) (hp : p ∈ D t), e ∈ (P_in t ht p hp).edges.toFinset
  let B_out : Sym2 V → Finset Player := fun e ↦
    (univ \ S_all).filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)
  let B_in : Sym2 V → Finset Player := fun e ↦ S_all.filter (isInEdge e)
  let B_stay : Sym2 V → Finset Player := fun e ↦ B_out e ∪ B_in e
  let R_tail : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ E_br_suf t then D t else ∅
  let S_rev : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ (P_br_pre t).edges.toFinset then D t else ∅
  let S_Q : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦
      if e ∈ (backChainWalk Q_conn (t + 1)).edges.toFinset then D t else ∅
  let B_new_edges : ℕ → Finset (Sym2 V) := fun t ↦
    (P_br_pre t).edges.toFinset ∪ (backChainWalk Q_conn (t + 1)).edges.toFinset ∪
      W_pre.edges.toFinset ∪ W_mid.edges.toFinset ∪ P_suf.edges.toFinset
  let S_new : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ B_new_edges t then D t else ∅
  let b : Sym2 V → ℕ := fun e ↦ (B_stay e).card
  let r : Sym2 V → ℕ := fun e ↦ (R_tail e).card
  let s : Sym2 V → ℕ := fun e ↦ (S_new e).card
  let s_rev : Sym2 V → ℕ := fun e ↦ (S_rev e).card
  let s_Q : Sym2 V → ℕ := fun e ↦ (S_Q e).card
  have hR_sub_S : ∀ e : Sym2 V, R_tail e ⊆ S_all := by
    intro e p hp
    rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
    by_cases heq : e ∈ E_br_suf t
    · simp only [heq, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
    · simp [heq] at hpt
  have hr_le_M : ∀ e : Sym2 V, r e ≤ M := fun e ↦
    (card_le_card (hR_sub_S e)).trans_eq hS_all_card
  have hs_le_M : ∀ e : Sym2 V, s e ≤ M := by
    intro e
    have hsub : S_new e ⊆ S_all := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
      by_cases hec : e ∈ B_new_edges t
      · simp only [hec, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
      · simp [hec] at hpt
    exact (card_le_card hsub).trans_eq hS_all_card
  have hr_eq_sum :
      ∀ e : Sym2 V,
        r e = ∑ t ∈ range K, if e ∈ E_br_suf t then (D t).card else 0 := by
    intro e
    dsimp only [r, R_tail]
    have hpw_r :
        (↑(range K) : Set ℕ).PairwiseDisjoint
          (fun t ↦ if e ∈ E_br_suf t then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
    rw [card_biUnion hpw_r]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  have hs_rev_eq_sum :
      ∀ e : Sym2 V,
        s_rev e = ∑ t ∈ range K, if e ∈ (P_br_pre t).edges.toFinset then (D t).card else 0 := by
    intro e
    dsimp only [s_rev, S_rev]
    have hpw_rev :
        (↑(range K) : Set ℕ).PairwiseDisjoint
          (fun t ↦ if e ∈ (P_br_pre t).edges.toFinset then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
    rw [card_biUnion hpw_rev]
    refine sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  have hbr_le_load : ∀ e : Sym2 V, b e + r e ≤ G.edgeLoad σ e := by
    intro e
    have hdisj_br : Disjoint (B_stay e) (R_tail e) := by
      rw [disjoint_union_left]
      refine ⟨disjoint_sdiff_self_left.mono (filter_subset _ _) (hR_sub_S e), ?_⟩
      rw [Finset.disjoint_left]
      intro p hp_bi hp_rt
      rcases (mem_filter.mp hp_bi).2 with ⟨t₁, ht₁, hp₁, he_in⟩
      rcases mem_biUnion.mp hp_rt with ⟨t₂, ht₂_r, hp_ite⟩
      have ht₂ : t₂ < K := mem_range.mp ht₂_r
      by_cases he_br : e ∈ E_br_suf t₂
      · simp only [he_br, ↓reduceIte] at hp_ite
        have hteq : t₁ = t₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hD_disj ht₁ ht₂ hne) hp₁ hp_ite
        subst hteq
        exact Finset.disjoint_left.mp (hin_disj t₁ ht₁ p hp₁) he_in he_br
      · simp [he_br] at hp_ite
    have hsub_load :
        B_stay e ∪ R_tail e ⊆ univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) := by
      intro p hp
      rw [mem_filter]
      refine ⟨mem_univ p, ?_⟩
      rcases mem_union.mp hp with hp_bs | hp_rt
      · rcases mem_union.mp hp_bs with hp_out | hp_bi
        · exact (mem_filter.mp hp_out).2
        · rcases (mem_filter.mp hp_bi).2 with ⟨t, ht, hp_D, he_in⟩
          exact hin_sub t ht p hp_D he_in
      · rcases mem_biUnion.mp hp_rt with ⟨t, ht_r, hp_ite⟩
        have ht : t < K := mem_range.mp ht_r
        by_cases he_br : e ∈ E_br_suf t
        · simp only [he_br, ↓reduceIte] at hp_ite
          exact hsuf_sub t ht p hp_ite he_br
        · simp [he_br] at hp_ite
    dsimp only [b, r]
    unfold ShapleyNetworkGame.edgeLoad
    rw [← card_union_of_disjoint hdisj_br]
    exact card_le_card hsub_load
  have hload_σ'_le : ∀ e : Sym2 V, G.edgeLoad σ' e ≤ b e + s e := by
    intro e
    have hsub' :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆
          B_stay e ∪ S_new e := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (σ' p) := (mem_filter.mp hp).2
      dsimp only [σ', steinerBranchTourChainAbsorbProfile] at hep
      by_cases hpS : p ∈ S_all
      · rcases mem_biUnion.mp hpS with ⟨t, ht_r, hp_D⟩
        have ht : t < K := mem_range.mp ht_r
        rw [G.descendantTourChainAbsorbProfile_apply_mem σ W_pre W_mid P_suf K q Q_conn D hdst
          (fun t' ht' p' hp' ↦ (P_in t' ht' p' hp').append (P_br_pre t').reverse)
          hD_disj ht hp_D] at hep
        rcases G.mem_pathEdgeFinset_descendantTourChainAbsorbPath W_pre W_mid P_suf q Q_conn t
            (hdst t ht p hp_D) ((P_in t ht p hp_D).append (P_br_pre t).reverse) hep with
          hL | (hC | (hPre | (hMid | hSuf)))
        · have hm := List.mem_toFinset.mp hL
          rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hm
          rcases hm with hIn | hBr
          · exact mem_union_left _ (mem_union_right _
              (mem_filter.mpr ⟨hpS, ⟨t, ht, hp_D, List.mem_toFinset.mpr hIn⟩⟩))
          · have he_bn : e ∈ B_new_edges t :=
              mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
                (List.mem_toFinset.mpr hBr))))
            exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
        · have he_bn : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hC)))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
        · have he_bn : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_right _ hPre))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
        · have he_bn : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_right _ hMid)
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
        · have he_bn : e ∈ B_new_edges t := mem_union_right _ hSuf
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [he_bn, hp_D]⟩)
      · have hnotD : ∀ t < K, p ∉ D t := fun t ht hpD ↦
          hpS (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hpD⟩)
        rw [G.descendantTourChainAbsorbProfile_apply_not_mem σ W_pre W_mid P_suf K q Q_conn D hdst
          (fun t' ht' p' hp' ↦ (P_in t' ht' p' hp').append (P_br_pre t').reverse) hnotD] at hep
        exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p, hpS⟩, hep⟩))
    exact (card_le_card hsub').trans (card_union_le _ _)
  have hH_succ_ge_one : 0 ≤ harmonicSum (M + 1) - 1 := by
    have h1 := harmonicSum_pos_of_pos (Nat.succ_pos M)
    linarith
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e) ≤
          ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) + (s_rev e : ℝ) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ) +
            (harmonicSum (M + 1) - 1) *
              (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
            harmonicSum M *
              (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
            (∑ h ∈ range K,
              harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0)) := by
    intro e _
    have hMid_nn :
        0 ≤ (harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg hH_succ_ge_one; split_ifs <;> positivity
    have hPre_nn :
        0 ≤ harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg (harmonicSum_nonneg M); split_ifs <;> positivity
    have hQ_nn :
        0 ≤ ∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) *
            (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    have hs_rev_div_nn : 0 ≤ (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hps : e ∈ P_suf.edges.toFinset
    · have hpos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem (hPsuf_i hps)
      have h1 := harmonicSum_concavity_ineq
        ((hload_σ'_le e).trans (Nat.add_le_add_left (hs_le_M e) (b e))) (hbr_le_load e) hpos
      have hdiv_add :
          ((M : ℝ) + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
            ((M : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) +
              (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) := by ring
      simp only [hps, ↓reduceIte]
      linarith
    · by_cases hwm : e ∈ W_mid.edges.toFinset
      · have hi_out : i ∈ B_out e :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hWmid_i hwm⟩
        have hb_pos : 1 ≤ b e := card_pos.mpr ⟨i, mem_union_left _ hi_out⟩
        have h1 := harmonicSum_mid_ineq_sps
          (hload_σ'_le e) hb_pos (hs_le_M e) (hbr_le_load e)
        have hdiv_add :
            (0 + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
              (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) -
                (r e : ℝ) / (G.edgeLoad σ e : ℝ) := by ring
        simp only [hps, hwm, ↓reduceIte, mul_one]
        linarith
      · by_cases hwp : e ∈ W_pre.edges.toFinset
        · have h1 : harmonicSum (G.edgeLoad σ' e) ≤ harmonicSum (b e + s e) :=
            harmonicSum_mono (hload_σ'_le e)
          have h2 := harmonicSum_add_le_sps (b e) (s e)
          have h3 := harmonicSum_sub_ge_div_sps (hbr_le_load e)
          have h4 : harmonicSum (s e) ≤ harmonicSum M := harmonicSum_mono (hs_le_M e)
          have hdiv_add :
              (0 + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
                (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) -
                  (r e : ℝ) / (G.edgeLoad σ e : ℝ) := by ring
          simp only [hps, hwm, hwp, ↓reduceIte, mul_one, mul_zero]
          linarith
        · -- Neither in `P_suf`, `W_mid`, nor `W_pre`: `S_new e ⊆ S_rev e ∪ S_Q e`,
          -- so `edgeLoad σ' e ≤ (b e + s_rev e) + s_Q e`!
          have hs_sub_union : S_new e ⊆ S_rev e ∪ S_Q e := by
            intro p hp
            rcases mem_biUnion.mp hp with ⟨t, ht_r, hpt⟩
            by_cases hec : e ∈ B_new_edges t
            · simp only [hec, ↓reduceIte] at hpt
              dsimp only [B_new_edges] at hec
              rcases mem_union.mp hec with he1234 | heSuf
              · rcases mem_union.mp he1234 with he123 | heMid
                · rcases mem_union.mp he123 with he12 | hePre
                  · rcases mem_union.mp he12 with heBr | heC
                    · exact mem_union_left _ (mem_biUnion.mpr ⟨t, ht_r, by simp [heBr, hpt]⟩)
                    · exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht_r, by simp [heC, hpt]⟩)
                  · exact absurd hePre hwp
                · exact absurd heMid hwm
              · exact absurd heSuf hps
            · simp [hec] at hpt
          have hload_split : G.edgeLoad σ' e ≤ (b e + s_rev e) + s_Q e := by
            have hc : s e ≤ s_rev e + s_Q e :=
              (card_le_card hs_sub_union).trans (card_union_le _ _)
            have hl := hload_σ'_le e
            omega
          have hStep1 :
              harmonicSum (G.edgeLoad σ' e) ≤
                harmonicSum (b e + s_rev e) + harmonicSum (s_Q e) :=
            (harmonicSum_mono hload_split).trans
              (harmonicSum_add_le_sps (b e + s_rev e) (s_Q e))
          have hStep2 :
              harmonicSum (b e + s_rev e) - harmonicSum (G.edgeLoad σ e) ≤
                ((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) := by
            by_cases hsrev0 : s_rev e = 0
            · rw [hsrev0, Nat.add_zero, Nat.cast_zero, zero_sub, neg_div]
              have h3 := harmonicSum_sub_ge_div_sps (hbr_le_load e)
              linarith
            · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hsrev0)
              rcases mem_biUnion.mp hp₀ with ⟨t₀, ht₀_r, hpt₀⟩
              have ht₀ : t₀ < K := mem_range.mp ht₀_r
              have he_br₀ : e ∈ (P_br_pre t₀).edges.toFinset := by
                by_contra hnot_br
                simp [hnot_br] at hpt₀
              have hL_pos : 0 < G.edgeLoad σ e :=
                G.edgeLoad_pos_of_mem (hbr_pre_sub t₀ ht₀ he_br₀)
              exact harmonicSum_concavity_ineq le_rfl (hbr_le_load e) hL_pos
          have hSQ_le :
              harmonicSum (s_Q e) ≤
                ∑ h ∈ range K,
                  harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                    (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
            by_cases hsQ0 : s_Q e = 0
            · rw [hsQ0, show harmonicSum 0 = 0 from rfl]; exact hQ_nn
            · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hsQ0)
              have hex_h : ∃ h < K, e ∈ (Q_conn h).edges.toFinset := by
                rcases mem_biUnion.mp hp₀ with ⟨t, ht_r, hpt⟩
                have ht : t < K := mem_range.mp ht_r
                by_cases heC : e ∈ (backChainWalk Q_conn (t + 1)).edges.toFinset
                · obtain ⟨h, hlt, hm⟩ :=
                    mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp heC)
                  exact ⟨h, by omega, List.mem_toFinset.mpr hm⟩
                · simp [heC] at hpt
              let h₀ := Nat.find hex_h
              have hh₀_lt : h₀ < K := (Nat.find_spec hex_h).1
              have hh₀_mem : e ∈ (Q_conn h₀).edges.toFinset := (Nat.find_spec hex_h).2
              have hSQ_sub_ico : S_Q e ⊆ (Ico h₀ K).biUnion D := by
                intro p hp
                rcases mem_biUnion.mp hp with ⟨t, ht_r, hpt⟩
                have ht : t < K := mem_range.mp ht_r
                by_cases heC : e ∈ (backChainWalk Q_conn (t + 1)).edges.toFinset
                · simp only [heC, ↓reduceIte] at hpt
                  obtain ⟨h, hlt, hm⟩ :=
                    mem_edges_backChainWalk Q_conn (t + 1) (List.mem_toFinset.mp heC)
                  have hh_ge : h₀ ≤ h :=
                    Nat.find_min' hex_h ⟨by omega, List.mem_toFinset.mpr hm⟩
                  exact mem_biUnion.mpr ⟨t, mem_Ico.mpr ⟨by omega, ht⟩, hpt⟩
                · simp [heC] at hpt
              have hpw_ico : (↑(Ico h₀ K) : Set ℕ).PairwiseDisjoint D := by
                intro t₁ ht₁ t₂ ht₂ hne
                exact hD_disj (mem_Ico.mp (mem_coe.mp ht₁)).2 (mem_Ico.mp (mem_coe.mp ht₂)).2 hne
              have hsQ_le_ico : s_Q e ≤ ∑ t ∈ Ico h₀ K, (D t).card :=
                (card_le_card hSQ_sub_ico).trans_eq (card_biUnion hpw_ico)
              have hterm_le :
                  harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) ≤
                    ∑ h ∈ range K,
                      harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                        (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0) := by
                have hval_h₀ :
                    harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) =
                      harmonicSum (∑ t ∈ Ico h₀ K, (D t).card) *
                        (if e ∈ (Q_conn h₀).edges.toFinset then (1 : ℝ) else 0) := by
                  simp [hh₀_mem]
                rw [hval_h₀]
                exact single_le_sum
                  (f := fun h ↦ harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                    (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))
                  (fun h _ ↦ by
                    apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity)
                  (mem_range.mpr hh₀_lt)
              exact (harmonicSum_mono hsQ_le_ico).trans hterm_le
          simp only [hps, hwm, hwp, ↓reduceIte, zero_add, mul_zero]
          linarith
  have hpot_diff :
      G.rosenthalPotential σ' - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro e _; ring
  have hwalk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        G.walkEdgeCost W =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ W.edges.toFinset then G.cost e else 0 := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sps W)]
  have hpay_walk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        (∑ e ∈ W.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ W.edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro x y W
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sps W)]
  have hplayer_eq :
      ∀ p : Player,
        G.playerCost σ p =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ p) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro p
    unfold ShapleyNetworkGame.playerCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ p))]
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
    Nat.cast_sum (range K) (fun t ↦ (D t).card)
  have hqt_point :
      ∀ t ∈ range K, ∀ e ∈ G.graph.edgeFinset,
        (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
            (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0) ≤
          if e ∈ E_br_suf t then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro t ht e _
    have ht_lt : t < K := mem_range.mp ht
    have hdiv_nn : 0 ≤ G.cost e / (G.edgeLoad σ e : ℝ) :=
      div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
    by_cases heq : e ∈ G.pathEdgeFinset (σ (q t))
    · by_cases heBr : e ∈ (P_br_pre t).edges.toFinset
      · simp only [heq, heBr, ↓reduceIte, sub_self]
        split_ifs <;> linarith
      · have heSuf : e ∈ E_br_suf t :=
          (mem_union.mp (hqt_decomp t ht_lt heq)).resolve_left heBr
        simp [heq, heBr, heSuf]
    · simp only [heq, ↓reduceIte, zero_sub]
      split_ifs <;> linarith
  have hsrev_minus_r_le :
      ∀ e ∈ G.graph.edgeFinset,
        G.cost e * (((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) ≤
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((2 : ℝ) *
                  (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ)
                   else 0) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                 else 0)) := by
    intro e he
    have hr_cast :
        (r e : ℝ) = ∑ t ∈ range K, if e ∈ E_br_suf t then ((D t).card : ℝ) else 0 := by
      rw [hr_eq_sum e, Nat.cast_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    have hsrev_cast :
        (s_rev e : ℝ) =
          ∑ t ∈ range K, if e ∈ (P_br_pre t).edges.toFinset then ((D t).card : ℝ) else 0 := by
      rw [hs_rev_eq_sum e, Nat.cast_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    have h1 :
        G.cost e * (((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) =
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
                (if e ∈ E_br_suf t then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
      rw [hsrev_cast, hr_cast, ← sum_sub_distrib, div_eq_mul_inv, sum_mul, mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    rw [h1]
    refine sum_le_sum fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hqt_point t ht e he]) (Nat.cast_nonneg _)
  have hsum_le :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e))) ≤
        ∑ e ∈ G.graph.edgeFinset,
          (G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ)) +
            (∑ t ∈ range K,
              ((D t).card : ℝ) *
                ((2 : ℝ) *
                    (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ)
                     else 0) -
                  (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                   else 0))) +
            G.cost e *
              ((harmonicSum (M + 1) - 1) *
                (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (∑ h ∈ range K,
                harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                  (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) := by
    refine sum_le_sum fun e he ↦ ?_
    have hb1 := mul_le_mul_of_nonneg_left (hedge_bound e he) (G.cost_nonneg e)
    have hb2 := hsrev_minus_r_le e he
    have hsplit_div :
        G.cost e *
            (((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) + (s_rev e : ℝ) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ)) =
          G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ)) +
            G.cost e * (((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) := by ring
    linarith
  have hpart_ps :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
            (G.edgeLoad σ e : ℝ))) =
        ∑ t ∈ range K,
          ((D t).card : ℝ) *
            (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
    rw [← sum_mul, ← hM_cast, hpay_walk_eq P_suf, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_qt :
      (∑ e ∈ G.graph.edgeFinset,
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((2 : ℝ) *
                  (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ)
                   else 0) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                 else 0))) =
        (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
          (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) := by
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hpay_walk_eq (P_br_pre t), hplayer_eq (q t), mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ ↦ by ring
  have hpart_mid :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0))) =
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid := by
    rw [hwalk_eq W_mid, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_pre :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0))) =
        harmonicSum M * G.walkEdgeCost W_pre := by
    rw [hwalk_eq W_pre, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_Q :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K,
              harmonicSum (∑ t ∈ Ico h K, (D t).card) *
                (if e ∈ (Q_conn h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K,
          harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [hwalk_eq (Q_conn h), mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  rw [hpot_diff]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    hpart_ps, hpart_qt, hpart_mid, hpart_pre, hpart_Q] at hsum_le
  have hcore_diff :
      (∑ t ∈ range K,
          ((D t).card : ℝ) *
            (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
        (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) =
      ∑ t ∈ range K,
        ((D t).card : ℝ) *
          ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
            G.playerCost σ (q t)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro t _; ring
  linarith

end SharedPaySteinerBranchAbsorption


/-! ## 2. Scheduled Shared-Pay Internal Steiner-Branch Abandon-or-Absorb Theorem -/

section ScheduledSharedPaySteinerAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] in
private lemma sharedPayBall_connector_cost_le_sps
    (m : ℕ) (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    {α j₁ K : ℕ} (hjK : j₁ + K ≤ m)
    (hval : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (D : ℕ → Finset Player)
    (hD_pos : ∀ t < K, 1 ≤ (D t).card)
    (w_conn : ℕ → ℝ)
    (hw_nn : ∀ h < K, 0 ≤ w_conn h)
    (hw_le : ∀ h < K, w_conn h ≤ c_step (j₁ + h)) :
    (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) ≤
      ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) := by
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let M : ℕ := ∑ t ∈ range K, (D t).card
  let F_act := (range K).filter fun h ↦ j₁ + h ∈ Ref
  have hconn_filt :
      (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) ≤
        ∑ h ∈ F_act, harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h) := by
    have hsplit :
        (∑ h ∈ range K, harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h) =
          ∑ h ∈ range K,
            if j₁ + h ∈ Ref then harmonicSum (∑ t ∈ Ico h K, (D t).card) * w_conn h
            else 0 := by
      refine sum_congr rfl fun h hh ↦ ?_
      have hlt : h < K := mem_range.mp hh
      by_cases href : j₁ + h ∈ Ref
      · simp [href]
      · simp only [href, ↓reduceIte]
        have hlt_m : j₁ + h < m := by omega
        have hnot_pos : ¬ (0 < c_step (j₁ + h)) := fun hp ↦
          href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
        have hc0 : c_step (j₁ + h) = 0 :=
          le_antisymm (le_of_not_gt hnot_pos) (hc_nn (j₁ + h) hlt_m)
        have hw0 : w_conn h = 0 :=
          le_antisymm ((hw_le h hlt).trans_eq hc0) (hw_nn h hlt)
        rw [hw0, mul_zero]
    rw [hsplit, ← sum_filter]
    refine sum_le_sum fun h hh ↦ ?_
    have hlt : h < K := mem_range.mp (mem_of_mem_filter _ hh)
    exact mul_le_mul_of_nonneg_left (hw_le h hlt) (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (j₁ + h) ∈ range (α - 1) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hrK, href⟩
    have hlt : h < K := mem_range.mp hrK
    have hico : j₁ + h ∈ Ico j₁ (j₁ + K) := mem_Ico.mpr ⟨by omega, by omega⟩
    have hcls2 : cls (j₁ + h) + 2 ≤ α := hval.2.1 (j₁ + h) (mem_inter.mpr ⟨hico, href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun h ↦ harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h))] at hconn_filt
  have hconn_fib :
      (∑ β ∈ range (α - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (j₁ + x) = β),
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h)) ≤
        (M : ℝ) *
          (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun β _ ↦ ?_
    let F_β := F_act.filter fun x ↦ cls (j₁ + x) = β
    have h1 :
        (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card) * c_step (j₁ + h)) ≤
          (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card)) * (256 : ℝ) ^ (β + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun h hh ↦ ?_
      rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp hFact with ⟨_, href⟩
      rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
      have hone_c : 1 ≤ c_step (j₁ + h) := hc_one (j₁ + h) (mem_range.mp hrm) hpos_c
      have hlt_256 := (dyadicClass256_spec hone_c).2
      change c_step (j₁ + h) < (256 : ℝ) ^ (cls (j₁ + h) + 1) at hlt_256
      rw [hcls_eq] at hlt_256
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
    have hFβ_sub : F_β ⊆ range K := (filter_subset _ _).trans (filter_subset _ _)
    have h2 := sum_harmonicSum_descendant_tail_le_mul_sq K D hD_pos F_β hFβ_sub
    change (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K, (D t).card)) ≤
      (M : ℝ) * (harmonicSum F_β.card) ^ 2 at h2
    have hcard_le :
        F_β.card ≤ (((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card := by
      have himg_sub :
          F_β.image (fun x ↦ j₁ + x) ⊆
            ((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β := by
        intro s hs
        rcases mem_image.mp hs with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨hrK, href⟩
        have hlt := mem_range.mp hrK
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩, hcls_eq⟩
      have hinj_add : Set.InjOn (fun x ↦ j₁ + x) ↑F_β := by
        intro x₁ _ x₂ _ h; dsimp only at h; omega
      rw [← card_image_of_injOn hinj_add]
      exact card_le_card himg_sub
    have hH_sq_le :
        (harmonicSum F_β.card) ^ 2 ≤
          (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (harmonicSum_nonneg F_β.card) (harmonicSum_mono hcard_le)
    have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := pow_nonneg (by norm_num) _
    have hMr_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hle_prod := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le hMr_nn)) hpow_β
    exact h1.trans (by linarith)
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j₁ (j₁ + K)) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  exact hconn_filt.trans (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud_half (Nat.cast_nonneg M)))

/-- **Scheduled Shared-Pay Internal Steiner-Branch Descendant-Closed Abandon-or-Absorb Theorem**:
Replaces the raw prefix walk-cost bound `walkEdgeCost (P_br_pre t) ≤ (1 / 32) * walkEdgeCost W_mid`
of `scheduled_steinerBranch_abandon_or_absorb` by the **Shapley shared-payment bound**
`(∑ e ∈ (P_br_pre t).edges.toFinset, cost e / edgeLoad σ_fr e) ≤ (1 / 32) * walkEdgeCost W_mid`
(which holds even under factor-`2` active-tree closeness `walkEdgeCost (P_br_pre t) ≤ 2 * C` via
`sharedPay_le_of_walkEdgeCost_and_boundedLoad`), proving strict potential drop
`Φ(τ_abs) - Φ(σ_act) < -(3 / 8) * M * walkEdgeCost W_mid` and complete load-`0` deletion of every
`(range K).biUnion D`-exclusive Steiner super-edge! -/
theorem scheduled_steinerBranch_sharedPay_abandon_or_absorb
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V))
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player →
      a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < 2 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 2 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 2 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 2 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₁ K : ℕ} (hα : 2 ≤ α) (hK25 : 25 ≤ K) (hK_lt : K < Fintype.card Player)
    (hjK : j₁ + K ≤ 2 * Fintype.card Player)
    (hval : IsValidHarmonicRange
      ((range (2 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₁ (j₁ + K))
    (σ_act : G.Profile)
    (hact_base : ∀ p : Player, p ≠ a (j₁ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base)
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₁ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₁ % Fintype.card Player))))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player))))
    (hdisj_mid_suf : Disjoint W_mid.edges.toFinset P_suf.edges.toFinset)
    (hWmid_not_base : ∀ e ∈ W_mid.edges.toFinset, e ∉ E_base)
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ σ_fr : G.Profile,
      G.BaseConfinedExcept E_base (a (j₁ % Fintype.card Player)) σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base (a (j₁ % Fintype.card Player)) σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      ∀ (w_br : ℕ → V)
        (P_br_pre : ∀ t : ℕ,
          G.graph.Walk (G.src (a (((j₁ + t) + 1) % Fintype.card Player))) (w_br t))
        (E_br_suf : ℕ → Finset (Sym2 V))
        (D : ℕ → Finset Player)
        (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t)),
        (∀ t < K, 1 ≤ (D t).card) →
        (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂)) →
        (∀ t < K, a (j₁ % Fintype.card Player) ∉ D t) →
        (∀ t < K, (P_br_pre t).edges.toFinset ⊆
          G.pathEdgeFinset (σ_fr (a (((j₁ + t) + 1) % Fintype.card Player)))) →
        (∀ t < K,
          (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
            (1 / 32 : ℝ) * G.walkEdgeCost W_mid) →
        (∀ t < K,
          G.pathEdgeFinset (σ_fr (a (((j₁ + t) + 1) % Fintype.card Player))) ⊆
            (P_br_pre t).edges.toFinset ∪ E_br_suf t) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
          E_br_suf t ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) →
        ∃ τ_abs : G.Profile,
          (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
            e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₁ % Fintype.card Player)))) ∧
          (∀ e : Sym2 V,
            (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
            (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
              e ∉ (P_in t ht p hp).edges.toFinset) →
            (∀ t < K, e ∉ (P_br_pre t).edges.toFinset) →
            (∀ h < K, e ∉ (Q_step (j₁ + h)).edges.toFinset) →
            e ∉ W_pre.edges.toFinset →
            e ∉ W_mid.edges.toFinset →
            e ∉ P_suf.edges.toFinset →
            G.edgeLoad τ_abs e = 0) ∧
          G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
            -(3 / 8 : ℝ) * ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) * G.walkEdgeCost W_mid) := by
  let n : ℕ := Fintype.card Player
  let m : ℕ := 2 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let i : Player := a (j₁ % n)
  let q : ℕ → Player := fun t ↦ a (((j₁ + t) + 1) % n)
  have hcard : 0 < n := by omega
  have hq_ne_i : ∀ t < K, q t ≠ i := by
    intro t ht heq
    have hmod := hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    change ((j₁ + t) + 1) % Fintype.card Player = j₁ % Fintype.card Player at hmod
    have hd1 := Nat.div_add_mod ((j₁ + t) + 1) (Fintype.card Player)
    have hd2 := Nat.div_add_mod j₁ (Fintype.card Player)
    rw [hmod] at hd1
    have hle_div : j₁ / Fintype.card Player ≤ ((j₁ + t) + 1) / Fintype.card Player :=
      Nat.div_le_div_right (by omega)
    rcases eq_or_lt_of_le hle_div with hdiv_eq | hdiv_lt
    · rw [← hdiv_eq] at hd1; omega
    · have hmul :
          Fintype.card Player * (j₁ / Fintype.card Player + 1) ≤
            Fintype.card Player * (((j₁ + t) + 1) / Fintype.card Player) :=
        Nat.mul_le_mul_left _ hdiv_lt
      have hexp :
          Fintype.card Player * (j₁ / Fintype.card Player + 1) =
            Fintype.card Player * (j₁ / Fintype.card Player) + Fintype.card Player := by ring
      omega
  obtain ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, hsole_fr⟩ :=
    G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_base
  have hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base :=
    hbc_fr.2
  have hload1_fr : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ_fr e = 1 :=
    fun e he ↦ hsole_fr e (hWmid_i he) (hWmid_not_base e he)
  have hWpre_fr : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWpre_i
  have hWmid_fr : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWmid_i
  have hPsuf_fr : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hPsuf_i
  let q₀ : Player := q 0
  have hq₀_ne_i : q₀ ≠ i := hq_ne_i 0 (by omega)
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    ((Q_step j₁).append
      (G.castDstWalk ((hmulticast q₀).trans (hmulticast i).symm) (σ_fr q₀).1)).toPath
  let τ_ab : G.Profile := Function.update σ_fr i p_ab
  have hτ_ab_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq₀
      · exact hQ_base j₁ (by omega) e hQ
      · exact hother_base q₀ hq₀_ne_i e ((G.mem_pathEdgeFinset (σ_fr q₀) e).mpr hq₀)
    · dsimp only [τ_ab] at he
      rw [Function.update_of_ne hpi] at he
      exact hother_base p hpi e he
  have hτ_ab_zero : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0 := by
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep
    exact hWmid_not_base e he (hτ_ab_base p e hep)
  by_cases habandon : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
  · exact Or.inl ⟨τ_ab, hτ_ab_base, hτ_ab_zero, lt_of_lt_of_le habandon hpot_fr_le⟩
  · refine Or.inr ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, ?_⟩
    have hpot_ge : G.rosenthalPotential σ_fr ≤ G.rosenthalPotential τ_ab :=
      le_of_not_gt habandon
    have hpc_le_ab : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
        G.playerCost τ_ab i - G.playerCost σ_fr i at hex
      linarith
    have hpc_ab_upper :
        G.playerCost τ_ab i ≤ G.walkEdgeCost (Q_step j₁) + G.playerCost σ_fr q₀ := by
      have hsub_ab :
          G.pathEdgeFinset (τ_ab i) ⊆
            (Q_step j₁).edges.toFinset ∪ G.pathEdgeFinset (σ_fr q₀) := by
        intro e he
        dsimp only [τ_ab] at he
        rw [Function.update_self] at he
        have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
        rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
        rcases hsub with hQ | hq₀
        · exact mem_union_left _ (List.mem_toFinset.mpr hQ)
        · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q₀) e).mpr hq₀)
      have hpoint_ab :
          ∀ e ∈ G.pathEdgeFinset (τ_ab i),
            G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
              (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then
                  G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) := by
        intro e he
        have hl_ab_pos : 0 < G.edgeLoad τ_ab e := G.edgeLoad_pos_of_mem he
        by_cases heq₀ : e ∈ G.pathEdgeFinset (σ_fr q₀)
        · have hl_ge : G.edgeLoad σ_fr e ≤ G.edgeLoad τ_ab e := by
            apply card_le_card
            intro p hp
            rw [mem_filter] at hp ⊢
            refine ⟨mem_univ p, ?_⟩
            by_cases hpi : p = i
            · rwa [hpi]
            · dsimp only [τ_ab]; rw [Function.update_of_ne hpi]; exact hp.2
          have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ_fr e : ℝ) :=
            Nat.cast_pos.mpr (card_pos.mpr ⟨q₀, mem_filter.mpr ⟨mem_univ q₀, heq₀⟩⟩)
          have hdiv_le :
              G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
            div_le_div_of_nonneg_left (G.cost_nonneg e) hl_σ_pos (by exact_mod_cast hl_ge)
          have hQ_nn : 0 ≤ (if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) := by
            split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
          simp only [heq₀, ↓reduceIte]
          linarith
        · have heQ : e ∈ (Q_step j₁).edges.toFinset :=
            (mem_union.mp (hsub_ab he)).resolve_right heq₀
          have hdiv1 : G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e := by
            have h1r : (1 : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ab_pos
            calc G.cost e / (G.edgeLoad τ_ab e : ℝ)
                ≤ G.cost e / 1 :=
                  div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
              _ = G.cost e := div_one _
          simp only [heQ, heq₀, ↓reduceIte, add_zero]
          exact hdiv1
      unfold ShapleyNetworkGame.playerCost
      calc (∑ e ∈ G.pathEdgeFinset (τ_ab i), G.cost e / (G.edgeLoad τ_ab e : ℝ))
          ≤ ∑ e ∈ G.pathEdgeFinset (τ_ab i),
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum hpoint_ab
        _ ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ (Q_step j₁).edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q₀) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
              (fun e _ _ ↦ by
                apply add_nonneg
                · split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
                · split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl])
        _ = G.walkEdgeCost (Q_step j₁) +
              ∑ e ∈ G.pathEdgeFinset (σ_fr q₀), G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            rw [sum_add_distrib]
            congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_sps (Q_step j₁))]
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ_fr q₀))]
    have hQj₁_le : G.walkEdgeCost (Q_step j₁) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
      have hj₁_lt_m : j₁ < m := by omega
      have h1 := hQ_cost j₁ hj₁_lt_m
      by_cases hpos_j₁ : 0 < c_step j₁
      · have href_j₁ : j₁ ∈ Ico j₁ (j₁ + K) ∩ Ref :=
          mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩,
            mem_filter.mpr ⟨mem_range.mpr hj₁_lt_m, hpos_j₁⟩⟩
        have hcls_j₁ : cls j₁ + 2 ≤ α := hval.2.1 j₁ href_j₁
        have hone_j₁ : 1 ≤ c_step j₁ := hc_one j₁ hj₁_lt_m hpos_j₁
        have hlt_pow : c_step j₁ < (256 : ℝ) ^ (cls j₁ + 1) := (dyadicClass256_spec hone_j₁).2
        have hpow_le : (256 : ℝ) ^ (cls j₁ + 1) ≤ (256 : ℝ) ^ (α - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          have hα1 : α = (α - 1) + 1 := by omega
          conv_rhs => rw [hα1, pow_succ]
          ring
        linarith
      · have hc0 : c_step j₁ ≤ 0 := le_of_not_gt hpos_j₁
        have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
        linarith
    have hhom_qt :
        ∀ t ∈ range K,
          G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
      intro t ht
      have ht_lt : t < K := mem_range.mp ht
      have hval_t : IsValidHarmonicRange Ref cls α (j₁ + 1) ((j₁ + 1) + t) :=
        isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ t) (by omega) hval
      have hne_fr : ∀ x ≤ ((j₁ + 1) + t) - (j₁ + 1), a (((j₁ + 1) + x) % n) ≠ i := by
        intro x hx
        have hxK : x < K := by omega
        have heq_qx : a (((j₁ + 1) + x) % n) = q x := by
          dsimp only [q]; congr 2; omega
        rw [heq_qx]
        exact hq_ne_i x hxK
      have habs_t :=
        G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le hmulticast hcard hmin_fr
          a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
          (j_L := j₁ + 1) (j_R := (j₁ + 1) + t) (by omega) (by omega) hne_fr hval_t
      have hq_t_eq : a (((j₁ + 1) + t) % n) = q t := by
        dsimp only [q]; congr 2; omega
      change |G.playerCost σ_fr q₀ - G.playerCost σ_fr (a (((j₁ + 1) + t) % n))| ≤
        (256 : ℝ) ^ α / 32 at habs_t
      rw [hq_t_eq] at habs_t
      linarith [(abs_le.mp habs_t).2]
    let Q_conn : ∀ h : ℕ,
        G.graph.Walk (G.tourChainVertex i q (h + 1)) (G.tourChainVertex i q h)
      | 0 => (Q_step j₁).reverse
      | h' + 1 => (Q_step (j₁ + (h' + 1))).reverse
    have hQ_conn_edges :
        ∀ h < K, (Q_conn h).edges.toFinset = (Q_step (j₁ + h)).edges.toFinset := by
      intro h _
      have hrev_fs : ∀ {x y : V} (P : G.graph.Walk x y),
          P.reverse.edges.toFinset = P.edges.toFinset := by
        intro x y P; ext e; simp [Walk.edges_reverse]
      cases h with
      | zero => exact hrev_fs (Q_step j₁)
      | succ h' => exact hrev_fs (Q_step (j₁ + (h' + 1)))
    have hQ_conn_cost :
        ∀ h < K, G.walkEdgeCost (Q_conn h) = G.walkEdgeCost (Q_step (j₁ + h)) := by
      intro h hh; unfold walkEdgeCost; rw [hQ_conn_edges h hh]
    have hQ_conn_base :
        ∀ h < K, ∀ e ∈ (Q_conn h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
      intro h hh e he
      have hmem : e ∈ (Q_step (j₁ + h)).edges :=
        List.mem_toFinset.mp ((hQ_conn_edges h hh) ▸ List.mem_toFinset.mpr he)
      exact Or.inr (hQ_base (j₁ + h) (by omega) e hmem)
    intro w_br P_br_pre E_br_suf D P_in hD_pos hD_disj hi_not_D hbr_pre_sub hbr_pre_pay
      hqt_decomp hin_sub hsuf_sub hin_disj
    let M : ℕ := ∑ t ∈ range K, (D t).card
    have hK_le_M : K ≤ M := by
      calc K = ∑ _t ∈ range K, 1 := by simp
        _ ≤ ∑ t ∈ range K, (D t).card := sum_le_sum fun t ht ↦ hD_pos t (mem_range.mp ht)
    have hM25 : 25 ≤ M := hK25.trans hK_le_M
    have hdst_D : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i :=
      fun _ _ p _ ↦ (hmulticast p).trans (hmulticast i).symm
    let τ_abs :=
      G.steinerBranchTourChainAbsorbProfile σ_fr W_pre W_mid P_suf K q w_br P_br_pre
        Q_conn D hdst_D P_in
    have hconf_abs : G.EoptConfined E_base σ_fr τ_abs :=
      G.eoptConfined_steinerBranchTourChainAbsorbProfile E_base σ_fr W_pre W_mid P_suf K q w_br
        P_br_pre Q_conn D hdst_D P_in hWpre_fr hWmid_fr hPsuf_fr hin_sub hbr_pre_sub hQ_conn_base
    have hτ_abs_supp :
        ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
          e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i) := by
      intro p e he
      rcases hconf_abs p e he with ⟨q', hq'⟩ | hbase_e
      · by_cases hq'i : q' = i
        · subst hq'i; rw [hbc_fr.1] at hq'; exact Or.inr hq'
        · exact Or.inl (hother_base q' hq'i e hq')
      · exact Or.inl hbase_e
    have hτ_abs_zero :
        ∀ e : Sym2 V,
          (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
          (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
            e ∉ (P_in t ht p hp).edges.toFinset) →
          (∀ t < K, e ∉ (P_br_pre t).edges.toFinset) →
          (∀ h < K, e ∉ (Q_step (j₁ + h)).edges.toFinset) →
          e ∉ W_pre.edges.toFinset →
          e ∉ W_mid.edges.toFinset →
          e ∉ P_suf.edges.toFinset →
          G.edgeLoad τ_abs e = 0 := by
      intro e hexcl hnot_in hnot_br_pre hnot_Qstep hnot_pre hnot_mid hnot_suf
      refine G.steinerBranchTourChainAbsorb_edgeLoad_eq_zero σ_fr W_pre W_mid P_suf K q w_br
        P_br_pre Q_conn D hdst_D P_in hexcl hnot_in hnot_br_pre ?_ hnot_pre hnot_mid hnot_suf
      intro h hh
      rw [hQ_conn_edges h hh]
      exact hnot_Qstep h hh
    have habs :=
      G.rosenthalPotential_steinerBranchSharedPayAbsorb_sub_le σ_fr W_pre W_mid P_suf K q w_br
        P_br_pre E_br_suf Q_conn D hdst_D P_in hD_disj hi_not_D hWmid_fr hPsuf_fr hbr_pre_sub
        hqt_decomp hin_sub hsuf_sub hin_disj
    have hconn_total :
        (∑ h ∈ range K,
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) ≤
          (M : ℝ) * ((256 : ℝ) ^ α / 32) :=
      sharedPayBall_connector_cost_le_sps m c_step hc_nn hc_one hjK hval D hD_pos
        (fun h ↦ G.walkEdgeCost (Q_conn h))
        (fun h _ ↦ G.walkEdgeCost_nonneg _)
        (fun h hh ↦ (hQ_conn_cost h hh).le.trans (hQ_cost (j₁ + h) (by omega)))
    have hbr_total :
        (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) ≤
          (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
      have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
        Nat.cast_sum (range K) (fun t ↦ (D t).card)
      calc (∑ t ∈ range K,
              (2 * ((D t).card : ℝ)) *
                (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)))
          ≤ ∑ t ∈ range K,
              (2 * ((D t).card : ℝ)) * ((1 / 32 : ℝ) * G.walkEdgeCost W_mid) := by
            refine sum_le_sum fun t ht ↦ ?_
            exact mul_le_mul_of_nonneg_left (hbr_pre_pay t (mem_range.mp ht))
              (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
            have h1 :
                (∑ t ∈ range K, (2 * ((D t).card : ℝ)) * ((1 / 32 : ℝ) * G.walkEdgeCost W_mid)) =
                  (∑ t ∈ range K, ((D t).card : ℝ)) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
              rw [sum_mul]
              refine sum_congr rfl fun t _ ↦ by ring
            rw [h1, hM_cast]
    let S_pay : ℝ := ∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)
    have hpc_i_ge : G.walkEdgeCost W_mid + S_pay ≤ G.playerCost σ_fr i := by
      unfold ShapleyNetworkGame.playerCost
      have hunion_sub : W_mid.edges.toFinset ∪ P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) :=
        union_subset hWmid_fr hPsuf_fr
      have hle :=
        sum_le_sum_of_subset_of_nonneg
          (f := fun e ↦ G.cost e / (G.edgeLoad σ_fr e : ℝ))
          hunion_sub
          (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      rw [sum_union hdisj_mid_suf] at hle
      have hmid_eq :
          (∑ e ∈ W_mid.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) =
            G.walkEdgeCost W_mid := by
        unfold ShapleyNetworkGame.walkEdgeCost
        refine sum_congr rfl fun e he ↦ ?_
        rw [hload1_fr e he, Nat.cast_one, div_one]
      rwa [hmid_eq] at hle
    have hcore_le :
        (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t))) ≤
          (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
      have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
        Nat.cast_sum (range K) (fun t ↦ (D t).card)
      calc (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t)))
          ≤ ∑ t ∈ range K,
              ((D t).card : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            refine sum_le_sum fun t ht ↦ ?_
            exact mul_le_mul_of_nonneg_left (by linarith [hhom_qt t ht, hpc_i_ge])
              (Nat.cast_nonneg _)
        _ = (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
            rw [← sum_mul, ← hM_cast]
    have hM_amort := arbitrary_k_ge_25_bridge_amortization hM25
    have hmid_pos : 0 < G.walkEdgeCost W_mid :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hmid_cls
    have hpre_term :
        harmonicSum M * G.walkEdgeCost W_pre + (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid <
          (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by
      have h1 : harmonicSum M * G.walkEdgeCost W_pre ≤
          harmonicSum M * (2 * G.walkEdgeCost W_mid) :=
        mul_le_mul_of_nonneg_left hpre_le (harmonicSum_nonneg M)
      have h2 :
          (2 * harmonicSum M + (harmonicSum (M + 1) - 1)) * G.walkEdgeCost W_mid <
            ((M : ℝ) * (21 / 50 : ℝ)) * G.walkEdgeCost W_mid :=
        mul_lt_mul_of_pos_right hM_amort hmid_pos
      linarith
    have hdrop_act :
        G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
          -(3 / 8 : ℝ) * (M : ℝ) * G.walkEdgeCost W_mid := by
      have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hprod_pos : 0 < (M : ℝ) * G.walkEdgeCost W_mid := mul_pos hMr_pos hmid_pos
      have hpow_mul :
          (M : ℝ) * (256 : ℝ) ^ α ≤ (M : ℝ) * G.walkEdgeCost W_mid :=
        mul_le_mul_of_nonneg_left hmid_cls (le_of_lt hMr_pos)
      have hcomb :
          (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) +
            (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) +
            (M : ℝ) * ((256 : ℝ) ^ α / 32) +
            (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) =
          -(414 / 800 : ℝ) * ((M : ℝ) * G.walkEdgeCost W_mid) +
            (17 / 256 : ℝ) * ((M : ℝ) * (256 : ℝ) ^ α) := by ring
      have hrhs_eq :
          -(3 / 8 : ℝ) * (M : ℝ) * G.walkEdgeCost W_mid =
            -(3 / 8 : ℝ) * ((M : ℝ) * G.walkEdgeCost W_mid) := by ring
      change G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr ≤
        (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t))) +
          (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) +
          (∑ h ∈ range K,
            harmonicSum (∑ t ∈ Ico h K, (D t).card) * G.walkEdgeCost (Q_conn h)) +
          harmonicSum M * G.walkEdgeCost W_pre +
          (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid at habs
      linarith
    exact ⟨τ_abs, hτ_abs_supp, hτ_abs_zero, hdrop_act⟩

end ScheduledSharedPaySteinerAbsorption


/-! ## 3. Intermediate `IsEoptLocalMin` Super-Edge Arborescences & Coalesced-Spine Disjointness -/

section IntermediateArborescenceAndSpineDisjointness

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma walk_mapLe_edges_sps {H : SimpleGraph V} (hH : H ≤ G.graph) {u v : V}
    (w : H.Walk u v) :
    (w.mapLe hH).edges = w.edges := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [Walk.mapLe, Walk.map, Walk.edges_cons]
    exact congrArg _ ih

private lemma walk_mapLe_support_sps {H : SimpleGraph V} (hH : H ≤ G.graph) {u v : V}
    (w : H.Walk u v) :
    (w.mapLe hH).support = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [Walk.mapLe, Walk.map, Walk.support_cons]
    exact congrArg _ ih

omit [Fintype V] in
private lemma walk_cons_inj_sps {H : SimpleGraph V} {x v y : V}
    (hadj : H.Adj x v) {r₁ r₂ : H.Walk v y}
    (h : Walk.cons hadj r₁ = Walk.cons hadj r₂) : r₁ = r₂ := by
  let proj : H.Walk x y → H.Walk v y := fun w ↦
    match w with
    | Walk.nil => r₁
    | @Walk.cons _ _ _ v' _ _ r =>
      if hv : v' = v then hv ▸ r else r₁
  have hp := congrArg proj h
  dsimp only [proj] at hp
  simpa using hp

omit [Fintype V] in
private lemma walk_append_left_cancel_sps {H : SimpleGraph V} {a b c : V}
    (w₀ : H.Walk a b) {w₁ w₂ : H.Walk b c}
    (h : w₀.append w₁ = w₀.append w₂) : w₁ = w₂ := by
  induction w₀ with
  | nil => exact h
  | cons hadj _ ih =>
    dsimp only [Walk.append] at h
    exact ih (walk_cons_inj_sps hadj h)

omit [Fintype V] [DecidableEq V] in
private lemma walk_mem_support_append_sps {H : SimpleGraph V} {a b c : V}
    (w₁ : H.Walk a b) (w₂ : H.Walk b c) (x : V) :
    x ∈ (w₁.append w₂).support ↔ x ∈ w₁.support ∨ x ∈ w₂.support := by
  induction w₁ with
  | nil =>
    dsimp only [Walk.append, Walk.support_nil]
    simp only [List.mem_singleton]
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact Walk.start_mem_support w₂
      · exact hx
  | cons _ _ ih =>
    dsimp only [Walk.append, Walk.support_cons]
    simp only [List.mem_cons, ih, or_assoc]

private lemma castDstWalk_support_sps {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) :
    (G.castDstWalk hyz w).support = w.support := by
  subst hyz; rfl

private lemma castDstWalk_length_sps {x y z : V} (hyz : y = z) (w : G.graph.Walk x y) :
    (G.castDstWalk hyz w).length = w.length := by
  subst hyz; rfl

private lemma castDstWalk_trans_sps {x y z t : V} (hyz : y = z) (hzt : z = t)
    (w : G.graph.Walk x y) :
    G.castDstWalk hzt (G.castDstWalk hyz w) = G.castDstWalk (hyz.trans hzt) w := by
  subst hyz; subst hzt; rfl

private lemma castDstWalk_cons_sps {u v y z : V} (hadj : G.graph.Adj u v) (hyz : y = z)
    (w : G.graph.Walk v y) :
    G.castDstWalk hyz (Walk.cons hadj w) = Walk.cons hadj (G.castDstWalk hyz w) := by
  subst hyz; rfl

private lemma castDstWalk_inj_sps {x y z : V} (hyz : y = z) {w₁ w₂ : G.graph.Walk x y}
    (h : G.castDstWalk hyz w₁ = G.castDstWalk hyz w₂) : w₁ = w₂ := by
  subst hyz; exact h

private lemma castDstWalk_isPath_sps {x y z : V} (hyz : y = z) {w : G.graph.Walk x y}
    (hp : w.IsPath) : (G.castDstWalk hyz w).IsPath := by
  subst hyz; exact hp

private lemma walkEdgeCost_append_le_sps {u v z : V}
    (w₁ : G.graph.Walk u v) (w₂ : G.graph.Walk v z) :
    G.walkEdgeCost (w₁.append w₂) ≤ G.walkEdgeCost w₁ + G.walkEdgeCost w₂ := by
  unfold ShapleyNetworkGame.walkEdgeCost
  have hsub : (w₁.append w₂).edges.toFinset ⊆ w₁.edges.toFinset ∪ w₂.edges.toFinset := by
    intro e he
    rw [Walk.edges_append, List.toFinset_append] at he
    exact he
  calc (∑ e ∈ (w₁.append w₂).edges.toFinset, G.cost e)
      ≤ ∑ e ∈ w₁.edges.toFinset ∪ w₂.edges.toFinset, G.cost e :=
        sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ G.cost_nonneg e
    _ ≤ (∑ e ∈ w₁.edges.toFinset, G.cost e) + (∑ e ∈ w₂.edges.toFinset, G.cost e) := by
        have heq_u :
            w₁.edges.toFinset ∪ w₂.edges.toFinset =
              w₁.edges.toFinset ∪ (w₂.edges.toFinset \ w₁.edges.toFinset) := by
          ext e; by_cases h : e ∈ w₁.edges.toFinset <;> simp [h]
        have hdisj_u : Disjoint w₁.edges.toFinset (w₂.edges.toFinset \ w₁.edges.toFinset) := by
          rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_sdiff.mp h2).2 h1
        rw [heq_u, sum_union hdisj_u]
        have hsdiff :
            (∑ e ∈ w₂.edges.toFinset \ w₁.edges.toFinset, G.cost e) ≤
              ∑ e ∈ w₂.edges.toFinset, G.cost e :=
          sum_le_sum_of_subset_of_nonneg (fun e he ↦ (mem_sdiff.mp he).1)
            (fun e _ _ ↦ G.cost_nonneg e)
        linarith

private lemma walk_mapLe_append_sps {H : SimpleGraph V} (hH : H ≤ G.graph) {u v z : V}
    (w₁ : H.Walk u v) (w₂ : H.Walk v z) :
    (w₁.append w₂).mapLe hH = (w₁.mapLe hH).append (w₂.mapLe hH) := by
  induction w₁ with
  | nil => rfl
  | cons hadj rest ih =>
    change Walk.cons (hH hadj) ((rest.append w₂).mapLe hH) =
      Walk.cons (hH hadj) ((rest.mapLe hH).append (w₂.mapLe hH))
    exact congrArg _ (ih w₂)

private lemma walk_mapLe_takeUntil_sps {H : SimpleGraph V} (hH : H ≤ G.graph) {a b : V}
    (p : H.Path a b) {u : V} (hu : u ∈ p.1.support)
    (hu' : u ∈ (p.1.mapLe hH).support) :
    (p.1.takeUntil u hu).mapLe hH = (p.1.mapLe hH).takeUntil u hu' := by
  have hpath_map : (p.1.mapLe hH).IsPath := p.2.mapLe hH
  have hspec := Walk.take_spec p.1 hu
  have hmap_spec := congrArg (Walk.mapLe hH) hspec
  rw [G.walk_mapLe_append_sps hH] at hmap_spec
  exact (takeUntil_eq_left_of_isPath_append ((p.1.takeUntil u hu).mapLe hH)
    ((p.1.dropUntil u hu).mapLe hH) hpath_map hmap_spec.symm hu').symm

private lemma walk_mapLe_dropUntil_sps {H : SimpleGraph V} (hH : H ≤ G.graph) {a b : V}
    (p : H.Path a b) {u : V} (hu : u ∈ p.1.support)
    (hu' : u ∈ (p.1.mapLe hH).support) :
    (p.1.dropUntil u hu).mapLe hH = (p.1.mapLe hH).dropUntil u hu' := by
  have htake := G.walk_mapLe_takeUntil_sps hH p hu hu'
  have h1 := congrArg (Walk.mapLe hH) (Walk.take_spec p.1 hu)
  rw [G.walk_mapLe_append_sps hH, htake] at h1
  have h2 := Walk.take_spec (p.1.mapLe hH) hu'
  exact walk_append_left_cancel_sps ((p.1.mapLe hH).takeUntil u hu') (h1.trans h2.symm)

/-- **Exact Suffix Coincidence at Shared Active Vertices of `IsEoptLocalMin` States**:
In any strictly positive-cost multicast game (`∀ e ∈ G.graph.edgeSet, 0 < G.cost e`, `∀ i, G.dst i = r`),
at *every* `IsEoptLocalMin E_opt σ`, any two players `i, j` visiting a common vertex `u` follow the
**exact same walk** `(σ i).1.dropUntil u hui = (σ j).1.dropUntil u huj` from `u` to `r`. -/
theorem isEoptLocalMin_posCost_dropUntil_eq
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    {i j : Player} {u : V}
    (hui : u ∈ (σ i).1.support) (huj : u ∈ (σ j).1.support) :
    (σ i).1.dropUntil u hui =
      G.castDstWalk ((hmulticast j).trans (hmulticast i).symm) ((σ j).1.dropUntil u huj) := by
  have hnil_of_end :
      ∀ {p : Player} (hp : r ∈ (σ p).1.support),
        G.castDstWalk (hmulticast p) ((σ p).1.dropUntil r hp) = Walk.nil := by
    intro p hp
    have hpath : (G.castDstWalk (hmulticast p) ((σ p).1.dropUntil r hp)).IsPath :=
      G.castDstWalk_isPath_sps (hmulticast p) ((σ p).2.dropUntil hp)
    cases hw : G.castDstWalk (hmulticast p) ((σ p).1.dropUntil r hp) with
    | nil => rfl
    | cons hadj rest =>
      rw [hw, Walk.cons_isPath_iff] at hpath
      exact False.elim (hpath.2 (Walk.end_mem_support rest))
  suffices haux :
      ∀ (k : ℕ) {u₀ : V} (hi₀ : u₀ ∈ (σ i).1.support) (hj₀ : u₀ ∈ (σ j).1.support),
        ((σ i).1.dropUntil u₀ hi₀).length ≤ k →
        (σ i).1.dropUntil u₀ hi₀ =
          G.castDstWalk ((hmulticast j).trans (hmulticast i).symm)
            ((σ j).1.dropUntil u₀ hj₀) from
    haux _ hui huj le_rfl
  intro k
  induction k with
  | zero =>
    intro u₀ hi₀ hj₀ hlen0
    have hur : r = u₀ := by
      by_contra hne
      obtain ⟨v, ⟨_, _, _, _, hstep⟩, _⟩ :=
        G.isEoptLocalMin_posCost_unique_next hpos hmulticast hmin ⟨i, hi₀⟩ (Ne.symm hne)
      obtain ⟨hvi, hadj, hdrop⟩ := hstep i hi₀
      rw [hdrop, Walk.length_cons] at hlen0
      omega
    subst hur
    apply G.castDstWalk_inj_sps (hmulticast i)
    rw [hnil_of_end hi₀,
        G.castDstWalk_trans_sps ((hmulticast j).trans (hmulticast i).symm) (hmulticast i),
        show ((hmulticast j).trans (hmulticast i).symm).trans (hmulticast i) = hmulticast j from
          Subsingleton.elim _ _,
        hnil_of_end hj₀]
  | succ m ih =>
    intro u₀ hi₀ hj₀ hlen
    by_cases hur : r = u₀
    · subst hur
      refine ih hi₀ hj₀ ?_
      have hlen0 : ((σ i).1.dropUntil r hi₀).length = 0 := by
        rw [← G.castDstWalk_length_sps (hmulticast i) ((σ i).1.dropUntil r hi₀),
            hnil_of_end hi₀]
        rfl
      omega
    · obtain ⟨v, ⟨_, _, _, _, hstep⟩, _⟩ :=
        G.isEoptLocalMin_posCost_unique_next hpos hmulticast hmin ⟨i, hi₀⟩ (Ne.symm hur)
      obtain ⟨hvi, hadj_i, hdrop_i⟩ := hstep i hi₀
      obtain ⟨hvj, hadj_j, hdrop_j⟩ := hstep j hj₀
      have hlen_v : ((σ i).1.dropUntil v hvi).length ≤ m := by
        rw [hdrop_i, Walk.length_cons] at hlen
        omega
      have heq_v := ih hvi hvj hlen_v
      rw [hdrop_i, hdrop_j,
          G.castDstWalk_cons_sps hadj_j ((hmulticast j).trans (hmulticast i).symm),
          heq_v]

/-- **Intermediate `IsEoptLocalMin` Enriched Degree-`2` Super-Edge Arborescence Theorem**:
Lifts `exists_multicast_posCost_enriched_superEdge_forest` from final pure Nash equilibria to
*every* intermediate `IsEoptLocalMin E_opt σ` state of a strictly positive-cost multicast game. -/
theorem exists_isEoptLocalMin_posCost_enriched_superEdge_forest
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    (r : V) (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ) :
    ∃ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
      (W : ∀ u : V, G.graph.Walk u (parent u)),
      (∀ u : V, 0 ≤ d_tree u) ∧
      (∀ i : Player, d_tree (G.src i) = 0) ∧
      (∀ u ∈ B, d_tree (parent u) ≤ d_tree u + G.walkCost (W u)) ∧
      (∀ e ∈ G.graph.edgeFinset, 0 < G.edgeLoad σ e → ∃ u ∈ B, e ∈ (W u).edges.toFinset) ∧
      (∀ v ∈ B, (∀ i : Player, G.src i ≠ v) → 2 ≤ (B.filter fun u ↦ parent u = v).card) ∧
      (∀ u ∈ B, (W u).IsPath ∧ ∃ e ∈ G.graph.edgeFinset, e ∈ (W u).edges.toFinset) ∧
      (∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) ∧
      (∀ u ∈ B, ∀ e ∈ (W u).edges,
        G.edgeLoad σ e = (univ.filter fun i : Player ↦ u ∈ (σ i).1.support).card) ∧
      (∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
        ∃ hpi : parent u ∈ (σ i).1.support,
          (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi)) ∧
      (∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B) ∧
      (∀ u ∈ B, ∃ (i : Player) (hu : u ∈ (σ i).1.support),
        d_tree u = G.walkCost (((σ i).1).takeUntil u hu)) := by
  let H := G.eoptActiveSubgraph E_opt σ
  let hH : H ≤ G.graph := G.eoptActiveSubgraph_le E_opt σ
  let hreach := G.eoptActiveSubgraph_reachable E_opt σ
  let G_H := G.restrictGame H hreach
  let hσ_H : ∀ i : Player, ∀ e ∈ (σ i).1.edges, e ∈ H.edgeSet :=
    fun i _ he ↦ G.mem_eoptActiveSubgraph_of_mem_profile E_opt σ i he
  let σ_H : G_H.Profile := G.restrictProfile H hreach σ hσ_H
  have hnash_H : G_H.IsPureNash σ_H := G.isPureNash_restrictProfile_eoptActiveSubgraph hmin
  have hpos_H : ∀ e ∈ G_H.graph.edgeSet, 0 < G_H.cost e :=
    fun e he ↦ hpos e (SimpleGraph.edgeSet_mono hH he)
  have hlift_σ : G.liftProfile hH hreach σ_H = σ :=
    G.liftProfile_restrictProfile hH hreach σ hσ_H
  have hload_eq : ∀ e : Sym2 V, G_H.edgeLoad σ_H e = G.edgeLoad σ e := by
    intro e
    have h := G.edgeLoad_liftProfile hH hreach σ_H e
    rw [hlift_σ] at h
    exact h.symm
  have hsupp_eq : ∀ i : Player, (σ_H i).1.support = (σ i).1.support := by
    intro i
    have hmap : ((σ_H i).1.mapLe hH) = (σ i).1 :=
      congrArg Subtype.val (congrFun hlift_σ i)
    rw [← hmap, G.walk_mapLe_support_sps hH]
  have hwalkCost_map :
      ∀ {x y : V} (w : H.Walk x y), G.walkCost (w.mapLe hH) = G_H.walkCost w := by
    intro x y w
    unfold ShapleyNetworkGame.walkCost
    change ((w.mapLe hH).edges.map G.cost).sum = (w.edges.map G.cost).sum
    rw [G.walk_mapLe_edges_sps hH]
  obtain ⟨d_tree, B, parent, W_H, hd_nn, hd_src, hd_step, hpart_H, hdeg2,
      hpath_H, hdisj_H, hload_H, hdrop_H, hint_H, hwit_H⟩ :=
    G_H.exists_multicast_posCost_enriched_superEdge_forest hpos_H r hmulticast hnash_H
  let W : ∀ u : V, G.graph.Walk u (parent u) := fun u ↦ (W_H u).mapLe hH
  refine ⟨d_tree, B, parent, W, hd_nn, hd_src, ?_, ?_, hdeg2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    dsimp only [W]
    rw [hwalkCost_map]
    exact hd_step u hu
  · intro e _ hload_pos
    have hload_H_pos : 0 < G_H.edgeLoad σ_H e := by rwa [hload_eq]
    obtain ⟨i₀, hi₀⟩ := card_pos.mp hload_H_pos
    have he_H : e ∈ G_H.graph.edgeFinset :=
      G_H.pathEdgeFinset_subset_edgeFinset (σ_H i₀) (mem_filter.mp hi₀).2
    obtain ⟨u, huB, he_Wu⟩ := hpart_H e he_H hload_H_pos
    refine ⟨u, huB, ?_⟩
    dsimp only [W]
    rwa [G.walk_mapLe_edges_sps hH]
  · intro u hu
    obtain ⟨hp_u, e, _, he_u⟩ := hpath_H u hu
    dsimp only [W]
    refine ⟨hp_u.mapLe hH, e, ?_, ?_⟩
    · have hsub_e : e ∈ ((W_H u).mapLe hH).edges := by
        rw [G.walk_mapLe_edges_sps hH]
        exact List.mem_toFinset.mp he_u
      exact G.graph.mem_edgeFinset.mpr (((W_H u).mapLe hH).edges_subset_edgeSet hsub_e)
    · rwa [G.walk_mapLe_edges_sps hH]
  · intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [W]
    rw [G.walk_mapLe_edges_sps hH, G.walk_mapLe_edges_sps hH]
    exact hdisj_H u₁ hu₁ u₂ hu₂ hne
  · intro u hu e he
    dsimp only [W] at he
    rw [G.walk_mapLe_edges_sps hH] at he
    rw [← hload_eq e, hload_H u hu e he]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, hsupp_eq]
  · intro u hu i hui
    have hui_H : u ∈ (σ_H i).1.support := by rwa [hsupp_eq]
    obtain ⟨hpi_H, hdrop_eq_H⟩ := hdrop_H u hu i hui_H
    have hpi : parent u ∈ (σ i).1.support := by rwa [← hsupp_eq]
    refine ⟨hpi, ?_⟩
    have hmap_i : (σ_H i).1.mapLe hH = (σ i).1 :=
      congrArg Subtype.val (congrFun hlift_σ i)
    have hui_map : u ∈ ((σ_H i).1.mapLe hH).support := by rwa [hmap_i]
    have hpi_map : parent u ∈ ((σ_H i).1.mapLe hH).support := by rwa [hmap_i]
    have hd1 := G.walk_mapLe_dropUntil_sps hH (σ_H i) hui_H hui_map
    have hd2 := G.walk_mapLe_dropUntil_sps hH (σ_H i) hpi_H hpi_map
    have hcongr := congrArg (Walk.mapLe hH) hdrop_eq_H
    rw [G.walk_mapLe_append_sps hH, hd1, hd2] at hcongr
    simpa only [W, hmap_i] using hcongr
  · intro u hu v hv
    dsimp only [W] at hv
    rw [G.walk_mapLe_support_sps hH] at hv
    exact hint_H u hu v hv
  · intro u hu
    obtain ⟨i, hui_H, hdt⟩ := hwit_H u hu
    have hui : u ∈ (σ i).1.support := by rwa [← hsupp_eq]
    refine ⟨i, hui, ?_⟩
    have hmap_i : (σ_H i).1.mapLe hH = (σ i).1 :=
      congrArg Subtype.val (congrFun hlift_σ i)
    have hui_map : u ∈ ((σ_H i).1.mapLe hH).support := by rwa [hmap_i]
    have ht1 := G.walk_mapLe_takeUntil_sps hH (σ_H i) hui_H hui_map
    rw [hdt, ← hwalkCost_map, ht1]
    congr 2

/-- In any uniform-load factorizing super-edge `(W u)` (`u ∈ B`), a player `p` traverses an edge
`e ∈ (W u).edges` if and only if `p` visits `u`. -/
lemma mem_pathEdgeFinset_iff_mem_support_of_superEdge
    (σ : G.Profile) {u : V} {parent_u : V} (Wu : G.graph.Walk u parent_u)
    (hload : ∀ e ∈ Wu.edges,
      G.edgeLoad σ e = (univ.filter fun i : Player ↦ u ∈ (σ i).1.support).card)
    (hdrop : ∀ (i : Player) (hui : u ∈ (σ i).1.support),
      ∃ hpi : parent_u ∈ (σ i).1.support,
        (σ i).1.dropUntil u hui = Wu.append ((σ i).1.dropUntil parent_u hpi))
    {e : Sym2 V} (he : e ∈ Wu.edges) (p : Player) :
    e ∈ G.pathEdgeFinset (σ p) ↔ u ∈ (σ p).1.support := by
  have hrev : ∀ q : Player, u ∈ (σ q).1.support → e ∈ G.pathEdgeFinset (σ q) := by
    intro q huq
    obtain ⟨hpq, hdq⟩ := hdrop q huq
    have hmem_drop : e ∈ ((σ q).1.dropUntil u huq).edges := by
      rw [hdq, Walk.edges_append]
      exact List.mem_append_left _ he
    have hspec := Walk.take_spec (σ q).1 huq
    refine (G.mem_pathEdgeFinset (σ q) e).mpr ?_
    rw [← hspec, Walk.edges_append]
    exact List.mem_append_right _ hmem_drop
  let S_u := univ.filter fun q : Player ↦ u ∈ (σ q).1.support
  let S_e := univ.filter fun q : Player ↦ e ∈ G.pathEdgeFinset (σ q)
  have hsub : S_u ⊆ S_e := by
    intro q hq
    exact mem_filter.mpr ⟨mem_univ q, hrev q (mem_filter.mp hq).2⟩
  have hcard_eq : S_e.card ≤ S_u.card := by
    have hl : S_e.card = S_u.card := hload e he
    omega
  have heq : S_u = S_e := eq_of_subset_of_card_le hsub hcard_eq
  constructor
  · intro hep
    have hp_Se : p ∈ S_e := mem_filter.mpr ⟨mem_univ p, hep⟩
    rw [← heq] at hp_Se
    exact (mem_filter.mp hp_Se).2
  · exact hrev p

/-- Directional helper for `disjoint_superEdge_visitors_of_eopt_shortcut_min`: if `p₀` visits `u₁`
and `u₂` lies in `((σ p₀).1.dropUntil u₁ hu₁_0).support`, then an `E_opt`-safe connector between
prefixes of `u₁` and `u₂` costing strictly less than `walkCost (W u₁)` contradicts
`IsEoptLocalMin E_opt σ`. -/
private lemma false_of_upstream_superEdge_shortcut_lt
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (B : Finset V) (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hW_path : ∀ u ∈ B, (W u).IsPath)
    (hload_unif : ∀ u ∈ B, ∀ e ∈ (W u).edges,
      G.edgeLoad σ e = (univ.filter fun i : Player ↦ u ∈ (σ i).1.support).card)
    (hdrop_eq : ∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
      ∃ hpi : parent u ∈ (σ i).1.support,
        (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi))
    (hW_int : ∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B)
    {u₁ u₂ : V} (hu₁B : u₁ ∈ B) (hu₂B : u₂ ∈ B) (hne : u₁ ≠ u₂)
    {p₀ : Player} (hu₁_0 : u₁ ∈ (σ p₀).1.support)
    (hu₂_drop0 : u₂ ∈ ((σ p₀).1.dropUntil u₁ hu₁_0).support)
    {q₁ q₂ : Player} (hq₁ : u₁ ∈ (σ q₁).1.support) (hq₂ : u₂ ∈ (σ q₂).1.support)
    (Q : G.graph.Walk (G.src q₁) (G.src q₂))
    (hQ_safe : ∀ e ∈ Q.edges, (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt)
    (hshort :
      G.walkEdgeCost (((σ q₁).1).takeUntil u₁ hq₁) + G.walkEdgeCost Q +
        G.walkEdgeCost (((σ q₂).1).takeUntil u₂ hq₂) < G.walkCost (W u₁)) :
    False := by
  let Vis : Finset Player := univ.filter fun p : Player ↦ u₁ ∈ (σ p).1.support
  have hp₀_Vis : p₀ ∈ Vis := mem_filter.mpr ⟨mem_univ p₀, hu₁_0⟩
  have hVis_pos : 0 < Vis.card := card_pos.mpr ⟨p₀, hp₀_Vis⟩
  have hVis_u₁ : ∀ p ∈ Vis, u₁ ∈ (σ p).1.support := fun p hp ↦ (mem_filter.mp hp).2
  have hVis_drop_u₂ :
      ∀ (p : Player) (hp : p ∈ Vis),
        u₂ ∈ ((σ p).1.dropUntil u₁ (hVis_u₁ p hp)).support := by
    intro p hp
    have heq_drop := G.isEoptLocalMin_posCost_dropUntil_eq hpos hmulticast hmin (hVis_u₁ p hp) hu₁_0
    rw [heq_drop, G.castDstWalk_support_sps]
    exact hu₂_drop0
  have hVis_u₂ : ∀ p ∈ Vis, u₂ ∈ (σ p).1.support := by
    intro p hp
    have hsub := Walk.support_dropUntil_subset_support (σ p).1 (hVis_u₁ p hp)
    exact hsub (hVis_drop_u₂ p hp)
  let P_in : ∀ p ∈ Vis, G.graph.Walk (G.src p) u₁ :=
    fun p hp ↦ ((σ p).1).takeUntil u₁ (hVis_u₁ p hp)
  let P_down : ∀ p ∈ Vis, G.graph.Walk u₂ (G.dst p) :=
    fun p hp ↦ ((σ p).1).dropUntil u₂ (hVis_u₂ p hp)
  let P_conn : G.graph.Walk u₁ u₂ :=
    (((σ q₁).1).takeUntil u₁ hq₁).reverse.append (Q.append (((σ q₂).1).takeUntil u₂ hq₂))
  have htake_sub :
      ∀ (q : Player) {x : V} (hx : x ∈ (σ q).1.support),
        (((σ q).1).takeUntil x hx).edges.toFinset ⊆ G.pathEdgeFinset (σ q) := by
    intro q x hx e he
    refine (G.mem_pathEdgeFinset (σ q) e).mpr ?_
    rw [← Walk.take_spec (σ q).1 hx, Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hdrop_sub :
      ∀ (q : Player) {x : V} (hx : x ∈ (σ q).1.support),
        (((σ q).1).dropUntil x hx).edges.toFinset ⊆ G.pathEdgeFinset (σ q) := by
    intro q x hx e he
    refine (G.mem_pathEdgeFinset (σ q) e).mpr ?_
    rw [← Walk.take_spec (σ q).1 hx, Walk.edges_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp he)
  have hin_sub : ∀ p (hp : p ∈ Vis), (P_in p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p) :=
    fun p hp ↦ htake_sub p (hVis_u₁ p hp)
  have hdown_sub : ∀ p (hp : p ∈ Vis), (P_down p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p) :=
    fun p hp ↦ hdrop_sub p (hVis_u₂ p hp)
  have hconn_safe :
      ∀ e ∈ P_conn.edges, (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt := by
    intro e he
    dsimp only [P_conn] at he
    rw [Walk.edges_append, Walk.edges_append, Walk.edges_reverse, List.mem_append,
        List.mem_append, List.mem_reverse] at he
    rcases he with h1 | (h2 | h3)
    · exact Or.inl ⟨q₁, htake_sub q₁ hq₁ (List.mem_toFinset.mpr h1)⟩
    · exact hQ_safe e h2
    · exact Or.inl ⟨q₂, htake_sub q₂ hq₂ (List.mem_toFinset.mpr h3)⟩
  have hWup_iff :
      ∀ e ∈ (W u₁).edges.toFinset, ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) ↔ p ∈ Vis := by
    intro e he p
    have iff_u := G.mem_pathEdgeFinset_iff_mem_support_of_superEdge σ (W u₁)
      (hload_unif u₁ hu₁B) (hdrop_eq u₁ hu₁B) (List.mem_toFinset.mp he) p
    simp only [Vis, mem_filter, mem_univ, true_and, iff_u]
  have hdisj_in :
      ∀ p (hp : p ∈ Vis), Disjoint (W u₁).edges.toFinset (P_in p hp).edges.toFinset := by
    intro p hp
    rw [Finset.disjoint_left]
    intro e heW heIn
    obtain ⟨hpar₁, hfac₁⟩ := hdrop_eq u₁ hu₁B p (hVis_u₁ p hp)
    have hmem_drop : e ∈ ((σ p).1.dropUntil u₁ (hVis_u₁ p hp)).edges := by
      rw [hfac₁, Walk.edges_append]
      exact List.mem_append_left _ (List.mem_toFinset.mp heW)
    have hnodup : (σ p).1.edges.Nodup := (σ p).2.edges_nodup
    rw [← Walk.take_spec (σ p).1 (hVis_u₁ p hp), Walk.edges_append, List.nodup_append] at hnodup
    exact hnodup.2.2 e (List.mem_toFinset.mp heIn) e hmem_drop rfl
  have hdisj_down :
      ∀ p (hp : p ∈ Vis), Disjoint (W u₁).edges.toFinset (P_down p hp).edges.toFinset := by
    intro p hp
    obtain ⟨hpar₁, hfac₁⟩ := hdrop_eq u₁ hu₁B p (hVis_u₁ p hp)
    let w₃ := (σ p).1.dropUntil (parent u₁) hpar₁
    have hu₂_in_drop : u₂ ∈ ((σ p).1.dropUntil u₁ (hVis_u₁ p hp)).support := hVis_drop_u₂ p hp
    rw [hfac₁] at hu₂_in_drop
    have hu₂_w₃ : u₂ ∈ w₃.support := by
      rcases (walk_mem_support_append_sps (W u₁) w₃ u₂).mp hu₂_in_drop with hwW | hw3
      · rcases hW_int u₁ hu₁B u₂ hwW with heq1 | heq2 | hnotB
        · exact False.elim (hne heq1.symm)
        · rw [heq2]; exact Walk.start_mem_support w₃
        · exact False.elim (hnotB hu₂B)
      · exact hw3
    have hfull :
        (σ p).1 =
          (((σ p).1.takeUntil u₁ (hVis_u₁ p hp)).append
            ((W u₁).append (w₃.takeUntil u₂ hu₂_w₃))).append (w₃.dropUntil u₂ hu₂_w₃) := by
      have h1 := (Walk.take_spec (σ p).1 (hVis_u₁ p hp)).symm
      rw [hfac₁] at h1
      change (σ p).1 = ((σ p).1.takeUntil u₁ (hVis_u₁ p hp)).append ((W u₁).append w₃) at h1
      have h3 := (Walk.take_spec w₃ hu₂_w₃).symm
      rw [h3] at h1
      simpa only [Walk.append_assoc] using h1
    have htake_u₂ :=
      takeUntil_eq_left_of_isPath_append
        (((σ p).1.takeUntil u₁ (hVis_u₁ p hp)).append ((W u₁).append (w₃.takeUntil u₂ hu₂_w₃)))
        (w₃.dropUntil u₂ hu₂_w₃) (σ p).2 hfull (hVis_u₂ p hp)
    have hdrop_u₂ : P_down p hp = w₃.dropUntil u₂ hu₂_w₃ := by
      dsimp only [P_down]
      have hspec2 := (Walk.take_spec (σ p).1 (hVis_u₂ p hp)).symm
      rw [htake_u₂] at hspec2
      exact (walk_append_left_cancel_sps _ (hfull.symm.trans hspec2)).symm
    have hnodup : (σ p).1.edges.Nodup := (σ p).2.edges_nodup
    have hfull_w₃ :
        (σ p).1 = ((σ p).1.takeUntil u₁ (hVis_u₁ p hp)).append ((W u₁).append w₃) := by
      have h1 := (Walk.take_spec (σ p).1 (hVis_u₁ p hp)).symm
      rw [hfac₁] at h1
      exact h1
    rw [hfull_w₃, Walk.edges_append, Walk.edges_append, List.nodup_append] at hnodup
    have hnodup_mid := (List.nodup_append.mp hnodup.2.1).2.2
    rw [Finset.disjoint_left]
    intro e heW heDown
    have he_w₃ : e ∈ w₃.edges := by
      have hm : e ∈ (P_down p hp).edges := List.mem_toFinset.mp heDown
      rw [hdrop_u₂] at hm
      rw [← Walk.take_spec w₃ hu₂_w₃, Walk.edges_append]
      exact List.mem_append_right _ hm
    exact hnodup_mid e (List.mem_toFinset.mp heW) e he_w₃ rfl
  let τ := G.upstreamSuperEdgeShortcutProfile σ Vis P_in P_conn P_down
  have hconf : G.EoptConfined E_opt σ τ :=
    G.eoptConfined_upstreamSuperEdgeShortcutProfile E_opt σ Vis P_in P_conn P_down
      hin_sub hdown_sub hconn_safe
  have hpot :=
    G.rosenthalPotential_upstreamSuperEdgeShortcut_sub_le σ Vis (W u₁) P_in P_conn P_down
      hin_sub hdown_sub hWup_iff hdisj_in hdisj_down
  have hconn_le :
      G.walkEdgeCost P_conn ≤
        G.walkEdgeCost (((σ q₁).1).takeUntil u₁ hq₁) + G.walkEdgeCost Q +
          G.walkEdgeCost (((σ q₂).1).takeUntil u₂ hq₂) := by
    have h1 := G.walkEdgeCost_append_le_sps
      ((((σ q₁).1).takeUntil u₁ hq₁).reverse) (Q.append (((σ q₂).1).takeUntil u₂ hq₂))
    have h2 := G.walkEdgeCost_append_le_sps Q (((σ q₂).1).takeUntil u₂ hq₂)
    have hrev :
        G.walkEdgeCost ((((σ q₁).1).takeUntil u₁ hq₁).reverse) =
          G.walkEdgeCost (((σ q₁).1).takeUntil u₁ hq₁) := by
      unfold ShapleyNetworkGame.walkEdgeCost
      congr 1
      ext e
      simp [Walk.edges_reverse]
    dsimp only [P_conn]
    linarith
  have hWu₁_eq : G.walkEdgeCost (W u₁) = G.walkCost (W u₁) :=
    G.walkEdgeCost_eq_walkCost_of_isPath (W u₁) (hW_path u₁ hu₁B)
  have hH_pos : 0 < harmonicSum Vis.card := by
    have hm : harmonicSum 1 ≤ harmonicSum Vis.card := harmonicSum_mono hVis_pos
    have hH1 : harmonicSum 1 = 1 := by dsimp [harmonicSum]; norm_num
    linarith
  have hdiff_neg : G.walkEdgeCost P_conn - G.walkEdgeCost (W u₁) < 0 := by
    linarith
  have hmul_neg :
      harmonicSum Vis.card * (G.walkEdgeCost P_conn - G.walkEdgeCost (W u₁)) < 0 :=
    mul_neg_of_pos_of_neg hH_pos hdiff_neg
  have hmin_le : G.rosenthalPotential σ ≤ G.rosenthalPotential τ := hmin τ hconf
  change G.rosenthalPotential τ - G.rosenthalPotential σ ≤ _ at hpot
  linarith

/-- **Coalesced-Spine Visitor Disjointness at `IsEoptLocalMin` Profiles**:
At any `IsEoptLocalMin E_opt σ` state of a strictly positive-cost multicast game, any two distinct
super-edges `u₁, u₂ ∈ B` whose witness prefixes `(σ q₁)[src q₁ → u₁]` and `(σ q₂)[src q₂ → u₂]` are
linked by an `E_opt`-safe walk `Q : src q₁ → src q₂` of combined `walkEdgeCost` strictly below
`min (walkCost (W u₁)) (walkCost (W u₂))` have **strictly disjoint visitor sets**. -/
theorem disjoint_superEdge_visitors_of_eopt_shortcut_min
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (B : Finset V) (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hW_path : ∀ u ∈ B, (W u).IsPath)
    (hload_unif : ∀ u ∈ B, ∀ e ∈ (W u).edges,
      G.edgeLoad σ e = (univ.filter fun i : Player ↦ u ∈ (σ i).1.support).card)
    (hdrop_eq : ∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
      ∃ hpi : parent u ∈ (σ i).1.support,
        (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi))
    (hW_int : ∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B)
    {u₁ u₂ : V} (hu₁B : u₁ ∈ B) (hu₂B : u₂ ∈ B) (hne : u₁ ≠ u₂)
    {q₁ q₂ : Player} (hq₁ : u₁ ∈ (σ q₁).1.support) (hq₂ : u₂ ∈ (σ q₂).1.support)
    (Q : G.graph.Walk (G.src q₁) (G.src q₂))
    (hQ_safe : ∀ e ∈ Q.edges, (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt)
    (hshort :
      G.walkEdgeCost (((σ q₁).1).takeUntil u₁ hq₁) + G.walkEdgeCost Q +
        G.walkEdgeCost (((σ q₂).1).takeUntil u₂ hq₂) <
          min (G.walkCost (W u₁)) (G.walkCost (W u₂))) :
    Disjoint
      (univ.filter fun p : Player ↦ u₁ ∈ (σ p).1.support)
      (univ.filter fun p : Player ↦ u₂ ∈ (σ p).1.support) := by
  rw [Finset.disjoint_left]
  intro p₀ hp₁ hp₂
  have hu₁_0 : u₁ ∈ (σ p₀).1.support := (mem_filter.mp hp₁).2
  have hu₂_0 : u₂ ∈ (σ p₀).1.support := (mem_filter.mp hp₂).2
  have hsplit : u₂ ∈ (σ p₀).1.support := hu₂_0
  rw [← Walk.take_spec (σ p₀).1 hu₁_0] at hsplit
  rcases (walk_mem_support_append_sps (((σ p₀).1).takeUntil u₁ hu₁_0) (((σ p₀).1).dropUntil u₁ hu₁_0) u₂).mp hsplit with h_in_take | h_in_drop
  · -- `u₂` appears in `takeUntil u₁`, so `u₁` appears in `dropUntil u₂`!
    let t₁ := ((σ p₀).1).takeUntil u₁ hu₁_0
    have hfull :
        (σ p₀).1 =
          (t₁.takeUntil u₂ h_in_take).append
            ((t₁.dropUntil u₂ h_in_take).append (((σ p₀).1).dropUntil u₁ hu₁_0)) := by
      have h1 := (Walk.take_spec (σ p₀).1 hu₁_0).symm
      change (σ p₀).1 = t₁.append (((σ p₀).1).dropUntil u₁ hu₁_0) at h1
      have h2 := (Walk.take_spec t₁ h_in_take).symm
      rw [h2] at h1
      simpa only [Walk.append_assoc] using h1
    have htake₂ :=
      takeUntil_eq_left_of_isPath_append
        (t₁.takeUntil u₂ h_in_take)
        ((t₁.dropUntil u₂ h_in_take).append (((σ p₀).1).dropUntil u₁ hu₁_0))
        (σ p₀).2 hfull hu₂_0
    have hdrop₂ :
        ((σ p₀).1).dropUntil u₂ hu₂_0 =
          (t₁.dropUntil u₂ h_in_take).append (((σ p₀).1).dropUntil u₁ hu₁_0) := by
      have hspec2 := (Walk.take_spec (σ p₀).1 hu₂_0).symm
      rw [htake₂] at hspec2
      exact (walk_append_left_cancel_sps _ (hfull.symm.trans hspec2)).symm
    have hu₁_drop0 : u₁ ∈ (((σ p₀).1).dropUntil u₂ hu₂_0).support := by
      rw [hdrop₂]
      exact (walk_mem_support_append_sps _ _ u₁).mpr (Or.inr (Walk.start_mem_support _))
    have hQrev_safe :
        ∀ e ∈ Q.reverse.edges, (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt := by
      intro e he
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact hQ_safe e he
    have hQrev_cost : G.walkEdgeCost Q.reverse = G.walkEdgeCost Q := by
      unfold ShapleyNetworkGame.walkEdgeCost
      congr 1
      ext e
      simp [Walk.edges_reverse]
    have hshort₂ :
        G.walkEdgeCost (((σ q₂).1).takeUntil u₂ hq₂) + G.walkEdgeCost Q.reverse +
          G.walkEdgeCost (((σ q₁).1).takeUntil u₁ hq₁) < G.walkCost (W u₂) := by
      have hlt2 := lt_of_lt_of_le hshort (min_le_right _ _)
      linarith
    exact G.false_of_upstream_superEdge_shortcut_lt hpos hmulticast hmin B parent W hW_path
      hload_unif hdrop_eq hW_int hu₂B hu₁B hne.symm hu₂_0 hu₁_drop0 hq₂ hq₁ Q.reverse
      hQrev_safe hshort₂
  · have hshort₁ :
        G.walkEdgeCost (((σ q₁).1).takeUntil u₁ hq₁) + G.walkEdgeCost Q +
          G.walkEdgeCost (((σ q₂).1).takeUntil u₂ hq₂) < G.walkCost (W u₁) :=
      lt_of_lt_of_le hshort (min_le_left _ _)
    exact G.false_of_upstream_superEdge_shortcut_lt hpos hmulticast hmin B parent W hW_path
      hload_unif hdrop_eq hW_int hu₁B hu₂B hne hu₁_0 h_in_drop hq₁ hq₂ Q hQ_safe hshort₁

/-- **Unique-Witness Collapse on Tightly Close Super-Edges**:
At any `IsEoptLocalMin E_opt σ` state of a strictly positive-cost multicast game, any single player
`q` can visit at most **one** super-edge `u ∈ B` of cost `≥ C₀` whose prefix cost from `src q` to
`u` is strictly below `(1 / 2) * C₀`. -/
theorem same_witness_close_superEdges_card_le_one_of_shortcut_min
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (B : Finset V) (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hW_path : ∀ u ∈ B, (W u).IsPath)
    (hload_unif : ∀ u ∈ B, ∀ e ∈ (W u).edges,
      G.edgeLoad σ e = (univ.filter fun i : Player ↦ u ∈ (σ i).1.support).card)
    (hdrop_eq : ∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
      ∃ hpi : parent u ∈ (σ i).1.support,
        (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi))
    (hW_int : ∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B)
    (q : Player) (C₀ : ℝ) (F : Finset V) (hFB : F ⊆ B)
    (hvis : ∀ u ∈ F, u ∈ (σ q).1.support)
    (hC₀ : ∀ u ∈ F, C₀ ≤ G.walkCost (W u))
    (htight : ∀ (u : V) (hu : u ∈ F),
      G.walkEdgeCost (((σ q).1).takeUntil u (hvis u hu)) < (1 / 2 : ℝ) * C₀) :
    F.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u₁ hu₁ u₂ hu₂
  by_contra hne
  have hQ_safe :
      ∀ e ∈ (Walk.nil : G.graph.Walk (G.src q) (G.src q)).edges,
        (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt := by
    intro e he; simp at he
  have hnil_cost : G.walkEdgeCost (Walk.nil : G.graph.Walk (G.src q) (G.src q)) = 0 := by
    simp [ShapleyNetworkGame.walkEdgeCost]
  have hshort :
      G.walkEdgeCost (((σ q).1).takeUntil u₁ (hvis u₁ hu₁)) +
        G.walkEdgeCost (Walk.nil : G.graph.Walk (G.src q) (G.src q)) +
        G.walkEdgeCost (((σ q).1).takeUntil u₂ (hvis u₂ hu₂)) <
          min (G.walkCost (W u₁)) (G.walkCost (W u₂)) := by
    have h1 := htight u₁ hu₁
    have h2 := htight u₂ hu₂
    have hm : C₀ ≤ min (G.walkCost (W u₁)) (G.walkCost (W u₂)) :=
      le_min (hC₀ u₁ hu₁) (hC₀ u₂ hu₂)
    linarith
  have hdisj := G.disjoint_superEdge_visitors_of_eopt_shortcut_min hpos hmulticast hmin
    B parent W hW_path hload_unif hdrop_eq hW_int (hFB hu₁) (hFB hu₂) hne
    (hvis u₁ hu₁) (hvis u₂ hu₂) Walk.nil hQ_safe hshort
  exact Finset.disjoint_left.mp hdisj
    (mem_filter.mpr ⟨mem_univ q, hvis u₁ hu₁⟩)
    (mem_filter.mpr ⟨mem_univ q, hvis u₂ hu₂⟩)

end IntermediateArborescenceAndSpineDisjointness


/-! ## 4. Global `(L = 128, Factor 64)` Bounded-Load Prefix Pruning & Automatic `(1 / 32)` Shared-Pay Discharge -/

section BoundedLoad128SharedPayPruning

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Total unshared edge cost along player `p`'s path `(σ p)` carried on edges of load `≤ L`. -/
noncomputable def playerBoundedLoadCost (L : ℕ) (σ : G.Profile) (p : Player) : ℝ :=
  ∑ e ∈ (G.pathEdgeFinset (σ p)).filter (fun e ↦ G.edgeLoad σ e ≤ L), G.cost e

lemma playerBoundedLoadCost_nonneg (L : ℕ) (σ : G.Profile) (p : Player) :
    0 ≤ G.playerBoundedLoadCost L σ p :=
  sum_nonneg fun e _ ↦ G.cost_nonneg e

/-- Across any pure Nash equilibrium `σ` of a multicast game `G`, the sum of
`playerBoundedLoadCost L σ p` over all players `p` is at most
`(2 * (L : ℝ) ^ 2 * ((L : ℝ) + 1)) * G.optSocialCost`
(in particular, `≤ 4227072 * G.optSocialCost` at `L = 128`). -/
lemma sum_playerBoundedLoadCost_le_mul_optSocialCost
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {σ : G.Profile} (hnash : G.IsPureNash σ) (L : ℕ) :
    (∑ p : Player, G.playerBoundedLoadCost L σ p) ≤
      (2 * (L : ℝ) ^ 2 * ((L : ℝ) + 1)) * G.optSocialCost := by
  let E_L := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ L
  have hwalk_fin :
      ∀ {x y : V} (w : G.graph.Walk x y) {e : Sym2 V},
        e ∈ w.edges → e ∈ G.graph.edgeFinset := by
    intro x y w
    induction w with
    | nil => simp
    | @cons a b c hadj rest ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact G.graph.mem_edgeFinset.mpr hadj
      · exact ih hrest
  have hset_eq :
      ∀ p : Player,
        (G.pathEdgeFinset (σ p)).filter (fun e ↦ G.edgeLoad σ e ≤ L) =
          E_L.filter (fun e ↦ e ∈ G.pathEdgeFinset (σ p)) := by
    intro p
    ext e
    simp only [E_L, mem_filter]
    constructor
    · rintro ⟨hep, hleL⟩
      have hfin : e ∈ G.graph.edgeFinset :=
        hwalk_fin (σ p).1 ((G.mem_pathEdgeFinset (σ p) e).mp hep)
      have hpos_l : 0 < G.edgeLoad σ e :=
        card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hep⟩⟩
      exact ⟨⟨hfin, hpos_l, hleL⟩, hep⟩
    · rintro ⟨⟨_, _, hleL⟩, hep⟩
      exact ⟨hep, hleL⟩
  have hdouble :
      (∑ p : Player, G.playerBoundedLoadCost L σ p) =
        ∑ e ∈ E_L, (G.edgeLoad σ e : ℝ) * G.cost e := by
    calc (∑ p : Player, G.playerBoundedLoadCost L σ p)
        = ∑ p : Player, ∑ e ∈ E_L.filter (fun e ↦ e ∈ G.pathEdgeFinset (σ p)), G.cost e := by
            refine sum_congr rfl fun p _ ↦ ?_
            unfold playerBoundedLoadCost
            rw [hset_eq p]
      _ = ∑ p : Player, ∑ e ∈ E_L, if e ∈ G.pathEdgeFinset (σ p) then G.cost e else 0 := by
            refine sum_congr rfl fun p _ ↦ ?_
            rw [← sum_filter]
      _ = ∑ e ∈ E_L, ∑ p : Player, if e ∈ G.pathEdgeFinset (σ p) then G.cost e else 0 :=
            sum_comm
      _ = ∑ e ∈ E_L, (G.edgeLoad σ e : ℝ) * G.cost e := by
            refine sum_congr rfl fun e _ ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            rfl
  have hleL_sum :
      (∑ e ∈ E_L, (G.edgeLoad σ e : ℝ) * G.cost e) ≤ (L : ℝ) * ∑ e ∈ E_L, G.cost e := by
    rw [mul_sum]
    refine sum_le_sum fun e he ↦ ?_
    have hle : (G.edgeLoad σ e : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (mem_filter.mp he).2.2
    exact mul_le_mul_of_nonneg_right hle (G.cost_nonneg e)
  have hbound := G.multicast_bounded_load_cost_le r hmulticast hnash L
  rw [hdouble]
  calc (∑ e ∈ E_L, (G.edgeLoad σ e : ℝ) * G.cost e)
      ≤ (L : ℝ) * ∑ e ∈ E_L, G.cost e := hleL_sum
    _ ≤ (L : ℝ) * ((2 * (L : ℝ) * ((L : ℝ) + 1)) * G.optSocialCost) :=
        mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg L)
    _ = (2 * (L : ℝ) ^ 2 * ((L : ℝ) + 1)) * G.optSocialCost := by ring

/-- **Global Elimination of `(L = 128, Factor 64)` Bounded-Load-Prefixed Super-Edges**:
For any pure Nash equilibrium `σ` of a multicast game `G`, any super-edge forest `(B, parent, W)`,
and any subset `S ⊆ B` of large (`256² ≤ walkCost (W w)`) active-tree-close super-edges (`walkCost (takeUntil w) ≤ 2 * walkCost (W w)`),
the subcollection `S_lowPref128` of super-edges satisfying
`walkCost (W w) ≤ 64 * playerBoundedLoadCost 128 σ (wit w)` has total cost at most
`35598307983360 * G.optSocialCost`. -/
theorem boundedLoad128Prefix_superEdges_walkCost_sum_le
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    {σ : G.Profile} (hnash : G.IsPureNash σ)
    (B : Finset V) (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hW_path : ∀ u ∈ B, (W u).IsPath)
    (hW_disj : ∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ →
      Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset)
    (hdrop_eq : ∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
      ∃ hpi : parent u ∈ (σ i).1.support,
        (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi))
    (hW_int : ∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B)
    (S : Finset V) (hSB : S ⊆ B)
    (hS_large : ∀ w ∈ S, (256 : ℝ) ^ 2 ≤ G.walkCost (W w))
    (wit : V → Player)
    (hwit_close : ∀ w ∈ S, ∃ hw : w ∈ (σ (wit w)).1.support,
      G.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G.walkCost (W w)) :
    let S_lowPref128 := S.filter fun w ↦
      G.walkCost (W w) ≤ 64 * G.playerBoundedLoadCost 128 σ (wit w)
    (∑ w ∈ S_lowPref128, G.walkCost (W w)) ≤ 35598307983360 * G.optSocialCost := by
  intro S_lowPref128
  have hmaps_p : ∀ w ∈ S_lowPref128, wit w ∈ (univ : Finset Player) := fun _ _ ↦ mem_univ _
  rw [← sum_fiberwise_of_maps_to hmaps_p (fun w ↦ G.walkCost (W w))]
  have hgeom_local :
      ∀ m : ℕ, (∑ k ∈ range (m + 1), (256 : ℝ) ^ (k + 1)) ≤ (65536 / 255 : ℝ) * (256 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, pow_one, pow_zero]
      norm_num
    | succ k ih =>
      rw [sum_range_succ, pow_succ (256 : ℝ) k]
      have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ k := by positivity
      have hstep : (256 : ℝ) ^ (k + 1 + 1) = (65536 : ℝ) * (256 : ℝ) ^ k := by
        rw [pow_succ, pow_succ]; ring
      rw [hstep]
      linarith
  have hper_player :
      ∀ p ∈ (univ : Finset Player),
        (∑ w ∈ S_lowPref128.filter (fun w ↦ wit w = p), G.walkCost (W w)) ≤
          8421505 * G.playerBoundedLoadCost 128 σ p := by
    intro p _
    set F_p := S_lowPref128.filter fun w ↦ wit w = p
    rcases F_p.eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
    · rw [hemp, sum_empty]
      exact mul_nonneg (by norm_num) (G.playerBoundedLoadCost_nonneg 128 σ p)
    · have hw₀_low : w₀ ∈ S_lowPref128 := (mem_filter.mp hw₀).1
      have hw₀_eq : wit w₀ = p := (mem_filter.mp hw₀).2
      have hw₀_S : w₀ ∈ S := (mem_filter.mp hw₀_low).1
      have hw₀_le64 : G.walkCost (W w₀) ≤ 64 * G.playerBoundedLoadCost 128 σ p := by
        rw [← hw₀_eq]; exact (mem_filter.mp hw₀_low).2
      have h64_ge_one : 1 ≤ 64 * G.playerBoundedLoadCost 128 σ p :=
        le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2)
          (le_trans (hS_large w₀ hw₀_S) hw₀_le64)
      let M_p := dyadicClass256 (64 * G.playerBoundedLoadCost 128 σ p)
      let α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
      have hmaps_cls : ∀ w ∈ F_p, α w ∈ range (M_p + 1) := by
        intro w hw
        rcases mem_filter.mp hw with ⟨hw_lp, hw_eq⟩
        rcases mem_filter.mp hw_lp with ⟨hw_S, hw_le⟩
        rw [hw_eq] at hw_le
        have hw1 : 1 ≤ G.walkCost (W w) :=
          le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) (hS_large w hw_S)
        exact mem_range.mpr (Nat.lt_succ_of_le (dyadicClass256_mono hw1 hw_le))
      rw [← sum_fiberwise_of_maps_to hmaps_cls (fun w ↦ G.walkCost (W w))]
      have hper_cls :
          ∀ β ∈ range (M_p + 1),
            (∑ w ∈ F_p.filter (fun w ↦ α w = β), G.walkCost (W w)) ≤
              512 * (256 : ℝ) ^ (β + 1) := by
        intro β _
        let F_pβ := F_p.filter fun w ↦ α w = β
        have hsub_S : F_pβ ⊆ S :=
          (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
        have hsub_B : F_pβ ⊆ B := hsub_S.trans hSB
        have hvis_pβ : ∀ w ∈ F_pβ, w ∈ (σ p).1.support := by
          intro w hw
          have heq_p : wit w = p := (mem_filter.mp (mem_of_mem_filter _ hw)).2
          obtain ⟨hsup, _⟩ := hwit_close w (hsub_S hw)
          exact heq_p ▸ hsup
        have hcl_pβ :
            ∀ (w : V) (hw : w ∈ F_pβ),
              G.walkCost (((σ p).1).takeUntil w (hvis_pβ w hw)) ≤ 2 * G.walkCost (W w) := by
          intro w hw
          have heq_p : wit w = p := (mem_filter.mp (mem_of_mem_filter _ hw)).2
          subst heq_p
          obtain ⟨hsup, hcl⟩ := hwit_close w (hsub_S hw)
          have hprf : hvis_pβ w hw = hsup := Subsingleton.elim _ _
          rwa [hprf]
        have hcls_pβ :
            ∀ w ∈ F_pβ,
              (256 : ℝ) ^ β ≤ G.walkCost (W w) ∧ G.walkCost (W w) < (256 : ℝ) ^ (β + 1) := by
          intro w hw
          have hα_eq : α w = β := (mem_filter.mp hw).2
          have hw1 : 1 ≤ G.walkCost (W w) :=
            le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) (hS_large w (hsub_S hw))
          have hsp := dyadicClass256_spec hw1
          change (256 : ℝ) ^ (α w) ≤ _ ∧ _ < (256 : ℝ) ^ (α w + 1) at hsp
          rwa [hα_eq] at hsp
        have hcard_512 : F_pβ.card ≤ 512 :=
          G.witness_same_class_close_superEdges_card_le_512 B parent W hW_path hW_disj hW_int
            σ p β (fun u huB hui ↦ hdrop_eq u huB p hui) F_pβ hsub_B hvis_pβ hcl_pβ hcls_pβ
        have hcard_r : (F_pβ.card : ℝ) ≤ 512 := by exact_mod_cast hcard_512
        calc (∑ w ∈ F_pβ, G.walkCost (W w))
            ≤ ∑ _w ∈ F_pβ, (256 : ℝ) ^ (β + 1) :=
              sum_le_sum fun w hw ↦ le_of_lt (hcls_pβ w hw).2
          _ = (F_pβ.card : ℝ) * (256 : ℝ) ^ (β + 1) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 512 * (256 : ℝ) ^ (β + 1) :=
              mul_le_mul_of_nonneg_right hcard_r (by positivity)
      have hgeom := hgeom_local M_p
      have hMp_le : (256 : ℝ) ^ M_p ≤ 64 * G.playerBoundedLoadCost 128 σ p :=
        (dyadicClass256_spec h64_ge_one).1
      calc (∑ β ∈ range (M_p + 1), ∑ w ∈ F_p.filter (fun w ↦ α w = β), G.walkCost (W w))
          ≤ ∑ β ∈ range (M_p + 1), (512 * (256 : ℝ) ^ (β + 1)) := sum_le_sum hper_cls
        _ = 512 * ∑ β ∈ range (M_p + 1), (256 : ℝ) ^ (β + 1) := by rw [← mul_sum]
        _ ≤ 512 * ((65536 / 255 : ℝ) * (256 : ℝ) ^ M_p) :=
            mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ ≤ 512 * ((65536 / 255 : ℝ) * (64 * G.playerBoundedLoadCost 128 σ p)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hMp_le (by norm_num)) (by norm_num)
        _ ≤ 8421505 * G.playerBoundedLoadCost 128 σ p := by
            have hnn := G.playerBoundedLoadCost_nonneg 128 σ p
            linarith
  have hsum_all := G.sum_playerBoundedLoadCost_le_mul_optSocialCost hmulticast hnash 128
  norm_num at hsum_all
  calc (∑ p ∈ (univ : Finset Player),
          ∑ w ∈ S_lowPref128.filter (fun w ↦ wit w = p), G.walkCost (W w))
      ≤ ∑ p ∈ (univ : Finset Player), (8421505 * G.playerBoundedLoadCost 128 σ p) :=
        sum_le_sum hper_player
    _ = 8421505 * ∑ p : Player, G.playerBoundedLoadCost 128 σ p := by rw [← mul_sum]
    _ ≤ 8421505 * (4227072 * G.optSocialCost) :=
        mul_le_mul_of_nonneg_left hsum_all (by norm_num)
    _ = 35598307983360 * G.optSocialCost := by ring

/-- **Automatic `(1 / 32)` Shapley Shared-Payment Bound on Surviving Core Super-Edge Prefixes**:
Every active-tree-close super-edge `w` (`walkCost (takeUntil w) ≤ 2 * C`) surviving `(L = 128, factor 64)`
bounded-load prefix pruning (`64 * playerBoundedLoadCost 128 σ p ≤ C`) automatically satisfies the
`(1 / 32)` Shapley shared-payment hypothesis
`∑ e ∈ (takeUntil w).edges.toFinset, cost e / edgeLoad σ e ≤ (1 / 32) * C`
of `scheduled_steinerBranch_sharedPay_abandon_or_absorb`. -/
theorem surviving_core_witness_sharedPay_le
    (σ : G.Profile) (p : Player) {w : V} (hw : w ∈ (σ p).1.support) {C : ℝ}
    (hclose : G.walkCost (((σ p).1).takeUntil w hw) ≤ 2 * C)
    (hsurvive : 64 * G.playerBoundedLoadCost 128 σ p ≤ C) :
    (∑ e ∈ (((σ p).1).takeUntil w hw).edges.toFinset,
      G.cost e / (G.edgeLoad σ e : ℝ)) ≤ (1 / 32 : ℝ) * C := by
  let P_pre := ((σ p).1).takeUntil w hw
  have hpath_pre : P_pre.IsPath := (σ p).2.takeUntil hw
  have hcost_pre : G.walkEdgeCost P_pre ≤ 2 * C := by
    rw [G.walkEdgeCost_eq_walkCost_of_isPath P_pre hpath_pre]
    exact hclose
  have hsub_pre : P_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ p) := by
    intro e he
    refine (G.mem_pathEdgeFinset (σ p) e).mpr ?_
    rw [← Walk.take_spec (σ p).1 hw, Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hlow_sub :
      P_pre.edges.toFinset.filter (fun e ↦ G.edgeLoad σ e ≤ 128) ⊆
        (G.pathEdgeFinset (σ p)).filter (fun e ↦ G.edgeLoad σ e ≤ 128) :=
    filter_subset_filter _ hsub_pre
  have hlow_le :
      (∑ e ∈ P_pre.edges.toFinset.filter (fun e ↦ G.edgeLoad σ e ≤ 128), G.cost e) ≤
        (1 / 64 : ℝ) * C := by
    have h1 :
        (∑ e ∈ P_pre.edges.toFinset.filter (fun e ↦ G.edgeLoad σ e ≤ 128), G.cost e) ≤
          G.playerBoundedLoadCost 128 σ p :=
      sum_le_sum_of_subset_of_nonneg hlow_sub fun e _ _ ↦ G.cost_nonneg e
    linarith
  have hC_nn : 0 ≤ C := by
    have hnn := G.playerBoundedLoadCost_nonneg 128 σ p
    linarith
  exact G.sharedPay_le_of_walkEdgeCost_and_boundedLoad σ P_pre hC_nn hcost_pre hlow_le

end BoundedLoad128SharedPayPruning

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
