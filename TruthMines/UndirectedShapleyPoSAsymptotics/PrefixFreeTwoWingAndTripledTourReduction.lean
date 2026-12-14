/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.TwoSidedHarmonicAndTwoWingAbsorption
import TruthMines.UndirectedShapleyPoSAsymptotics.SharedPaySteinerAbsorptionAndSpineFree
import TruthMines.UndirectedShapleyPoSAsymptotics.DescendantBallAbsorptionAndTourOpt
import TruthMines.UndirectedShapleyPoSAsymptotics.ExternalSuperEdgeReduction

/-!
# Prefix-Free All-Scale ($K \ge 1$) Two-Wing Absorption, Cross-Wing Arborescence Gaps, and Tripled-Tour Core-128 Reduction

In `TwoSidedHarmonicAndTwoWingAbsorption.lean` (Module 24), simultaneous two-wing internal
Steiner-branch absorption (`scheduled_twoWing_steinerBranch_sharedPay_abandon_or_absorb`) still
carried two hypotheses inherited from earlier one-sided bridge bounds:
1. an active-prefix closeness requirement `walkEdgeCost W_pre ≤ 2 * walkEdgeCost W_mid` at the
   moment of ear activation, and
2. a minimum group-size threshold `25 ≤ K_L + K_R` needed to amortize `2 * harmonicSum M` from
   `W_pre`.

This module eliminates **both** restrictions simultaneously and upgrades the master multicast
`priceOfStability` reduction to the tripled tour `m = 3 * n` with automatic `(L = 128, factor 64)`
shared-payment prefixes:

1. **Prefix-Free All-Scale ($K \ge 1$) Discrete-Concavity Two-Wing Absorption
   (`harmonicSum_succ_sub_one_le_half`, `sum_harmonicSum_tail_le_mul_sq_of_le_sum`,
   `rosenthalPotential_prefixFreeTwoWingAbsorb_sub_le`,
   `scheduled_prefixFree_twoWing_abandon_or_absorb`)**:
   Instead of splitting the frozen activator path `(σ_fr i)` into `W_pre ⋅ W_mid ⋅ P_suf` and
   discarding `i`'s own Shapley payment on `W_pre`, we instantiate `twoWingSteinerAbsorbProfile`
   with `(Walk.nil, Walk.nil, (σ_fr i).1)` and apply discrete concavity
   (`harmonicSum_concavity_ineq`) to **every** non-external edge of `pathEdgeFinset (σ_fr i) \ E_ext`
   (where `E_ext ⊆ pathEdgeFinset (σ_fr i)` is *any* finite set of load-`1` external edges, not
   even required to be contiguous!). Every edge outside `E_ext` on `(σ_fr i)` cancels identically
   against `M * (playerCost σ_fr i - ∑ e ∈ E_ext, cost e)`, completely removing `W_pre`! Since
   `harmonicSum (M + 1) - 1 ≤ M / 2` holds for **all** `M ≥ 1` (even `M = 1`!), simultaneous
   two-wing absorption achieves a strict potential drop
   `ΔΦ < -(11 / 64) * M * (∑ e ∈ E_ext, cost e)` for **every** `1 ≤ K_L + K_R < n` and even under
   the relaxed cross-wing branch-prefix shared-payment cap `≤ (1 / 8) * (∑ e ∈ E_ext, cost e)`.
2. **Base-Frozen Non-Activator Shared-Suffix Equality, Cross-Wing Anchor Payment Gap, and
   Wrap-Around Wing Truncation (`isBaseFrozenLocalMin_shared_vertex_suffix_eq`,
   `isBaseFrozenLocalMin_twoWing_anchor_cost_abs_sub_le`, `wrapAround_wing_truncation`)**:
   Proves that at any `IsBaseFrozenLocalMin E_base i_freeze σ` state, any two non-frozen players
   `a, b ≠ i_freeze` confined to `E_base` have equal remaining `walkSharedPay` (and identical
   positive-cost suffix edges) from any shared vertex `u`, bounds the payment difference between
   *any* two wing anchors across both wings (skipping `i_freeze` via the two-step `E_base` tour
   walk `Q_step (j₀ - 1) ⋅ Q_step j₀`) by `(3 / 32) * 256^α`, and truncates any wrap-around ball
   `n ≤ K_L + K_R` to `K_L' + K_R' = n - 1` (full-game absorption of all `n - 1` other players!).
3. **Tripled-Tour Two-Sided Global Wrap-Around Payment Cap & High-Multiplicity Trajectory Cost
   Budgets (`tripledTour_twoSided_wrapAround_playerCost_le`,
   `highMultiplicity_absorption_trajectory_cost_le`, `fullGame_wrapAround_trajectory_cost_le`)**:
   Proves that on the tripled tour `m = 3 * n`, hitting *either* `leftHarmonicStart = 0` or
   `rightHarmonicEnd = 3 * n` from any middle-copy index `j₀ ∈ [n, 2 * n)` caps `playerCost σ p ≤
   (17 / 256) * 256^α` for **every** player `p` at every `IsEoptLocalMin` state, and bounds the
   cumulative external cost of all absorption steps with multiplicity `M_s ≥ θ H_n` along any
   potential-nonincreasing trajectory from `σ_opt` by `(64 / (11 * θ)) * OPT` (in particular
   `≤ (128 / 11) * OPT` across all full-game `M_s = n - 1` wrap-around absorptions for `n ≥ 2`).
4. **Master Tripled-Tour Core-128 Multicast `priceOfStability` Reduction
   (`multicast_priceOfStability_le_33024_of_card_le_128`,
   `multicast_posCost_socialCost_le_of_tripledTour_core128_crowding`,
   `multicast_priceOfStability_le_of_tripledTour_core128_crowding`)**:
   Proves unconditional `G.priceOfStability ≤ 33024` for `Fintype.card Player ≤ 128`, and combines
   perturbation, scaling, `L = 128` bounded-load pruning (`≤ 33024 * OPT`), `(L = 128, factor 64)`
   prefix pruning (`≤ 35598307983360 * OPT`, guaranteeing automatic `≤ (1 / 32) * walkCost (W w)`
   witness prefix shared payment on every surviving core super-edge!), and tripled-tour (`m = 3 * n`,
   middle-copy positions `pos p + n ∈ [n, 2 * n)`) multiscale charging into a master reduction for
   all nonnegative-cost undirected multicast games.
-/

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

/-! ## 1. Prefix-Free All-Scale ($K \ge 1$) Discrete-Concavity Two-Wing Absorption -/

section PrefixFreeAllScaleTwoWingAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- For **every** `M : ℕ`, `H_{M+1} - 1 = ∑_{k=1}^M 1/(k+1) ≤ M / 2` because each term `1/(k+1)`
is at most `1/2`. This eliminates the `M ≥ 25` group-size threshold once `W_pre` is cancelled by
discrete concavity! -/
theorem harmonicSum_succ_sub_one_le_half (M : ℕ) :
    harmonicSum (M + 1) - 1 ≤ (M : ℝ) / 2 := by
  induction M with
  | zero =>
    have h1 : harmonicSum 1 = 1 := by simp [harmonicSum]
    rw [h1]; norm_num
  | succ k ih =>
    have hstep : harmonicSum (k + 1 + 1) = harmonicSum (k + 1) + 1 / ((k : ℝ) + 2) := by
      simp only [harmonicSum]
      push_cast
      ring
    have hterm : 1 / ((k : ℝ) + 2) ≤ (1 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hstep]
    push_cast
    linarith

/-- **Zero-Tolerant Tail Harmonic Rearrangement Bound**:
Even when individual group sizes `m_grp t` may be `0` (as occurs when multiple anchors in a harmonic
wing merge into a common downstream arborescence root), as long as `F.card ≤ ∑ t ∈ range K, m_grp t`,
we have `∑ h ∈ F, H_{∑_{t ∈ [h, K)} m_grp t} ≤ (∑_{t < K} m_grp t) * (H_{|F|})^2` with constant `1`. -/
theorem sum_harmonicSum_tail_le_mul_sq_of_le_sum
    {K : ℕ} (m_grp : ℕ → ℕ) (F : Finset ℕ) (_hF_sub : F ⊆ range K)
    (hcard_le : F.card ≤ ∑ t ∈ range K, m_grp t) :
    (∑ h ∈ F, harmonicSum (∑ t ∈ Ico h K, m_grp t)) ≤
      ((∑ t ∈ range K, m_grp t : ℕ) : ℝ) * (harmonicSum F.card) ^ 2 := by
  let M : ℕ := ∑ t ∈ range K, m_grp t
  by_cases hF0 : F.card = 0
  · rw [card_eq_zero.mp hF0, sum_empty]
    positivity
  · have hf_pos : 1 ≤ F.card := Nat.pos_of_ne_zero hF0
    have hM_pos : 1 ≤ M := le_trans hf_pos hcard_le
    have hterm_le_HM :
        ∀ h ∈ F, harmonicSum (∑ t ∈ Ico h K, m_grp t) ≤ harmonicSum M := by
      intro h _
      have hico_sub : Ico h K ⊆ range K := fun t ht ↦ mem_range.mpr (mem_Ico.mp ht).2
      exact harmonicSum_mono
        (sum_le_sum_of_subset_of_nonneg hico_sub (fun _ _ _ ↦ Nat.zero_le _))
    have hsum_le :
        (∑ h ∈ F, harmonicSum (∑ t ∈ Ico h K, m_grp t)) ≤ (F.card : ℝ) * harmonicSum M := by
      calc (∑ h ∈ F, harmonicSum (∑ t ∈ Ico h K, m_grp t))
          ≤ ∑ _h ∈ F, harmonicSum M := sum_le_sum hterm_le_HM
        _ = (F.card : ℝ) * harmonicSum M := by
            rw [sum_const, nsmul_eq_mul]
    have hanti : harmonicSum M / (M : ℝ) ≤ harmonicSum F.card / (F.card : ℝ) :=
      harmonicSum_div_antitone hf_pos hcard_le
    have hf_pos_r : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hf_pos
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hcross : (F.card : ℝ) * harmonicSum M ≤ (M : ℝ) * harmonicSum F.card := by
      have h1 := (div_le_div_iff₀ hM_pos_r hf_pos_r).mp hanti
      linarith
    have hHf_ge_one : 1 ≤ harmonicSum F.card := harmonicSum_pos_of_pos hf_pos
    have hHf_le_sq : harmonicSum F.card ≤ (harmonicSum F.card) ^ 2 := by
      nlinarith
    calc (∑ h ∈ F, harmonicSum (∑ t ∈ Ico h K, m_grp t))
        ≤ (F.card : ℝ) * harmonicSum M := hsum_le
      _ ≤ (M : ℝ) * harmonicSum F.card := hcross
      _ ≤ (M : ℝ) * (harmonicSum F.card) ^ 2 :=
          mul_le_mul_of_nonneg_left hHf_le_sq (le_of_lt hM_pos_r)

private def castBothWalk_pf {x₁ x₂ y₁ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (w : G.graph.Walk x₁ y₁) : G.graph.Walk x₂ y₂ :=
  hx ▸ hy ▸ w

private lemma castBothWalk_edges_pf {x₁ x₂ y₁ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (w : G.graph.Walk x₁ y₁) :
    (G.castBothWalk_pf hx hy w).edges = w.edges := by
  subst hx; subst hy; rfl

private lemma mem_backChainWalk_of_lt_pf
    {u_chain : ℕ → V} (Q_W : ∀ h : ℕ, G.graph.Walk (u_chain (h + 1)) (u_chain h)) :
    ∀ (m : ℕ) {h : ℕ}, h < m → ∀ {e : Sym2 V}, e ∈ (Q_W h).edges →
      e ∈ (backChainWalk Q_W m).edges
  | 0, _, hh, _, _ => False.elim (by omega)
  | m + 1, h, hh, e, he => by
    simp only [backChainWalk, Walk.edges_append, List.mem_append]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hh) with rfl | hlt
    · exact Or.inl he
    · exact Or.inr (mem_backChainWalk_of_lt_pf Q_W m hlt he)

private lemma harmonicSum_wingChain_le_pf
    {u_chain : ℕ → V} (K_W : ℕ)
    (Q_W : ∀ h : ℕ, G.graph.Walk (u_chain (h + 1)) (u_chain h))
    (D_W : ℕ → Finset Player)
    (hDW_disj : ∀ ⦃u₁ u₂ : ℕ⦄, u₁ < K_W → u₂ < K_W → u₁ ≠ u₂ → Disjoint (D_W u₁) (D_W u₂))
    (e : Sym2 V) :
    let S_W : Finset Player :=
      (range K_W).biUnion fun u ↦
        if e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset then D_W u else ∅
    harmonicSum S_W.card ≤
      ∑ h ∈ range K_W,
        harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
  intro S_W
  have hQW_nn :
      0 ≤ ∑ h ∈ range K_W,
        harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
    apply sum_nonneg; intro h _
    apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
  by_cases hs0 : S_W.card = 0
  · rw [hs0, show harmonicSum 0 = 0 from rfl]; exact hQW_nn
  · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hs0)
    have hex_h : ∃ h < K_W, e ∈ (Q_W h).edges.toFinset := by
      rcases mem_biUnion.mp hp₀ with ⟨u, hu_r, hpu⟩
      have hu : u < K_W := mem_range.mp hu_r
      by_cases heC : e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset
      · obtain ⟨h, hlt, hm⟩ :=
          mem_edges_backChainWalk Q_W (u + 1) (List.mem_toFinset.mp heC)
        exact ⟨h, by omega, List.mem_toFinset.mpr hm⟩
      · simp [heC] at hpu
    let h₀ := Nat.find hex_h
    have hh₀_lt : h₀ < K_W := (Nat.find_spec hex_h).1
    have hh₀_mem : e ∈ (Q_W h₀).edges.toFinset := (Nat.find_spec hex_h).2
    have hSW_sub : S_W ⊆ (Ico h₀ K_W).biUnion D_W := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨u, hu_r, hpu⟩
      have hu : u < K_W := mem_range.mp hu_r
      by_cases heC : e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset
      · simp only [heC, ↓reduceIte] at hpu
        obtain ⟨h, hlt, hm⟩ :=
          mem_edges_backChainWalk Q_W (u + 1) (List.mem_toFinset.mp heC)
        have hh_ge : h₀ ≤ h :=
          Nat.find_min' hex_h ⟨by omega, List.mem_toFinset.mpr hm⟩
        exact mem_biUnion.mpr ⟨u, mem_Ico.mpr ⟨by omega, hu⟩, hpu⟩
      · simp [heC] at hpu
    have hpw_ico : (↑(Ico h₀ K_W) : Set ℕ).PairwiseDisjoint D_W := by
      intro u₁ hu₁ u₂ hu₂ hne
      exact hDW_disj (mem_Ico.mp (mem_coe.mp hu₁)).2 (mem_Ico.mp (mem_coe.mp hu₂)).2 hne
    have hs_le_ico : S_W.card ≤ ∑ u ∈ Ico h₀ K_W, (D_W u).card :=
      (card_le_card hSW_sub).trans_eq (card_biUnion hpw_ico)
    have hterm_le :
        harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) ≤
          ∑ h ∈ range K_W,
            harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
              (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
      have hval_h₀ :
          harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) =
            harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) *
              (if e ∈ (Q_W h₀).edges.toFinset then (1 : ℝ) else 0) := by
        simp [hh₀_mem]
      rw [hval_h₀]
      exact single_le_sum
        (f := fun h ↦ harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0))
        (fun h _ ↦ by apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity)
        (mem_range.mpr hh₀_lt)
    exact (harmonicSum_mono hs_le_ico).trans hterm_le

/-- **Prefix-Free All-Scale Discrete-Concavity Two-Wing Absorption Potential Bound**:
Instantiates `twoWingSteinerAbsorbProfile` directly onto the activator's full path `(σ i).1`
(`W_pre = Walk.nil`, `W_mid = Walk.nil`, `P_suf = (σ i).1`) and cancels **every** non-external
edge of `pathEdgeFinset (σ i) \ E_ext` identically against `M * (playerCost σ i - ∑ e ∈ E_ext, cost e)`
via `harmonicSum_concavity_ineq`. Notice that `E_ext ⊆ pathEdgeFinset (σ i)` can be **any** finite
set of load-`1` edges (not even required to be a contiguous sub-walk!), and `W_pre` vanishes
identically! -/
theorem rosenthalPotential_prefixFreeTwoWingAbsorb_sub_le
    (σ : G.Profile) {i : Player}
    (E_ext : Finset (Sym2 V))
    (hExt_sub : E_ext ⊆ G.pathEdgeFinset (σ i))
    (hExt_load1 : ∀ e ∈ E_ext, G.edgeLoad σ e = 1)
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (E_br_suf : ℕ → Finset (Sym2 V))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K_L + K_R → t₂ < K_L + K_R → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂))
    (hi_not_D : ∀ t < K_L + K_R, i ∉ D t)
    (hbr_pre_sub : ∀ t < K_L + K_R,
      (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)))
    (hqt_decomp : ∀ t < K_L + K_R,
      G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)) ⊆
        (P_br_pre t).edges.toFinset ∪ E_br_suf t)
    (hin_sub : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hsuf_sub : ∀ (t : ℕ) (_ : t < K_L + K_R) (p : Player) (_ : p ∈ D t),
      E_br_suf t ⊆ G.pathEdgeFinset (σ p))
    (hin_disj : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) :
    let K := K_L + K_R
    let M := ∑ t ∈ range K, (D t).card
    let σ' := G.twoWingSteinerAbsorbProfile σ
      (Walk.nil : G.graph.Walk (G.src i) (G.src i))
      (Walk.nil : G.graph.Walk (G.src i) (G.src i))
      (σ i).1 K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst P_in
    G.rosenthalPotential σ' - G.rosenthalPotential σ ≤
      -((M : ℝ) + 1 - harmonicSum (M + 1)) * (∑ e ∈ E_ext, G.cost e) +
        (∑ t ∈ range K,
          ((D t).card : ℝ) *
            (G.playerCost σ i - G.playerCost σ (twoWingAnchor q_L q_R K_L t))) +
        (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
        (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) := by
  intro K M σ'
  let q : ℕ → Player := twoWingAnchor q_L q_R K_L
  let S_all : Finset Player := (range K).biUnion D
  have hpw_disj : (↑(range K) : Set ℕ).PairwiseDisjoint D := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact hD_disj (mem_range.mp (mem_coe.mp ht₁)) (mem_range.mp (mem_coe.mp ht₂)) hne
  have hS_all_card : S_all.card = M := card_biUnion hpw_disj
  have hi_not_S : i ∉ S_all := by
    intro hmem
    rcases mem_biUnion.mp hmem with ⟨t, ht, hpt⟩
    exact hi_not_D t (mem_range.mp ht) hpt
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
  let S_QL : Sym2 V → Finset Player := fun e ↦
    (range K_L).biUnion fun t ↦
      if e ∈ (backChainWalk Q_L (t + 1)).edges.toFinset then D t else ∅
  let S_QR : Sym2 V → Finset Player := fun e ↦
    (range K_R).biUnion fun u ↦
      if e ∈ (backChainWalk Q_R (u + 1)).edges.toFinset then D (K_L + u) else ∅
  let B_new_edges : ℕ → Finset (Sym2 V) := fun t ↦
    (P_br_pre t).edges.toFinset ∪ (G.twoWingBackWalk K_L Q_L Q_R t).edges.toFinset ∪
      G.pathEdgeFinset (σ i)
  let S_new : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ B_new_edges t then D t else ∅
  let b : Sym2 V → ℕ := fun e ↦ (B_stay e).card
  let r : Sym2 V → ℕ := fun e ↦ (R_tail e).card
  let s : Sym2 V → ℕ := fun e ↦ (S_new e).card
  let s_rev : Sym2 V → ℕ := fun e ↦ (S_rev e).card
  have hσi_edges : (σ i).1.edges.toFinset = G.pathEdgeFinset (σ i) := by
    ext e; simp [ShapleyNetworkGame.pathEdgeFinset]
  have hR_sub_S : ∀ e : Sym2 V, R_tail e ⊆ S_all := by
    intro e p hp
    rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
    by_cases heq : e ∈ E_br_suf t
    · simp only [heq, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
    · simp [heq] at hpt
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
    by_cases hmem : e ∈ E_br_suf t <;> simp [hmem]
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
    by_cases hmem : e ∈ (P_br_pre t).edges.toFinset <;> simp [hmem]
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
        · rcases (mem_filter.mp hp_bi).2 with ⟨t, ht, hpt, he_in⟩
          exact hin_sub t ht p hpt he_in
      · rcases mem_biUnion.mp hp_rt with ⟨t, ht_r, hp_ite⟩
        have ht : t < K := mem_range.mp ht_r
        by_cases he_br : e ∈ E_br_suf t
        · simp only [he_br, ↓reduceIte] at hp_ite
          exact hsuf_sub t ht p hp_ite he_br
        · simp [he_br] at hp_ite
    unfold ShapleyNetworkGame.edgeLoad
    rw [← card_union_of_disjoint hdisj_br]
    exact card_le_card hsub_load
  have hload_σ'_le : ∀ e : Sym2 V, G.edgeLoad σ' e ≤ b e + s e := by
    intro e
    have hsub_new :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆ B_stay e ∪ S_new e := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (σ' p) := (mem_filter.mp hp).2
      by_cases hps : p ∈ S_all
      · rcases mem_biUnion.mp hps with ⟨t₀, ht₀_r, hp₀⟩
        have ht₀ : t₀ < K := mem_range.mp ht₀_r
        have hex : ∃ t < K, p ∈ D t := ⟨t₀, ht₀, hp₀⟩
        let tf := Nat.find hex
        have htf_lt : tf < K := (Nat.find_spec hex).1
        have htf_mem : p ∈ D tf := (Nat.find_spec hex).2
        have hteq : tf = t₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hD_disj htf_lt ht₀ hne) htf_mem hp₀
        have hσ'p :
            σ' p =
              G.twoWingSteinerAbsorbPath
                (Walk.nil : G.graph.Walk (G.src i) (G.src i))
                (Walk.nil : G.graph.Walk (G.src i) (G.src i))
                (σ i).1 K_L Q_L Q_R w_br P_br_pre
                tf (hdst tf htf_lt p htf_mem) (P_in tf htf_lt p htf_mem) := by
          dsimp only [σ', twoWingSteinerAbsorbProfile]
          rw [dite_eq_left_of_eq_true (eq_true hex)]
        rw [hσ'p] at hep
        rcases G.mem_pathEdgeFinset_twoWingSteinerAbsorbPath
            Walk.nil Walk.nil (σ i).1 K_L Q_L Q_R w_br P_br_pre tf _ _ hep with
          hIn | hBr | hBack | hPre | hMid | hSuf
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨hps, tf, htf_lt, htf_mem, hIn⟩))
        · rw [hteq] at hBr
          have heB : e ∈ B_new_edges t₀ := mem_union_left _ (mem_union_left _ hBr)
          exact mem_union_right _ (mem_biUnion.mpr ⟨t₀, ht₀_r, by simp [heB, hp₀]⟩)
        · rw [hteq] at hBack
          have heB : e ∈ B_new_edges t₀ := mem_union_left _ (mem_union_right _ hBack)
          exact mem_union_right _ (mem_biUnion.mpr ⟨t₀, ht₀_r, by simp [heB, hp₀]⟩)
        · simp at hPre
        · simp at hMid
        · rw [hσi_edges] at hSuf
          have heB : e ∈ B_new_edges t₀ := mem_union_right _ hSuf
          exact mem_union_right _ (mem_biUnion.mpr ⟨t₀, ht₀_r, by simp [heB, hp₀]⟩)
      · have hnot : ¬ ∃ t < K, p ∈ D t := by
          rintro ⟨t, ht, hpt⟩
          exact hps (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hpt⟩)
        have hσ'p : σ' p = σ p := by
          dsimp only [σ', twoWingSteinerAbsorbProfile]
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
        rw [hσ'p] at hep
        exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p, hps⟩, hep⟩))
    unfold ShapleyNetworkGame.edgeLoad
    exact (card_le_card hsub_new).trans (card_union_le _ _)
  have hH_succ_ge_one : 0 ≤ harmonicSum (M + 1) - 1 := by
    have h1 : 1 ≤ harmonicSum (M + 1) := harmonicSum_pos_of_pos (Nat.succ_pos M)
    linarith
  have hDR_disj :
      ∀ ⦃u₁ u₂ : ℕ⦄, u₁ < K_R → u₂ < K_R → u₁ ≠ u₂ → Disjoint (D (K_L + u₁)) (D (K_L + u₂)) := by
    intro u₁ u₂ hu₁ hu₂ hne
    exact hD_disj (by omega) (by omega) (by omega)
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) ≤
          G.cost e *
            ((((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) +
              (harmonicSum (M + 1) - 1) *
                (if e ∈ E_ext then (1 : ℝ) else 0) +
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)) +
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0))) := by
    intro e _
    apply mul_le_mul_of_nonneg_left _ (G.cost_nonneg e)
    have hQL_nn :
        0 ≤ ∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
            (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    have hQR_nn :
        0 ≤ ∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
            (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    have hs_rev_div_nn : 0 ≤ (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hExt : e ∈ E_ext
    · have hi_mem : e ∈ G.pathEdgeFinset (σ i) := hExt_sub hExt
      have hnot_stay : e ∉ G.pathEdgeFinset (σ i) \ E_ext := by simp [hExt]
      have hi_out : i ∈ B_out e :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hi_mem⟩
      have hb_pos : 1 ≤ b e := card_pos.mpr ⟨i, mem_union_left _ hi_out⟩
      have hload1 : G.edgeLoad σ e = 1 := hExt_load1 e hExt
      have hbr1 : b e + r e ≤ 1 := by rw [← hload1]; exact hbr_le_load e
      have hb_eq1 : b e = 1 := by omega
      have hr_eq0 : r e = 0 := by omega
      have hσ'_le : G.edgeLoad σ' e ≤ M + 1 := by
        have h1 := hload_σ'_le e
        have h2 := hs_le_M e
        omega
      have hH_le : harmonicSum (G.edgeLoad σ' e) ≤ harmonicSum (M + 1) :=
        harmonicSum_mono hσ'_le
      have hH1 : harmonicSum 1 = 1 := by simp [harmonicSum]
      have hs_rev_nn : (0 : ℝ) ≤ (s_rev e : ℝ) := Nat.cast_nonneg _
      simp only [hnot_stay, hExt, hr_eq0, hload1, hH1, ↓reduceIte, mul_one, Nat.cast_zero,
        Nat.cast_one, sub_zero, div_one]
      linarith
    · by_cases hi_mem : e ∈ G.pathEdgeFinset (σ i)
      · have hstay : e ∈ G.pathEdgeFinset (σ i) \ E_ext :=
          mem_sdiff.mpr ⟨hi_mem, hExt⟩
        have hi_out : i ∈ B_out e :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hi_mem⟩
        have hb_pos : 1 ≤ b e := card_pos.mpr ⟨i, mem_union_left _ hi_out⟩
        have hload_pos : 0 < G.edgeLoad σ e := lt_of_lt_of_le (by omega) (hbr_le_load e)
        have h1 : G.edgeLoad σ' e ≤ b e + M :=
          (hload_σ'_le e).trans (Nat.add_le_add_left (hs_le_M e) _)
        have hconc := harmonicSum_concavity_ineq h1 (hbr_le_load e) hload_pos
        have hdiv_add :
            ((M : ℝ) + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
              ((M : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) +
                (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) := by ring
        simp only [hstay, hExt, ↓reduceIte, mul_zero]
        linarith
      · have hnot_stay : e ∉ G.pathEdgeFinset (σ i) \ E_ext := by simp [hi_mem]
        have hs_sub_union : S_new e ⊆ (S_rev e ∪ S_QL e) ∪ S_QR e := by
          intro p hp
          rcases mem_biUnion.mp hp with ⟨t, ht_r, hpt⟩
          have ht : t < K := mem_range.mp ht_r
          by_cases hec : e ∈ B_new_edges t
          · simp only [hec, ↓reduceIte] at hpt
            dsimp only [B_new_edges] at hec
            rcases mem_union.mp hec with he12 | heSuf
            · rcases mem_union.mp he12 with heBr | heBack
              · exact mem_union_left _ (mem_union_left _
                  (mem_biUnion.mpr ⟨t, ht_r, by simp [heBr, hpt]⟩))
              · rcases G.mem_edges_twoWingBackWalk K_L Q_L Q_R t (List.mem_toFinset.mp heBack) with
                  ⟨htL, h, hle_t, hm_h⟩ | ⟨hgeL, h, hle_u, hm_h⟩
                · have hmL : e ∈ (backChainWalk Q_L (t + 1)).edges :=
                    mem_backChainWalk_of_lt_pf G Q_L (t + 1) (by omega) hm_h
                  exact mem_union_left _ (mem_union_right _
                    (mem_biUnion.mpr ⟨t, mem_range.mpr htL, by
                      split_ifs with hif
                      · exact hpt
                      · exact absurd (List.mem_toFinset.mpr hmL) hif⟩))
                · let u := t - K_L
                  have hu_lt : u < K_R := by omega
                  have htu : K_L + u = t := by omega
                  have hpu : p ∈ D (K_L + u) := by rwa [htu]
                  have hmu : e ∈ (backChainWalk Q_R (u + 1)).edges :=
                    mem_backChainWalk_of_lt_pf G Q_R (u + 1) (by omega) hm_h
                  exact mem_union_right _
                    (mem_biUnion.mpr ⟨u, mem_range.mpr hu_lt, by
                      split_ifs with hif
                      · exact hpu
                      · exact absurd (List.mem_toFinset.mpr hmu) hif⟩)
            · exact absurd heSuf hi_mem
          · simp [hec] at hpt
        have hload_split :
            G.edgeLoad σ' e ≤ ((b e + s_rev e) + (S_QL e).card) + (S_QR e).card := by
          have hc1 : s e ≤ (S_rev e ∪ S_QL e).card + (S_QR e).card :=
            (card_le_card hs_sub_union).trans (card_union_le _ _)
          have hc2 : (S_rev e ∪ S_QL e).card ≤ s_rev e + (S_QL e).card :=
            card_union_le _ _
          have h0 := hload_σ'_le e
          omega
        have hH1 :
            harmonicSum (G.edgeLoad σ' e) ≤
              harmonicSum (b e + s_rev e) + harmonicSum (S_QL e).card +
                harmonicSum (S_QR e).card := by
          have hm1 := harmonicSum_mono hload_split
          have ha1 := harmonicSum_add_sub_le ((b e + s_rev e) + (S_QL e).card) (S_QR e).card
          have ha2 := harmonicSum_add_sub_le (b e + s_rev e) (S_QL e).card
          linarith
        have hH_brev :
            harmonicSum (b e + s_rev e) - harmonicSum (G.edgeLoad σ e) ≤
              ((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) := by
          by_cases hL0 : G.edgeLoad σ e = 0
          · have hbr0 : b e + r e = 0 := by have := hbr_le_load e; omega
            have hb0 : b e = 0 := by omega
            have hs_rev0 : s_rev e = 0 := by
              by_contra hne0
              obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
              rcases mem_biUnion.mp hp₀ with ⟨t, ht_r, hpt⟩
              have ht : t < K := mem_range.mp ht_r
              by_cases heB : e ∈ (P_br_pre t).edges.toFinset
              · have he_qt : e ∈ G.pathEdgeFinset (σ (q t)) := hbr_pre_sub t ht heB
                have hpos_L : 0 < G.edgeLoad σ e :=
                  card_pos.mpr ⟨q t, mem_filter.mpr ⟨mem_univ _, he_qt⟩⟩
                omega
              · simp [heB] at hpt
            simp [hL0, hb0, hs_rev0]
          · exact harmonicSum_concavity_ineq le_rfl (hbr_le_load e) (Nat.pos_of_ne_zero hL0)
        have hH_QL := G.harmonicSum_wingChain_le_pf K_L Q_L D
          (fun t₁ t₂ ht₁ ht₂ hne ↦ hD_disj (by omega) (by omega) hne) e
        have hH_QR := G.harmonicSum_wingChain_le_pf K_R Q_R (fun u ↦ D (K_L + u)) hDR_disj e
        have hdiv_add :
            (0 + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
              ((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) := by ring
        simp only [hnot_stay, hExt, ↓reduceIte, mul_zero]
        linarith
  have hpot_diff :
      G.rosenthalPotential σ' - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    ring
  have hsum_le := sum_le_sum hedge_bound
  rw [← hpot_diff] at hsum_le
  have hpath_sub_edge :
      ∀ p : Player, G.pathEdgeFinset (σ p) ⊆ G.graph.edgeFinset := by
    intro p e he
    exact G.graph.mem_edgeFinset.mpr ((σ p).1.edges_subset_edgeSet ((G.mem_pathEdgeFinset _ e).mp he))
  have hwalk_sub_edge :
      ∀ {x y : V} (w : G.graph.Walk x y), w.edges.toFinset ⊆ G.graph.edgeFinset := by
    intro x y w e he
    exact G.graph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hExt_edge : E_ext ⊆ G.graph.edgeFinset := hExt_sub.trans (hpath_sub_edge i)
  have hsum_ext :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((harmonicSum (M + 1) - 1) * (if e ∈ E_ext then (1 : ℝ) else 0))) =
        (harmonicSum (M + 1) - 1) * (∑ e ∈ E_ext, G.cost e) := by
    calc (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              ((harmonicSum (M + 1) - 1) * (if e ∈ E_ext then (1 : ℝ) else 0)))
        = ∑ e ∈ G.graph.edgeFinset,
            if e ∈ E_ext then (harmonicSum (M + 1) - 1) * G.cost e else 0 := by
          refine sum_congr rfl fun e _ ↦ ?_
          by_cases hmem : e ∈ E_ext <;> simp [hmem, mul_comm]
      _ = ∑ e ∈ G.graph.edgeFinset.filter (· ∈ E_ext),
            (harmonicSum (M + 1) - 1) * G.cost e := by rw [← sum_filter]
      _ = ∑ e ∈ E_ext, (harmonicSum (M + 1) - 1) * G.cost e := by
          rw [filter_mem_eq_inter, inter_eq_right.mpr hExt_edge]
      _ = (harmonicSum (M + 1) - 1) * (∑ e ∈ E_ext, G.cost e) := by rw [← mul_sum]
  have hsum_QL :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K_L,
              harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h) := by
    calc (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)))
        = ∑ e ∈ G.graph.edgeFinset,
            ∑ h ∈ range K_L,
              if e ∈ (Q_L h).edges.toFinset then
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.cost e
              else 0 := by
          refine sum_congr rfl fun e _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun h _ ↦ ?_
          by_cases hmem : e ∈ (Q_L h).edges.toFinset
          · simp only [hmem, ↓reduceIte]; ring
          · simp only [hmem, ↓reduceIte, mul_zero]
      _ = ∑ h ∈ range K_L,
            ∑ e ∈ G.graph.edgeFinset,
              if e ∈ (Q_L h).edges.toFinset then
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.cost e
              else 0 := sum_comm
      _ = ∑ h ∈ range K_L,
            harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h) := by
          refine sum_congr rfl fun h _ ↦ ?_
          rw [← sum_filter, filter_mem_eq_inter,
              inter_eq_right.mpr (hwalk_sub_edge (Q_L h)), ← mul_sum]
          rfl
  have hsum_QR :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K_R,
              harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h) := by
    calc (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0)))
        = ∑ e ∈ G.graph.edgeFinset,
            ∑ h ∈ range K_R,
              if e ∈ (Q_R h).edges.toFinset then
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.cost e
              else 0 := by
          refine sum_congr rfl fun e _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun h _ ↦ ?_
          by_cases hmem : e ∈ (Q_R h).edges.toFinset
          · simp only [hmem, ↓reduceIte]; ring
          · simp only [hmem, ↓reduceIte, mul_zero]
      _ = ∑ h ∈ range K_R,
            ∑ e ∈ G.graph.edgeFinset,
              if e ∈ (Q_R h).edges.toFinset then
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.cost e
              else 0 := sum_comm
      _ = ∑ h ∈ range K_R,
            harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h) := by
          refine sum_congr rfl fun h _ ↦ ?_
          rw [← sum_filter, filter_mem_eq_inter,
              inter_eq_right.mpr (hwalk_sub_edge (Q_R h)), ← mul_sum]
          rfl
  have hstay_sum :
      (∑ e ∈ G.pathEdgeFinset (σ i) \ E_ext, G.cost e / (G.edgeLoad σ e : ℝ)) =
        G.playerCost σ i - ∑ e ∈ E_ext, G.cost e := by
    have hun : (G.pathEdgeFinset (σ i) \ E_ext) ∪ E_ext = G.pathEdgeFinset (σ i) :=
      sdiff_union_of_subset hExt_sub
    have hdisj : Disjoint (G.pathEdgeFinset (σ i) \ E_ext) E_ext := disjoint_sdiff_self_left
    have hExt_eq :
        (∑ e ∈ E_ext, G.cost e / (G.edgeLoad σ e : ℝ)) = ∑ e ∈ E_ext, G.cost e := by
      refine sum_congr rfl fun e he ↦ ?_
      rw [hExt_load1 e he, Nat.cast_one, div_one]
    have hpc_split :
        G.playerCost σ i =
          (∑ e ∈ G.pathEdgeFinset (σ i) \ E_ext, G.cost e / (G.edgeLoad σ e : ℝ)) +
            ∑ e ∈ E_ext, G.cost e := by
      unfold ShapleyNetworkGame.playerCost
      conv_lhs => rw [← hun]
      rw [sum_union hdisj, hExt_eq]
    linarith
  have hsum_stay_rev :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ))) ≤
        -((M : ℝ)) * (∑ e ∈ E_ext, G.cost e) +
          (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t))) +
          (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) := by
    have hsplit :
        (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                  (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ))) =
          (∑ e ∈ G.graph.edgeFinset,
              if e ∈ G.pathEdgeFinset (σ i) \ E_ext then
                (M : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
              else 0) +
            (∑ e ∈ G.graph.edgeFinset,
              (s_rev e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))) -
            (∑ e ∈ G.graph.edgeFinset,
              (r e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      by_cases hm : e ∈ G.pathEdgeFinset (σ i) \ E_ext
      · simp only [hm, ↓reduceIte]; ring
      · simp only [hm, ↓reduceIte]; ring
    have h1 :
        (∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ i) \ E_ext then
              (M : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
            else 0) =
          (M : ℝ) * (G.playerCost σ i - ∑ e ∈ E_ext, G.cost e) := by
      have hsub_st : G.pathEdgeFinset (σ i) \ E_ext ⊆ G.graph.edgeFinset :=
        sdiff_subset.trans (hpath_sub_edge i)
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub_st, ← mul_sum, hstay_sum]
    have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
      Nat.cast_sum (range K) (fun t ↦ (D t).card)
    have h2 :
        (∑ e ∈ G.graph.edgeFinset, (s_rev e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))) =
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
      calc (∑ e ∈ G.graph.edgeFinset, (s_rev e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ)))
          = ∑ e ∈ G.graph.edgeFinset,
              ∑ t ∈ range K,
                if e ∈ (P_br_pre t).edges.toFinset then
                  ((D t).card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
                else 0 := by
            refine sum_congr rfl fun e _ ↦ ?_
            rw [hs_rev_eq_sum e, Nat.cast_sum, sum_mul]
            refine sum_congr rfl fun t _ ↦ ?_
            by_cases hmem : e ∈ (P_br_pre t).edges.toFinset <;> simp [hmem]
        _ = ∑ t ∈ range K,
              ∑ e ∈ G.graph.edgeFinset,
                if e ∈ (P_br_pre t).edges.toFinset then
                  ((D t).card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
                else 0 := sum_comm
        _ = ∑ t ∈ range K,
              ((D t).card : ℝ) *
                (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
            refine sum_congr rfl fun t _ ↦ ?_
            rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (hwalk_sub_edge (P_br_pre t)), ← mul_sum]
    have h3 :
        (∑ t ∈ range K,
            ((D t).card : ℝ) *
              (G.playerCost σ (q t) -
                ∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) ≤
          ∑ e ∈ G.graph.edgeFinset, (r e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ)) := by
      have hr_swap :
          (∑ e ∈ G.graph.edgeFinset, (r e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))) =
            ∑ t ∈ range K,
              ((D t).card : ℝ) *
                (∑ e ∈ G.graph.edgeFinset.filter (· ∈ E_br_suf t),
                  G.cost e / (G.edgeLoad σ e : ℝ)) := by
        calc (∑ e ∈ G.graph.edgeFinset, (r e : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ)))
            = ∑ e ∈ G.graph.edgeFinset,
                ∑ t ∈ range K,
                  if e ∈ E_br_suf t then
                    ((D t).card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
                  else 0 := by
              refine sum_congr rfl fun e _ ↦ ?_
              rw [hr_eq_sum e, Nat.cast_sum, sum_mul]
              refine sum_congr rfl fun t _ ↦ ?_
              by_cases hmem : e ∈ E_br_suf t <;> simp [hmem]
          _ = ∑ t ∈ range K,
                ∑ e ∈ G.graph.edgeFinset,
                  if e ∈ E_br_suf t then
                    ((D t).card : ℝ) * (G.cost e / (G.edgeLoad σ e : ℝ))
                  else 0 := sum_comm
          _ = ∑ t ∈ range K,
                ((D t).card : ℝ) *
                  (∑ e ∈ G.graph.edgeFinset.filter (· ∈ E_br_suf t),
                    G.cost e / (G.edgeLoad σ e : ℝ)) := by
              refine sum_congr rfl fun t _ ↦ ?_
              rw [← sum_filter, ← mul_sum]
      rw [hr_swap]
      refine sum_le_sum fun t ht_r ↦ ?_
      have ht : t < K := mem_range.mp ht_r
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold ShapleyNetworkGame.playerCost
      have hqt_sub :
          G.pathEdgeFinset (σ (q t)) ⊆
            (P_br_pre t).edges.toFinset ∪ G.graph.edgeFinset.filter (· ∈ E_br_suf t) := by
        intro e he
        rcases mem_union.mp (hqt_decomp t ht he) with hpre | hsuf
        · exact mem_union_left _ hpre
        · exact mem_union_right _ (mem_filter.mpr ⟨hpath_sub_edge (q t) he, hsuf⟩)
      have hnn : ∀ e : Sym2 V, 0 ≤ G.cost e / (G.edgeLoad σ e : ℝ) :=
        fun e ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
      have hle1 :
          (∑ e ∈ G.pathEdgeFinset (σ (q t)), G.cost e / (G.edgeLoad σ e : ℝ)) ≤
            ∑ e ∈ (P_br_pre t).edges.toFinset ∪ G.graph.edgeFinset.filter (· ∈ E_br_suf t),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hqt_sub (fun e _ _ ↦ hnn e)
      have hle2' :
          (∑ e ∈ (P_br_pre t).edges.toFinset ∪ G.graph.edgeFinset.filter (· ∈ E_br_suf t),
              G.cost e / (G.edgeLoad σ e : ℝ)) ≤
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) +
              (∑ e ∈ G.graph.edgeFinset.filter (· ∈ E_br_suf t),
                G.cost e / (G.edgeLoad σ e : ℝ)) := by
        have hdisj_sd :
            Disjoint (P_br_pre t).edges.toFinset
              ((G.graph.edgeFinset.filter (· ∈ E_br_suf t)) \ (P_br_pre t).edges.toFinset) :=
          disjoint_sdiff_self_right
        rw [← union_sdiff_self_eq_union, sum_union hdisj_sd]
        have hsd := sum_le_sum_of_subset_of_nonneg
          (sdiff_subset (s := G.graph.edgeFinset.filter (· ∈ E_br_suf t))
            (t := (P_br_pre t).edges.toFinset))
          (fun e _ _ ↦ hnn e)
        linarith
      linarith
    have halg :
        (M : ℝ) * (G.playerCost σ i - ∑ e ∈ E_ext, G.cost e) +
            (∑ t ∈ range K,
              ((D t).card : ℝ) *
                (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
            (∑ t ∈ range K,
              ((D t).card : ℝ) *
                (G.playerCost σ (q t) -
                  ∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) =
          -((M : ℝ)) * (∑ e ∈ E_ext, G.cost e) +
            (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t))) +
            (∑ t ∈ range K,
              (2 * ((D t).card : ℝ)) *
                (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) := by
      have hrw1 :
          (M : ℝ) * G.playerCost σ i = ∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ i := by
        rw [hM_cast, sum_mul]
      have hcomb :
          (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ i) +
              (∑ t ∈ range K,
                ((D t).card : ℝ) *
                  (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
              (∑ t ∈ range K,
                ((D t).card : ℝ) *
                  (G.playerCost σ (q t) -
                    ∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) =
            (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t))) +
              (∑ t ∈ range K,
                (2 * ((D t).card : ℝ)) *
                  (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) := by
        rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun t _ ↦ ?_
        ring
      linarith
    linarith [hsplit, h1, h2, h3, halg]
  have hrhs_expand :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) +
              (harmonicSum (M + 1) - 1) *
                (if e ∈ E_ext then (1 : ℝ) else 0) +
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)) +
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0)))) =
        (∑ e ∈ G.graph.edgeFinset,
            G.cost e *
              (((if e ∈ G.pathEdgeFinset (σ i) \ E_ext then (M : ℝ) else 0) +
                  (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ))) +
          ((harmonicSum (M + 1) - 1) * (∑ e ∈ E_ext, G.cost e)) +
          (∑ h ∈ range K_L,
            harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
          (∑ h ∈ range K_R,
            harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) := by
    rw [← hsum_ext, ← hsum_QL, ← hsum_QR,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hrhs_expand] at hsum_le
  linarith [hsum_le, hsum_stay_rev]

omit [Fintype Player] [DecidableEq Player] in
private lemma indexedWing_connector_cost_le_pf
    (m : ℕ) (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    {α j_L j_R K_W : ℕ} (hj_R : j_R ≤ m)
    (hval : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j_L j_R)
    (idx : ℕ → ℕ)
    (hidx_mem : ∀ h < K_W, idx h ∈ Ico j_L j_R)
    (hidx_inj : ∀ ⦃h₁ h₂ : ℕ⦄, h₁ < K_W → h₂ < K_W → idx h₁ = idx h₂ → h₁ = h₂)
    (D_W : ℕ → Finset Player)
    (hKW_le : K_W ≤ ∑ t ∈ range K_W, (D_W t).card)
    (w_conn : ℕ → ℝ)
    (hw_nn : ∀ h < K_W, 0 ≤ w_conn h)
    (hw_le : ∀ h < K_W, w_conn h ≤ c_step (idx h)) :
    (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) ≤
      ((∑ t ∈ range K_W, (D_W t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) := by
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let M_W : ℕ := ∑ t ∈ range K_W, (D_W t).card
  let F_act := (range K_W).filter fun h ↦ idx h ∈ Ref
  have hconn_filt :
      (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) ≤
        ∑ h ∈ F_act, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h) := by
    have hsplit :
        (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) =
          ∑ h ∈ range K_W,
            if idx h ∈ Ref then harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h
            else 0 := by
      refine sum_congr rfl fun h hh ↦ ?_
      have hlt : h < K_W := mem_range.mp hh
      by_cases href : idx h ∈ Ref
      · simp [href]
      · simp only [href, ↓reduceIte]
        have hlt_m : idx h < m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt)).2 hj_R
        have hnot_pos : ¬ (0 < c_step (idx h)) := fun hp ↦
          href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
        have hc0 : c_step (idx h) = 0 :=
          le_antisymm (le_of_not_gt hnot_pos) (hc_nn (idx h) hlt_m)
        have hw0 : w_conn h = 0 :=
          le_antisymm ((hw_le h hlt).trans_eq hc0) (hw_nn h hlt)
        rw [hw0, mul_zero]
    rw [hsplit, ← sum_filter]
    refine sum_le_sum fun h hh ↦ ?_
    have hlt : h < K_W := mem_range.mp (mem_of_mem_filter _ hh)
    exact mul_le_mul_of_nonneg_left (hw_le h hlt) (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (α - 1) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hrK, href⟩
    have hico := hidx_mem h (mem_range.mp hrK)
    have hcls2 : cls (idx h) + 2 ≤ α := hval.2.1 (idx h) (mem_inter.mpr ⟨hico, href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun h ↦ harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h))] at hconn_filt
  have hconn_fib :
      (∑ β ∈ range (α - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = β),
            harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
        (M_W : ℝ) *
          (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun β _ ↦ ?_
    let F_β := F_act.filter fun x ↦ cls (idx x) = β
    have h1 :
        (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
          (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card)) * (256 : ℝ) ^ (β + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun h hh ↦ ?_
      rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp hFact with ⟨_, href⟩
      rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
      have hone_c : 1 ≤ c_step (idx h) := hc_one (idx h) (mem_range.mp hrm) hpos_c
      have hlt_256 := (dyadicClass256_spec hone_c).2
      change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
      rw [hcls_eq] at hlt_256
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
    have hFβ_sub : F_β ⊆ range K_W := (filter_subset _ _).trans (filter_subset _ _)
    have hFβ_card_le : F_β.card ≤ M_W :=
      ((card_le_card hFβ_sub).trans_eq (card_range K_W)).trans hKW_le
    have h2 := sum_harmonicSum_tail_le_mul_sq_of_le_sum (fun t ↦ (D_W t).card) F_β
      hFβ_sub hFβ_card_le
    have hcard_le :
        F_β.card ≤ (((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card := by
      have himg_sub :
          F_β.image idx ⊆ ((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β := by
        intro s hs
        rcases mem_image.mp hs with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨hrK, href⟩
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem x (mem_range.mp hrK), href⟩, hcls_eq⟩
      have hinj_on : Set.InjOn idx (↑F_β : Set ℕ) := by
        intro x₁ hx₁ x₂ hx₂ heq
        exact hidx_inj (mem_range.mp (hFβ_sub hx₁)) (mem_range.mp (hFβ_sub hx₂)) heq
      rw [← card_image_of_injOn hinj_on]
      exact card_le_card himg_sub
    have hH_sq_le :
        (harmonicSum F_β.card) ^ 2 ≤
          (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (harmonicSum_nonneg F_β.card) (harmonicSum_mono hcard_le)
    have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := pow_nonneg (by norm_num) _
    have hMW_nn : (0 : ℝ) ≤ (M_W : ℝ) := Nat.cast_nonneg M_W
    have hle_prod := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le hMW_nn)) hpow_β
    exact h1.trans (by linarith)
  have hbud :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  exact hconn_filt.trans
    (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud (Nat.cast_nonneg M_W)))

private lemma solo_abandon_or_neighbor_payment_ge_finset
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V)) {σ_fr : G.Profile} {i q_nb : Player}
    (hq_ne : q_nb ≠ i)
    (hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base)
    (E_ext : Finset (Sym2 V))
    (hExt_not_base : ∀ e ∈ E_ext, e ∉ E_base)
    (W_nb : G.graph.Walk (G.src i) (G.src q_nb))
    (hWnb_base : ∀ e ∈ W_nb.edges, e ∈ E_base) :
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr) ∨
    G.playerCost σ_fr i - G.playerCost σ_fr q_nb ≤ G.walkEdgeCost W_nb := by
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    (W_nb.append
      (G.castDstWalk ((hmulticast q_nb).trans (hmulticast i).symm) (σ_fr q_nb).1)).toPath
  let τ_ab : G.Profile := Function.update σ_fr i p_ab
  have hτ_ab_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq
      · exact hWnb_base e hQ
      · exact hother_base q_nb hq_ne e ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq)
    · dsimp only [τ_ab] at he
      rw [Function.update_of_ne hpi] at he
      exact hother_base p hpi e he
  have hτ_ab_zero : ∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0 := by
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep
    exact hExt_not_base e he (hτ_ab_base p e hep)
  by_cases habandon : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
  · exact Or.inl ⟨τ_ab, hτ_ab_base, hτ_ab_zero, habandon⟩
  · refine Or.inr ?_
    have hpot_ge : G.rosenthalPotential σ_fr ≤ G.rosenthalPotential τ_ab :=
      le_of_not_gt habandon
    have hpc_le_ab : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
        G.playerCost τ_ab i - G.playerCost σ_fr i at hex
      linarith
    have hsub_ab :
        G.pathEdgeFinset (τ_ab i) ⊆
          W_nb.edges.toFinset ∪ G.pathEdgeFinset (σ_fr q_nb) := by
      intro e he
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq
      · exact mem_union_left _ (List.mem_toFinset.mpr hQ)
      · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq)
    have hwalk_sub_edge :
        ∀ {x y : V} (w : G.graph.Walk x y), w.edges.toFinset ⊆ G.graph.edgeFinset := by
      intro x y w e he
      exact G.graph.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hpoint_ab :
        ∀ e ∈ G.pathEdgeFinset (τ_ab i),
          G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
            (if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
              (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then
                G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) := by
      intro e he
      have hl_ab_pos : 0 < G.edgeLoad τ_ab e := G.edgeLoad_pos_of_mem he
      by_cases heq₀ : e ∈ G.pathEdgeFinset (σ_fr q_nb)
      · have hl_ge : G.edgeLoad σ_fr e ≤ G.edgeLoad τ_ab e := by
          apply card_le_card
          intro p hp
          rw [mem_filter] at hp ⊢
          refine ⟨mem_univ p, ?_⟩
          by_cases hpi : p = i
          · rwa [hpi]
          · dsimp only [τ_ab]; rw [Function.update_of_ne hpi]; exact hp.2
        have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ_fr e : ℝ) :=
          Nat.cast_pos.mpr (card_pos.mpr ⟨q_nb, mem_filter.mpr ⟨mem_univ q_nb, heq₀⟩⟩)
        have hdiv_le :
            G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
          div_le_div_of_nonneg_left (G.cost_nonneg e) hl_σ_pos (by exact_mod_cast hl_ge)
        have hQ_nn : 0 ≤ (if e ∈ W_nb.edges.toFinset then G.cost e else 0) := by
          split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
        simp only [heq₀, ↓reduceIte]
        linarith
      · have heQ : e ∈ W_nb.edges.toFinset :=
          (mem_union.mp (hsub_ab he)).resolve_right heq₀
        have hdiv1 : G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e := by
          have h1r : (1 : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ab_pos
          calc G.cost e / (G.edgeLoad τ_ab e : ℝ)
              ≤ G.cost e / 1 :=
                div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
            _ = G.cost e := div_one _
        simp only [heQ, heq₀, ↓reduceIte, add_zero]
        exact hdiv1
    have hpc_ab_upper :
        G.playerCost τ_ab i ≤ G.walkEdgeCost W_nb + G.playerCost σ_fr q_nb := by
      unfold ShapleyNetworkGame.playerCost
      calc (∑ e ∈ G.pathEdgeFinset (τ_ab i), G.cost e / (G.edgeLoad τ_ab e : ℝ))
          ≤ ∑ e ∈ G.pathEdgeFinset (τ_ab i),
              ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum hpoint_ab
        _ ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
              (fun e _ _ ↦ by
                apply add_nonneg
                · split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
                · split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg (G.edgeLoad σ_fr e)); exact le_rfl])
        _ = G.walkEdgeCost W_nb +
              ∑ e ∈ G.pathEdgeFinset (σ_fr q_nb), G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            rw [sum_add_distrib]
            congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (hwalk_sub_edge W_nb)]
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ_fr q_nb))]
    linarith

/-- **Scheduled Prefix-Free All-Scale (`1 ≤ K_L + K_R < n`) Simultaneous Two-Wing Abandon-or-Absorb
Theorem**:
Eliminates **both** `walkEdgeCost W_pre ≤ 2 * walkEdgeCost W_mid` and `25 ≤ K_L + K_R` from
`scheduled_twoWing_steinerBranch_sharedPay_abandon_or_absorb`, and allows arbitrary non-contiguous
external edge sets `E_ext ⊆ pathEdgeFinset (σ_act i)` outside `E_base` together with the relaxed
cross-wing branch-prefix shared-payment cap `≤ (1 / 8) * (∑ e ∈ E_ext, cost e)`. For **every**
`1 ≤ K_L + K_R < Fintype.card Player` (even a 1-neighbor ball `K_L + K_R = 1`!) and every `α ≥ 2`
with `256^α ≤ ∑ e ∈ E_ext, cost e`, freezing `i = a (j₀ % n)` guarantees **either**:
1. solo abandonment of `E_ext` back to load `0` inside `E_base` lowering `Φ`, **or**
2. simultaneous two-wing absorption emptying every `⋃_{t < K_L + K_R} D t`-exclusive Steiner
   super-edge across both wings to load `0` with strict potential drop
   `Φ(τ_abs) - Φ(σ_act) < -(11 / 64) * M * (∑ e ∈ E_ext, cost e)`. -/
theorem scheduled_prefixFree_twoWing_abandon_or_absorb
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V)) (m : ℕ) (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < m, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₀ K_L K_R : ℕ} (hα : 2 ≤ α)
    (hKL_le : K_L ≤ j₀) (hjKR_le : j₀ + K_R ≤ m)
    (hK1 : 1 ≤ K_L + K_R) (hK_lt : K_L + K_R < Fintype.card Player)
    (hval_L : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α (j₀ - K_L) j₀)
    (hval_R : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₀ (j₀ + K_R))
    (σ_act : G.Profile)
    (hact_other_base : ∀ p : Player, p ≠ a (j₀ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base)
    (E_ext : Finset (Sym2 V))
    (hExt_sub : E_ext ⊆ G.pathEdgeFinset (σ_act (a (j₀ % Fintype.card Player))))
    (hExt_not_base : ∀ e ∈ E_ext, e ∉ E_base)
    (hExt_cls : (256 : ℝ) ^ α ≤ ∑ e ∈ E_ext, G.cost e) :
    let n := Fintype.card Player
    let i := a (j₀ % n)
    let K := K_L + K_R
    let q_L : ℕ → Player := fun t ↦ a (((j₀ - 1) - t) % n)
    let q_R : ℕ → Player := fun u ↦ a (((j₀ + u) + 1) % n)
    let q : ℕ → Player := twoWingAnchor q_L q_R K_L
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ σ_fr : G.Profile,
      G.BaseConfinedExcept E_base i σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base i σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      ∀ (w_br : ℕ → V)
        (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
        (E_br_suf : ℕ → Finset (Sym2 V))
        (D : ℕ → Finset Player)
        (P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t)),
        K_L ≤ (∑ t ∈ range K_L, (D t).card) →
        K_R ≤ (∑ u ∈ range K_R, (D (K_L + u)).card) →
        (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂)) →
        (∀ t < K, i ∉ D t) →
        (∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (q t))) →
        (∀ t < K, G.pathEdgeFinset (σ_fr (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t) →
        (∀ t < K,
          (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
            (1 / 8 : ℝ) * (∑ e ∈ E_ext, G.cost e)) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
          E_br_suf t ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) →
        ∃ τ_abs : G.Profile,
          (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
            e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i)) ∧
          (∀ e : Sym2 V,
            (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
            (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
              e ∉ (P_in t ht p hp).edges.toFinset) →
            (∀ t < K, e ∉ (P_br_pre t).edges.toFinset) →
            (∀ s < m, e ∉ (Q_step s).edges.toFinset) →
            e ∉ G.pathEdgeFinset (σ_act i) →
            G.edgeLoad τ_abs e = 0) ∧
          G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
            -(11 / 64 : ℝ) * ((∑ t ∈ range K, (D t).card : ℕ) : ℝ) *
              (∑ e ∈ E_ext, G.cost e)) := by
  intro n i K q_L q_R q
  have hcard : 0 < Fintype.card Player := by omega
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hmod_ne_of_lt :
      ∀ {x y : ℕ}, x < y → y - x < Fintype.card Player →
        a (x % Fintype.card Player) ≠ a (y % Fintype.card Player) := by
    intro x y hxy hdiff heq
    have hmod := hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hd1 := Nat.div_add_mod y (Fintype.card Player)
    have hd2 := Nat.div_add_mod x (Fintype.card Player)
    rw [← hmod] at hd1
    have hle_div : x / Fintype.card Player ≤ y / Fintype.card Player :=
      Nat.div_le_div_right (Nat.le_of_lt hxy)
    rcases eq_or_lt_of_le hle_div with hdiv_eq | hdiv_lt
    · rw [← hdiv_eq] at hd1; omega
    · have hmul :
          Fintype.card Player * (x / Fintype.card Player + 1) ≤
            Fintype.card Player * (y / Fintype.card Player) :=
        Nat.mul_le_mul_left _ hdiv_lt
      have hexp :
          Fintype.card Player * (x / Fintype.card Player + 1) =
            Fintype.card Player * (x / Fintype.card Player) + Fintype.card Player := by ring
      omega
  have hqL_ne_i : ∀ t < K_L, q_L t ≠ i := by
    intro t ht; exact hmod_ne_of_lt (by omega) (by omega)
  have hqR_ne_i : ∀ u < K_R, q_R u ≠ i := by
    intro u hu; exact Ne.symm (hmod_ne_of_lt (by omega) (by omega))
  obtain ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, hsole_fr⟩ :=
    G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_other_base
  have hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base :=
    hbc_fr.2
  have hExt_fr : E_ext ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hExt_sub
  have hload1_fr : ∀ e ∈ E_ext, G.edgeLoad σ_fr e = 1 :=
    fun e he ↦ hsole_fr e (hExt_sub he) (hExt_not_base e he)
  have hstep_le_pow :
      ∀ {s : ℕ} (hsm : s < m) (hcls_s : (s ∈ Ref → cls s + 2 ≤ α)),
        G.walkEdgeCost (Q_step s) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro s hsm hcls_s
    have h1 := hQ_cost s hsm
    by_cases hpos_s : 0 < c_step s
    · have href_s : s ∈ Ref := mem_filter.mpr ⟨mem_range.mpr hsm, hpos_s⟩
      have hcls2 := hcls_s href_s
      have hone_s : 1 ≤ c_step s := hc_one s hsm hpos_s
      have hlt_pow : c_step s < (256 : ℝ) ^ (cls s + 1) := (dyadicClass256_spec hone_s).2
      have hpow_le : (256 : ℝ) ^ (cls s + 1) ≤ (256 : ℝ) ^ (α - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
        have hα1 : α = (α - 1) + 1 := by omega
        conv_rhs => rw [hα1, pow_succ]
        ring
      linarith
    · have hc0 : c_step s ≤ 0 := le_of_not_gt hpos_s
      have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
      linarith
  have hleft_or_hom :
      (∃ τ_ab : G.Profile,
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
        (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
        G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
      (∀ t < K_L,
        G.playerCost σ_fr i - G.playerCost σ_fr (q_L t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    by_cases hKL_pos : 0 < K_L
    · have hj0_pos : 1 ≤ j₀ := by omega
      have hidx_eq : ((j₀ - 1) + 1) = j₀ := by omega
      let W_nbL : G.graph.Walk (G.src i) (G.src (q_L 0)) :=
        (G.castDstWalk (congrArg (fun x ↦ G.src (a (x % Fintype.card Player))) hidx_eq)
          (Q_step (j₀ - 1))).reverse
      have hWnbL_edges : W_nbL.edges.toFinset = (Q_step (j₀ - 1)).edges.toFinset := by
        ext e; simp [W_nbL, G.castDstWalk_edges, Walk.edges_reverse]
      have hWnbL_base : ∀ e ∈ W_nbL.edges, e ∈ E_base := by
        intro e he
        have hm := List.mem_toFinset.mp (hWnbL_edges ▸ List.mem_toFinset.mpr he)
        exact hQ_base (j₀ - 1) (by omega) e hm
      rcases G.solo_abandon_or_neighbor_payment_ge_finset hmulticast E_base (hqL_ne_i 0 hKL_pos)
          hother_base E_ext hExt_not_base W_nbL hWnbL_base with
        ⟨τ_ab, h1, h2, hlt⟩ | hgeL
      · exact Or.inl ⟨τ_ab, h1, h2, lt_of_lt_of_le hlt hpot_fr_le⟩
      · refine Or.inr fun t ht ↦ ?_
        have hWnbL_ec : G.walkEdgeCost W_nbL = G.walkEdgeCost (Q_step (j₀ - 1)) := by
          unfold walkEdgeCost; rw [hWnbL_edges]
        have hcostL : G.walkEdgeCost W_nbL ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          rw [hWnbL_ec]
          refine hstep_le_pow (by omega) fun href ↦ ?_
          exact hval_L.2.1 (j₀ - 1) (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩)
        have hval_subL : IsValidHarmonicRange Ref cls α (j₀ - 1 - t) (j₀ - 1) :=
          isValidHarmonicRange_sub Ref cls α (by omega) (by omega) (by omega) hval_L
        have hne_frL :
            ∀ x ≤ (j₀ - 1) - (j₀ - 1 - t),
              a (((j₀ - 1 - t) + x) % Fintype.card Player) ≠ i :=
          fun x hx ↦ hmod_ne_of_lt (by omega) (by omega)
        have habsL :=
          G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
            hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
            (j_L := j₀ - 1 - t) (j_R := j₀ - 1) (by omega) (by omega) hne_frL hval_subL
        change |G.playerCost σ_fr (q_L t) - G.playerCost σ_fr (q_L 0)| ≤
          (256 : ℝ) ^ α / 32 at habsL
        linarith [(abs_le.mp habsL).1]
    · exact Or.inr fun t ht ↦ False.elim (by omega)
  rcases hleft_or_hom with hab_L | hhom_L
  · exact Or.inl hab_L
  have hright_or_hom :
      (∃ τ_ab : G.Profile,
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
        (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
        G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
      (∀ u < K_R,
        G.playerCost σ_fr i - G.playerCost σ_fr (q_R u) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    by_cases hKR_pos : 0 < K_R
    · let W_nbR : G.graph.Walk (G.src i) (G.src (q_R 0)) := Q_step j₀
      have hWnbR_base : ∀ e ∈ W_nbR.edges, e ∈ E_base :=
        fun e he ↦ hQ_base j₀ (by omega) e he
      rcases G.solo_abandon_or_neighbor_payment_ge_finset hmulticast E_base (hqR_ne_i 0 hKR_pos)
          hother_base E_ext hExt_not_base W_nbR hWnbR_base with
        ⟨τ_ab, h1, h2, hlt⟩ | hgeR
      · exact Or.inl ⟨τ_ab, h1, h2, lt_of_lt_of_le hlt hpot_fr_le⟩
      · refine Or.inr fun u hu ↦ ?_
        have hcostR : G.walkEdgeCost W_nbR ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          refine hstep_le_pow (by omega) fun href ↦ ?_
          exact hval_R.2.1 j₀ (mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, href⟩)
        have hval_subR : IsValidHarmonicRange Ref cls α (j₀ + 1) ((j₀ + 1) + u) :=
          isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ u) (by omega) hval_R
        have hne_frR :
            ∀ x ≤ ((j₀ + 1) + u) - (j₀ + 1),
              a (((j₀ + 1) + x) % Fintype.card Player) ≠ i :=
          fun x hx ↦ Ne.symm (hmod_ne_of_lt (by omega) (by omega))
        have habsR :=
          G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
            hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
            (j_L := j₀ + 1) (j_R := (j₀ + 1) + u) (by omega) (by omega) hne_frR hval_subR
        change |G.playerCost σ_fr (q_R 0) -
          G.playerCost σ_fr (a (((j₀ + 1) + u) % Fintype.card Player))| ≤
          (256 : ℝ) ^ α / 32 at habsR
        have hqR_eq : a (((j₀ + 1) + u) % Fintype.card Player) = q_R u := by
          dsimp only [q_R, n]; congr 2; omega
        rw [hqR_eq] at habsR
        linarith [(abs_le.mp habsR).2]
    · exact Or.inr fun u hu ↦ False.elim (by omega)
  rcases hright_or_hom with hab_R | hhom_R
  · exact Or.inl hab_R
  refine Or.inr ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, ?_⟩
  intro w_br P_br_pre E_br_suf D P_in hKL_sum hKR_sum hD_disj hi_not_D hbr_pre_sub hqt_decomp
    hbr_pay_le hin_sub hsuf_sub hin_disj
  have hhom_all :
      ∀ t < K, G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro t ht
    dsimp only [q, twoWingAnchor]
    split_ifs with htL
    · exact hhom_L t htL
    · exact hhom_R (t - K_L) (by omega)
  let Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h)
    | 0 =>
      if hj : 1 ≤ j₀ then
        G.castBothWalk_pf rfl
          (show G.src (a (((j₀ - 1) + 1) % Fintype.card Player)) = G.tourChainVertex i q_L 0 from
            congrArg (fun x ↦ G.src (a (x % Fintype.card Player))) (by omega : (j₀ - 1) + 1 = j₀))
          (Q_step (j₀ - 1))
      else
        G.castBothWalk_pf rfl
          (show G.tourChainVertex i q_L 1 = G.tourChainVertex i q_L 0 from
            congrArg (fun x ↦ G.src (a (x % Fintype.card Player))) (by omega : j₀ - 1 - 0 = j₀))
          Walk.nil
    | h' + 1 =>
      if hj : h' + 1 < j₀ then
        G.castBothWalk_pf rfl
          (show G.src (a (((j₀ - 1 - (h' + 1)) + 1) % Fintype.card Player)) =
              G.tourChainVertex i q_L (h' + 1) from
            congrArg (fun x ↦ G.src (a (x % Fintype.card Player)))
              (by omega : (j₀ - 1 - (h' + 1)) + 1 = j₀ - 1 - h'))
          (Q_step (j₀ - 1 - (h' + 1)))
      else
        G.castBothWalk_pf rfl
          (show G.tourChainVertex i q_L (h' + 2) = G.tourChainVertex i q_L (h' + 1) from
            congrArg (fun x ↦ G.src (a (x % Fintype.card Player)))
              (by omega : j₀ - 1 - (h' + 1) = j₀ - 1 - h'))
          Walk.nil
  let Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h)
    | 0 => (Q_step j₀).reverse
    | h' + 1 => (Q_step (j₀ + (h' + 1))).reverse
  have hQL_edges :
      ∀ h < K_L, (Q_L h).edges.toFinset = (Q_step (j₀ - 1 - h)).edges.toFinset := by
    intro h hh
    cases h with
    | zero =>
      have hj : 1 ≤ j₀ := by omega
      dsimp only [Q_L]
      rw [dite_eq_left_of_eq_true (eq_true hj), Nat.sub_zero]; erw [G.castBothWalk_edges_pf]; rfl
    | succ h' =>
      have hj : h' + 1 < j₀ := by omega
      dsimp only [Q_L]
      rw [dite_eq_left_of_eq_true (eq_true hj)]; erw [G.castBothWalk_edges_pf]; rfl
  have hQR_edges :
      ∀ h < K_R, (Q_R h).edges.toFinset = (Q_step (j₀ + h)).edges.toFinset := by
    intro h _
    have hrev_fs : ∀ {x y : V} (P : G.graph.Walk x y),
        P.reverse.edges.toFinset = P.edges.toFinset := by
      intro x y P; ext e; simp [Walk.edges_reverse]
    cases h with
    | zero => exact hrev_fs (Q_step j₀)
    | succ h' => exact hrev_fs (Q_step (j₀ + (h' + 1)))
  have hQL_cost :
      ∀ h < K_L, G.walkEdgeCost (Q_L h) = G.walkEdgeCost (Q_step (j₀ - 1 - h)) := by
    intro h hh; unfold walkEdgeCost; rw [hQL_edges h hh]
  have hQR_cost :
      ∀ h < K_R, G.walkEdgeCost (Q_R h) = G.walkEdgeCost (Q_step (j₀ + h)) := by
    intro h hh; unfold walkEdgeCost; rw [hQR_edges h hh]
  have hdst_all : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i :=
    fun _ _ p _ ↦ (hmulticast p).trans (hmulticast i).symm
  let τ_abs := G.twoWingSteinerAbsorbProfile σ_fr
    (Walk.nil : G.graph.Walk (G.src i) (G.src i))
    (Walk.nil : G.graph.Walk (G.src i) (G.src i))
    (σ_fr i).1 K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
  let M : ℕ := ∑ t ∈ range K, (D t).card
  have hσ_fr_i_edges : (σ_fr i).1.edges.toFinset = G.pathEdgeFinset (σ_fr i) := by
    ext e; simp [ShapleyNetworkGame.pathEdgeFinset]
  have hτ_supp :
      ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
        e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i) := by
    have hQL_safe :
        ∀ h < K_L, ∀ e ∈ (Q_L h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
      intro h hh e he
      have hm := List.mem_toFinset.mp ((hQL_edges h hh) ▸ List.mem_toFinset.mpr he)
      exact Or.inr (hQ_base (j₀ - 1 - h) (by omega) e hm)
    have hQR_safe :
        ∀ h < K_R, ∀ e ∈ (Q_R h).edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
      intro h hh e he
      have hm := List.mem_toFinset.mp ((hQR_edges h hh) ▸ List.mem_toFinset.mpr he)
      exact Or.inr (hQ_base (j₀ + h) (by omega) e hm)
    have hconf := G.eoptConfined_twoWingSteinerAbsorbProfile E_base σ_fr
      Walk.nil Walk.nil (σ_fr i).1 K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
      (by simp) (by simp) (by rw [hσ_fr_i_edges])
      hbr_pre_sub hin_sub hQL_safe hQR_safe
    intro p e he
    rcases hconf p e he with ⟨q', hq'⟩ | hbase
    · by_cases hq'i : q' = i
      · subst hq'i; rw [hbc_fr.1] at hq'; exact Or.inr hq'
      · exact Or.inl (hother_base q' hq'i e hq')
    · exact Or.inl hbase
  have hτ_zero :
      ∀ e : Sym2 V,
        (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          e ∉ (P_in t ht p hp).edges.toFinset) →
        (∀ t < K, e ∉ (P_br_pre t).edges.toFinset) →
        (∀ s < m, e ∉ (Q_step s).edges.toFinset) →
        e ∉ G.pathEdgeFinset (σ_act i) →
        G.edgeLoad τ_abs e = 0 := by
    intro e hexcl hnin hnbr hnQ hni
    have hnQL : ∀ h < K_L, e ∉ (Q_L h).edges.toFinset := by
      intro h hh; rw [hQL_edges h hh]; exact hnQ (j₀ - 1 - h) (by omega)
    have hnQR : ∀ h < K_R, e ∉ (Q_R h).edges.toFinset := by
      intro h hh; rw [hQR_edges h hh]; exact hnQ (j₀ + h) (by omega)
    have hnsuf : e ∉ (σ_fr i).1.edges.toFinset := by
      rw [hσ_fr_i_edges, hbc_fr.1]; exact hni
    exact G.twoWingSteinerAbsorb_edgeLoad_eq_zero σ_fr
      Walk.nil Walk.nil (σ_fr i).1 K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
      hexcl hnin hnbr hnQL hnQR (by simp) (by simp) hnsuf
  have habs := G.rosenthalPotential_prefixFreeTwoWingAbsorb_sub_le σ_fr E_ext hExt_fr hload1_fr
    K_L K_R q_L q_R Q_L Q_R w_br P_br_pre E_br_suf D hdst_all P_in hD_disj hi_not_D
    hbr_pre_sub hqt_decomp hin_sub hsuf_sub hin_disj
  have hM_split :
      M = (∑ t ∈ range K_L, (D t).card) + ∑ u ∈ range K_R, (D (K_L + u)).card := by
    dsimp only [M, K]
    exact sum_range_add (fun t ↦ (D t).card) K_L K_R
  have hM_ge_K : K ≤ M := by
    rw [hM_split]
    exact Nat.add_le_add hKL_sum hKR_sum
  have hM_ge_1 : 1 ≤ M := le_trans hK1 hM_ge_K
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
    Nat.cast_sum (range K) (fun t ↦ (D t).card)
  have hM_split_cast :
      (M : ℝ) =
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) +
          ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) := by
    exact_mod_cast hM_split
  let C_ext : ℝ := ∑ e ∈ E_ext, G.cost e
  have hC_ext_pos : 0 < C_ext :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hExt_cls
  have hterm_ear :
      -((M : ℝ) + 1 - harmonicSum (M + 1)) * C_ext ≤
        -(1 / 2 : ℝ) * (M : ℝ) * C_ext := by
    have hhalf := harmonicSum_succ_sub_one_le_half M
    have hcoef : -((M : ℝ) + 1 - harmonicSum (M + 1)) ≤ -(1 / 2 : ℝ) * (M : ℝ) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef (le_of_lt hC_ext_pos)
    linarith
  have hterm_gap :
      (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t))) ≤
        (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    calc (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
          refine sum_le_sum fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left (hhom_all t (mem_range.mp ht)) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
          rw [← sum_mul, ← hM_cast]
  have hterm_rev :
      (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) ≤
        (M : ℝ) * ((1 / 4 : ℝ) * C_ext) := by
    calc (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((1 / 4 : ℝ) * C_ext) := by
          refine sum_le_sum fun t ht ↦ ?_
          have h1 := hbr_pay_le t (mem_range.mp ht)
          have h2 : (0 : ℝ) ≤ ((D t).card : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = (M : ℝ) * ((1 / 4 : ℝ) * C_ext) := by
          rw [← sum_mul, ← hM_cast]
  have hterm_QL :
      (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) ≤
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) :=
    indexedWing_connector_cost_le_pf m c_step hc_nn hc_one (by omega) hval_L
      (fun h ↦ j₀ - 1 - h)
      (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun h₁ h₂ hh₁ hh₂ heq ↦ by omega)
      D hKL_sum
      (fun h ↦ G.walkEdgeCost (Q_L h))
      (fun h _ ↦ G.walkEdgeCost_nonneg _)
      (fun h hh ↦ by rw [hQL_cost h hh]; exact hQ_cost (j₀ - 1 - h) (by omega))
  have hterm_QR :
      (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) ≤
        ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) :=
    indexedWing_connector_cost_le_pf m c_step hc_nn hc_one hjKR_le hval_R
      (fun h ↦ j₀ + h)
      (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun h₁ h₂ _ _ heq ↦ by omega)
      (fun u ↦ D (K_L + u)) hKR_sum
      (fun h ↦ G.walkEdgeCost (Q_R h))
      (fun h _ ↦ G.walkEdgeCost_nonneg _)
      (fun h hh ↦ by rw [hQR_cost h hh]; exact hQ_cost (j₀ + h) (by omega))
  have hterm_Q_both :
      (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) ≤
        (M : ℝ) * ((256 : ℝ) ^ α / 32) := by
    rw [hM_split_cast, add_mul]
    exact add_le_add hterm_QL hterm_QR
  have hdrop_act :
      G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
        -(11 / 64 : ℝ) * (M : ℝ) * C_ext := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge_1
    have hpow_le_ext : (M : ℝ) * (256 : ℝ) ^ α ≤ (M : ℝ) * C_ext :=
      mul_le_mul_of_nonneg_left hExt_cls (le_of_lt hM_pos_r)
    have hMC_pos : 0 < (M : ℝ) * C_ext := mul_pos hM_pos_r hC_ext_pos
    change G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr ≤
      -((M : ℝ) + 1 - harmonicSum (M + 1)) * C_ext +
        (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t))) +
        (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) +
        (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) at habs
    linarith [habs, hpot_fr_le, hterm_ear, hterm_gap, hterm_rev, hterm_Q_both,
      hpow_le_ext, hMC_pos]
  exact ⟨τ_abs, hτ_supp, hτ_zero, hdrop_act⟩

end PrefixFreeAllScaleTwoWingAbsorption


/-! ## 2. Base-Frozen Non-Activator Shared-Suffix Equality, Cross-Wing Anchor Payment Gap, and Wrap-Around Wing Truncation -/

section BaseFrozenArborescenceAndCrossWingGap

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private lemma isBaseFrozenLocalMin_playerCost_le_update_pf
    {E_base : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hmin : G.IsBaseFrozenLocalMin E_base i_freeze σ)
    {x : Player} (hx_ne : x ≠ i_freeze)
    (p' : G.graph.Path (G.src x) (G.dst x))
    (hp'_base : ∀ e ∈ G.pathEdgeFinset p', e ∈ E_base) :
    G.playerCost σ x ≤ G.playerCost (Function.update σ x p') x := by
  have hbc : G.BaseConfinedExcept E_base i_freeze σ (Function.update σ x p') := by
    refine ⟨by rw [Function.update_of_ne hx_ne.symm], ?_⟩
    intro p hp_ne e he
    by_cases hpx : p = x
    · subst hpx; rw [Function.update_self] at he; exact hp'_base e he
    · rw [Function.update_of_ne hpx] at he; exact hmin.1 p hp_ne e he
  have hpot := hmin.2 (Function.update σ x p') hbc
  have hex := G.rosenthalPotential_update_sub σ x p'
  linarith

/-- **Base-Frozen Non-Activator Shared-Vertex Suffix Theorem**:
At any `IsBaseFrozenLocalMin E_base i_freeze σ` state, any two non-frozen players `a ≠ i_freeze`
and `b ≠ i_freeze` visiting a common vertex `u` have equal remaining `walkSharedPay` from `u` to
their common destination and share every positive-cost downstream suffix edge! -/
theorem isBaseFrozenLocalMin_shared_vertex_suffix_eq
    {E_base : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hmin : G.IsBaseFrozenLocalMin E_base i_freeze σ)
    {a b : Player} (ha_ne : a ≠ i_freeze) (hb_ne : b ≠ i_freeze)
    (hdst : G.dst a = G.dst b) {u : V}
    (hua : u ∈ (σ a).1.support) (hub : u ∈ (σ b).1.support) :
    G.walkSharedPay σ ((σ a).1.dropUntil u hua) =
        G.walkSharedPay σ ((σ b).1.dropUntil u hub) ∧
      ∀ e ∈ ((σ b).1.dropUntil u hub).edges, 0 < G.cost e → e ∈ G.pathEdgeFinset (σ a) := by
  have hdir :
      ∀ {x y : Player} (hx_ne : x ≠ i_freeze) (hy_ne : y ≠ i_freeze)
        (hxy : G.dst x = G.dst y)
        (hux : u ∈ (σ x).1.support) (huy : u ∈ (σ y).1.support),
        G.walkSharedPay σ ((σ x).1.dropUntil u hux) +
            (∑ e ∈ (((σ y).1.dropUntil u huy).edges.toFinset) \ G.pathEdgeFinset (σ x),
              G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) ≤
          G.walkSharedPay σ ((σ y).1.dropUntil u huy) := by
    intro x y hx_ne hy_ne hxy hux huy
    let Px := (σ x).1.takeUntil u hux
    let Sx := (σ x).1.dropUntil u hux
    let Sy := (σ y).1.dropUntil u huy
    let p' : G.graph.Path (G.src x) (G.dst x) :=
      (Px.append (G.castDstWalk hxy.symm Sy)).toPath
    have hPx_sub : Px.edges.toFinset ⊆ G.pathEdgeFinset (σ x) := by
      intro e he
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ x).1 hux, Walk.edges_append]
      exact List.mem_append_left _ (List.mem_toFinset.mp he)
    have hSy_sub : Sy.edges.toFinset ⊆ G.pathEdgeFinset (σ y) := by
      intro e he
      rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ y).1 huy, Walk.edges_append]
      exact List.mem_append_right _ (List.mem_toFinset.mp he)
    have hsub_p' : G.pathEdgeFinset p' ⊆ Px.edges.toFinset ∪ Sy.edges.toFinset := by
      intro e he
      have h1 : e ∈ (Px.append (G.castDstWalk hxy.symm Sy)).edges :=
        Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p' e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at h1
      rcases h1 with hP | hS
      · exact mem_union_left _ (List.mem_toFinset.mpr hP)
      · exact mem_union_right _ (List.mem_toFinset.mpr hS)
    have hp'_base : ∀ e ∈ G.pathEdgeFinset p', e ∈ E_base := by
      intro e he
      rcases mem_union.mp (hsub_p' he) with hP | hS
      · exact hmin.1 x hx_ne e (hPx_sub hP)
      · exact hmin.1 y hy_ne e (hSy_sub hS)
    have hmin_x := G.isBaseFrozenLocalMin_playerCost_le_update_pf hmin hx_ne p' hp'_base
    have hdev :
        G.playerCost (Function.update σ x p') x ≤
          (∑ e ∈ Px.edges.toFinset, G.marginalPrice σ x e) +
            ∑ e ∈ Sy.edges.toFinset, G.marginalPrice σ x e := by
      rw [G.playerCost_update_eq_sum_marginalPrice]
      calc (∑ e ∈ G.pathEdgeFinset p', G.marginalPrice σ x e)
          ≤ ∑ e ∈ Px.edges.toFinset ∪ Sy.edges.toFinset, G.marginalPrice σ x e :=
            sum_le_sum_of_subset_of_nonneg hsub_p' (fun e _ _ ↦ G.marginalPrice_nonneg σ x e)
        _ ≤ (∑ e ∈ Px.edges.toFinset, G.marginalPrice σ x e) +
              ∑ e ∈ Sy.edges.toFinset, G.marginalPrice σ x e := by
            have hdisj_u :
                Disjoint Px.edges.toFinset (Sy.edges.toFinset \ Px.edges.toFinset) :=
              disjoint_sdiff_self_right
            rw [← union_sdiff_self_eq_union, sum_union hdisj_u]
            have hle_s := sum_le_sum_of_subset_of_nonneg
              (sdiff_subset (s := Sy.edges.toFinset) (t := Px.edges.toFinset))
              (fun e _ _ ↦ G.marginalPrice_nonneg σ x e)
            linarith
    have hPx_eq : (∑ e ∈ Px.edges.toFinset, G.marginalPrice σ x e) = G.walkSharedPay σ Px := by
      unfold walkSharedPay
      refine sum_congr rfl fun e he ↦ ?_
      have hmem : e ∈ G.pathEdgeFinset (σ x) := hPx_sub he
      unfold marginalPrice; simp [hmem]
    have hSy_split :
        (∑ e ∈ Sy.edges.toFinset, G.marginalPrice σ x e) +
            (∑ e ∈ Sy.edges.toFinset \ G.pathEdgeFinset (σ x),
              G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) =
          G.walkSharedPay σ Sy := by
      have hunion_Sy :
          (Sy.edges.toFinset ∩ G.pathEdgeFinset (σ x)) ∪
              (Sy.edges.toFinset \ G.pathEdgeFinset (σ x)) =
            Sy.edges.toFinset := by
        ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hdisj_Sy :
          Disjoint (Sy.edges.toFinset ∩ G.pathEdgeFinset (σ x))
            (Sy.edges.toFinset \ G.pathEdgeFinset (σ x)) :=
        disjoint_inf_sdiff
      have hmp_split :
          (∑ e ∈ Sy.edges.toFinset, G.marginalPrice σ x e) =
            (∑ e ∈ Sy.edges.toFinset ∩ G.pathEdgeFinset (σ x), G.marginalPrice σ x e) +
              ∑ e ∈ Sy.edges.toFinset \ G.pathEdgeFinset (σ x), G.marginalPrice σ x e := by
        rw [← sum_union hdisj_Sy, hunion_Sy]
      have hpay_split :
          G.walkSharedPay σ Sy =
            (∑ e ∈ Sy.edges.toFinset ∩ G.pathEdgeFinset (σ x),
                G.cost e / (G.edgeLoad σ e : ℝ)) +
              ∑ e ∈ Sy.edges.toFinset \ G.pathEdgeFinset (σ x),
                G.cost e / (G.edgeLoad σ e : ℝ) := by
        unfold walkSharedPay
        rw [← sum_union hdisj_Sy, hunion_Sy]
      have hinter :
          (∑ e ∈ Sy.edges.toFinset ∩ G.pathEdgeFinset (σ x), G.marginalPrice σ x e) =
            ∑ e ∈ Sy.edges.toFinset ∩ G.pathEdgeFinset (σ x),
              G.cost e / (G.edgeLoad σ e : ℝ) := by
        refine sum_congr rfl fun e he ↦ ?_
        have hmx := (mem_inter.mp he).2
        unfold marginalPrice; simp [hmx]
      have hsdiff :
          (∑ e ∈ Sy.edges.toFinset \ G.pathEdgeFinset (σ x), G.marginalPrice σ x e) +
              (∑ e ∈ Sy.edges.toFinset \ G.pathEdgeFinset (σ x),
                G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1))) =
            ∑ e ∈ Sy.edges.toFinset \ G.pathEdgeFinset (σ x),
              G.cost e / (G.edgeLoad σ e : ℝ) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun e he ↦ ?_
        rcases mem_sdiff.mp he with ⟨heSy, hnotx⟩
        have hey : e ∈ G.pathEdgeFinset (σ y) := hSy_sub heSy
        have hmp_eq := G.marginalPrice_eq_sub_inv_load_mul_succ hey hnotx
        have hmp_y : G.marginalPrice σ y e = G.cost e / (G.edgeLoad σ e : ℝ) := by
          unfold marginalPrice; simp [hey]
        rw [hmp_eq, hmp_y]; ring
      linarith
    have hpc_x := G.playerCost_eq_takeUntil_add_dropUntil σ x hux
    dsimp only [Px, Sx, Sy] at *
    linarith
  have h1 := hdir ha_ne hb_ne hdst hua hub
  have h2 := hdir hb_ne ha_ne hdst.symm hub hua
  have hterm_nn :
      ∀ {x y : Player} (huy : u ∈ (σ y).1.support),
        ∀ e ∈ (((σ y).1.dropUntil u huy).edges.toFinset) \ G.pathEdgeFinset (σ x),
          0 ≤ G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) := by
    intro x y _ e _
    exact div_nonneg (G.cost_nonneg e) (by positivity)
  have hsum_ab_nn :
      0 ≤ ∑ e ∈ (((σ b).1.dropUntil u hub).edges.toFinset) \ G.pathEdgeFinset (σ a),
        G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) :=
    sum_nonneg (hterm_nn hub)
  have hsum_ba_nn :
      0 ≤ ∑ e ∈ (((σ a).1.dropUntil u hua).edges.toFinset) \ G.pathEdgeFinset (σ b),
        G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) :=
    sum_nonneg (hterm_nn hua)
  refine ⟨by linarith, ?_⟩
  intro e heb hcost_pos
  by_contra hnot_a
  have hmem_sd :
      e ∈ (((σ b).1.dropUntil u hub).edges.toFinset) \ G.pathEdgeFinset (σ a) :=
    mem_sdiff.mpr ⟨List.mem_toFinset.mpr heb, hnot_a⟩
  have heb_path : e ∈ G.pathEdgeFinset (σ b) := by
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ b).1 hub, Walk.edges_append]
    exact List.mem_append_right _ heb
  have hL_pos : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
    Nat.cast_pos.mpr (G.edgeLoad_pos_of_mem heb_path)
  have hpos_term :
      0 < G.cost e / ((G.edgeLoad σ e : ℝ) * ((G.edgeLoad σ e : ℝ) + 1)) :=
    div_pos hcost_pos (by positivity)
  have hsingle_le := single_le_sum
    (f := fun e' ↦ G.cost e' / ((G.edgeLoad σ e' : ℝ) * ((G.edgeLoad σ e' : ℝ) + 1)))
    (hterm_nn hub) hmem_sd
  linarith

/-- **Cross-Wing Two-Sided Anchor Payment Homogenization Bound (`≤ (3 / 32) * 256^α`)**:
At any `IsBaseFrozenLocalMin E_base (a (j₀ % n)) σ` state, **any two** wing anchors `q t₁` and
`q t₂` across **both** the left wing (`t < K_L`) and the right wing (`K_L ≤ t < K_L + K_R`) satisfy
`|playerCost σ (q t₁) - playerCost σ (q t₂)| ≤ (3 / 32) * 256^α` (skipping the frozen player
`a (j₀ % n)` via the two-step `E_base` tour walk `Q_step (j₀ - 1) ⋅ Q_step j₀`)! -/
theorem isBaseFrozenLocalMin_twoWing_anchor_cost_abs_sub_le
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_base : Set (Sym2 V)} {σ : G.Profile}
    (m : ℕ) (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < m, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₀ K_L K_R : ℕ}
    (hKL_le : K_L ≤ j₀) (hjKR_le : j₀ + K_R ≤ m)
    (hK_lt : K_L + K_R < Fintype.card Player)
    (hval_L : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α (j₀ - K_L) j₀)
    (hval_R : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₀ (j₀ + K_R))
    (hmin : G.IsBaseFrozenLocalMin E_base (a (j₀ % Fintype.card Player)) σ) :
    let n := Fintype.card Player
    let q_L : ℕ → Player := fun t ↦ a (((j₀ - 1) - t) % n)
    let q_R : ℕ → Player := fun u ↦ a (((j₀ + u) + 1) % n)
    let q : ℕ → Player := twoWingAnchor q_L q_R K_L
    ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K_L + K_R → t₂ < K_L + K_R →
      |G.playerCost σ (q t₁) - G.playerCost σ (q t₂)| ≤ (3 / 32 : ℝ) * (256 : ℝ) ^ α := by
  intro n q_L q_R q t₁ t₂ ht₁ ht₂
  have hcard : 0 < Fintype.card Player := by omega
  let i := a (j₀ % Fintype.card Player)
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hmod_ne_of_lt :
      ∀ {x y : ℕ}, x < y → y - x < Fintype.card Player →
        a (x % Fintype.card Player) ≠ a (y % Fintype.card Player) := by
    intro x y hxy hdiff heq
    have hmod := hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hd1 := Nat.div_add_mod y (Fintype.card Player)
    have hd2 := Nat.div_add_mod x (Fintype.card Player)
    rw [← hmod] at hd1
    have hle_div : x / Fintype.card Player ≤ y / Fintype.card Player :=
      Nat.div_le_div_right (Nat.le_of_lt hxy)
    rcases eq_or_lt_of_le hle_div with hdiv_eq | hdiv_lt
    · rw [← hdiv_eq] at hd1; omega
    · have hmul :
          Fintype.card Player * (x / Fintype.card Player + 1) ≤
            Fintype.card Player * (y / Fintype.card Player) :=
        Nat.mul_le_mul_left _ hdiv_lt
      have hexp :
          Fintype.card Player * (x / Fintype.card Player + 1) =
            Fintype.card Player * (x / Fintype.card Player) + Fintype.card Player := by ring
      omega
  have hL_hom :
      ∀ t < K_L, |G.playerCost σ (q_L t) - G.playerCost σ (q_L 0)| ≤ (256 : ℝ) ^ α / 32 := by
    intro t ht
    have hval_subL : IsValidHarmonicRange Ref cls α (j₀ - 1 - t) (j₀ - 1) :=
      isValidHarmonicRange_sub Ref cls α (by omega) (by omega) (by omega) hval_L
    have hne_frL :
        ∀ x ≤ (j₀ - 1) - (j₀ - 1 - t), a (((j₀ - 1 - t) + x) % Fintype.card Player) ≠ i :=
      fun x hx ↦ hmod_ne_of_lt (by omega) (by omega)
    exact G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
      hmin m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
      (j_L := j₀ - 1 - t) (j_R := j₀ - 1) (by omega) (by omega) hne_frL hval_subL
  have hR_hom :
      ∀ u < K_R, |G.playerCost σ (q_R 0) - G.playerCost σ (q_R u)| ≤ (256 : ℝ) ^ α / 32 := by
    intro u hu
    have hval_subR : IsValidHarmonicRange Ref cls α (j₀ + 1) ((j₀ + 1) + u) :=
      isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ u) (by omega) hval_R
    have hne_frR :
        ∀ x ≤ ((j₀ + 1) + u) - (j₀ + 1), a (((j₀ + 1) + x) % Fintype.card Player) ≠ i :=
      fun x hx ↦ Ne.symm (hmod_ne_of_lt (by omega) (by omega))
    have habsR :=
      G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
        hmin m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
        (j_L := j₀ + 1) (j_R := (j₀ + 1) + u) (by omega) (by omega) hne_frR hval_subR
    change |G.playerCost σ (q_R 0) -
      G.playerCost σ (a (((j₀ + 1) + u) % Fintype.card Player))| ≤
      (256 : ℝ) ^ α / 32 at habsR
    have hqR_eq : a (((j₀ + 1) + u) % Fintype.card Player) = q_R u := by
      dsimp only [q_R, n]; congr 2; omega
    rwa [hqR_eq] at habsR
  have hstep_le_pow :
      ∀ {s : ℕ} (hsm : s < m) (hcls_s : (s ∈ Ref → cls s + 2 ≤ α)),
        G.walkEdgeCost (Q_step s) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro s hsm hcls_s
    have h1 := hQ_cost s hsm
    by_cases hpos_s : 0 < c_step s
    · have href_s : s ∈ Ref := mem_filter.mpr ⟨mem_range.mpr hsm, hpos_s⟩
      have hcls2 := hcls_s href_s
      have hone_s : 1 ≤ c_step s := hc_one s hsm hpos_s
      have hlt_pow : c_step s < (256 : ℝ) ^ (cls s + 1) := (dyadicClass256_spec hone_s).2
      have hpow_le : (256 : ℝ) ^ (cls s + 1) ≤ (256 : ℝ) ^ (α - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
        have hα1 : α = (α - 1) + 1 := by omega
        conv_rhs => rw [hα1, pow_succ]
        ring
      linarith
    · have hc0 : c_step s ≤ 0 := le_of_not_gt hpos_s
      have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
      linarith
  have hbridge_LR :
      0 < K_L → 0 < K_R →
        |G.playerCost σ (q_L 0) - G.playerCost σ (q_R 0)| ≤ (256 : ℝ) ^ α / 32 := by
    intro hKL_pos hKR_pos
    have hqL0_ne : q_L 0 ≠ i := hmod_ne_of_lt (by omega) (by omega)
    have hqR0_ne : q_R 0 ≠ i := Ne.symm (hmod_ne_of_lt (by omega) (by omega))
    have hidx_eq : ((j₀ - 1) + 1) = j₀ := by omega
    let W_step1 : G.graph.Walk (G.src (q_L 0)) (G.src i) :=
      G.castBothWalk_pf
        (by dsimp only [q_L, n]; exact congrArg (fun x ↦ G.src (a (x % Fintype.card Player))) (by omega))
        (by dsimp only [i]; exact congrArg (fun x ↦ G.src (a (x % Fintype.card Player))) hidx_eq)
        (Q_step (j₀ - 1))
    let W_skip : G.graph.Walk (G.src (q_L 0)) (G.src (q_R 0)) :=
      W_step1.append (Q_step j₀)
    have hW1_edges : W_step1.edges = (Q_step (j₀ - 1)).edges :=
      G.castBothWalk_edges_pf _ _ (Q_step (j₀ - 1))
    have hWskip_base : ∀ e ∈ W_skip.edges, e ∈ E_base := by
      intro e he
      rw [Walk.edges_append, List.mem_append] at he
      rcases he with h1 | h2
      · rw [hW1_edges] at h1; exact hQ_base (j₀ - 1) (by omega) e h1
      · exact hQ_base j₀ (by omega) e h2
    have hWskip_cost : G.walkEdgeCost W_skip ≤ (256 : ℝ) ^ α / 32 := by
      have hsub_u : W_skip.edges.toFinset ⊆
          (Q_step (j₀ - 1)).edges.toFinset ∪ (Q_step j₀).edges.toFinset := by
        intro e he
        have hm := List.mem_toFinset.mp he
        rw [Walk.edges_append, List.mem_append, hW1_edges] at hm
        rcases hm with h1 | h2
        · exact mem_union_left _ (List.mem_toFinset.mpr h1)
        · exact mem_union_right _ (List.mem_toFinset.mpr h2)
      have hdisj_sd :
          Disjoint (Q_step (j₀ - 1)).edges.toFinset
            ((Q_step j₀).edges.toFinset \ (Q_step (j₀ - 1)).edges.toFinset) :=
        disjoint_sdiff_self_right
      have hec_le :
          G.walkEdgeCost W_skip ≤
            G.walkEdgeCost (Q_step (j₀ - 1)) + G.walkEdgeCost (Q_step j₀) := by
        unfold walkEdgeCost
        calc (∑ e ∈ W_skip.edges.toFinset, G.cost e)
            ≤ ∑ e ∈ (Q_step (j₀ - 1)).edges.toFinset ∪ (Q_step j₀).edges.toFinset, G.cost e :=
              sum_le_sum_of_subset_of_nonneg hsub_u (fun e _ _ ↦ G.cost_nonneg e)
          _ ≤ (∑ e ∈ (Q_step (j₀ - 1)).edges.toFinset, G.cost e) +
                (∑ e ∈ (Q_step j₀).edges.toFinset, G.cost e) := by
              rw [← union_sdiff_self_eq_union, sum_union hdisj_sd]
              have hsd := sum_le_sum_of_subset_of_nonneg
                (sdiff_subset (s := (Q_step j₀).edges.toFinset)
                  (t := (Q_step (j₀ - 1)).edges.toFinset))
                (fun e _ _ ↦ G.cost_nonneg e)
              linarith
      have hc1 : G.walkEdgeCost (Q_step (j₀ - 1)) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α :=
        hstep_le_pow (by omega) fun href ↦
          hval_L.2.1 (j₀ - 1) (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩)
      have hc2 : G.walkEdgeCost (Q_step j₀) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α :=
        hstep_le_pow (by omega) fun href ↦
          hval_R.2.1 j₀ (mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, href⟩)
      have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ α := by positivity
      linarith
    have hone_way :
        ∀ {p₁ p₂ : Player} (hp₁_ne : p₁ ≠ i) (hp₂_ne : p₂ ≠ i)
          (W₁₂ : G.graph.Walk (G.src p₁) (G.src p₂)),
          (∀ e ∈ W₁₂.edges, e ∈ E_base) →
          G.playerCost σ p₁ - G.playerCost σ p₂ ≤ G.walkEdgeCost W₁₂ := by
      intro p₁ p₂ hp₁_ne hp₂_ne W₁₂ hW₁₂_base
      let p_dev : G.graph.Path (G.src p₁) (G.dst p₁) :=
        (W₁₂.append
          (G.castDstWalk ((hmulticast p₂).trans (hmulticast p₁).symm) (σ p₂).1)).toPath
      have hp_dev_sub :
          G.pathEdgeFinset p_dev ⊆ W₁₂.edges.toFinset ∪ G.pathEdgeFinset (σ p₂) := by
        intro e he
        have hm := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_dev e).mp he)
        rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hm
        rcases hm with h1 | h2
        · exact mem_union_left _ (List.mem_toFinset.mpr h1)
        · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ p₂) e).mpr h2)
      have hp_dev_base : ∀ e ∈ G.pathEdgeFinset p_dev, e ∈ E_base := by
        intro e he
        rcases mem_union.mp (hp_dev_sub he) with h1 | h2
        · exact hW₁₂_base e (List.mem_toFinset.mp h1)
        · exact hmin.1 p₂ hp₂_ne e h2
      have hle_min := G.isBaseFrozenLocalMin_playerCost_le_update_pf hmin hp₁_ne p_dev hp_dev_base
      rw [G.playerCost_update_eq_sum_marginalPrice] at hle_min
      have hdisj_sd :
          Disjoint (G.pathEdgeFinset (σ p₂))
            (W₁₂.edges.toFinset \ G.pathEdgeFinset (σ p₂)) :=
        disjoint_sdiff_self_right
      have hup :
          (∑ e ∈ G.pathEdgeFinset p_dev, G.marginalPrice σ p₁ e) ≤
            G.walkEdgeCost W₁₂ + G.playerCost σ p₂ := by
        calc (∑ e ∈ G.pathEdgeFinset p_dev, G.marginalPrice σ p₁ e)
            ≤ ∑ e ∈ G.pathEdgeFinset (σ p₂) ∪ W₁₂.edges.toFinset, G.marginalPrice σ p₁ e := by
              rw [union_comm]
              exact sum_le_sum_of_subset_of_nonneg hp_dev_sub
                (fun e _ _ ↦ G.marginalPrice_nonneg σ p₁ e)
          _ = (∑ e ∈ G.pathEdgeFinset (σ p₂), G.marginalPrice σ p₁ e) +
                (∑ e ∈ W₁₂.edges.toFinset \ G.pathEdgeFinset (σ p₂), G.marginalPrice σ p₁ e) := by
              rw [← union_sdiff_self_eq_union, sum_union hdisj_sd]
          _ ≤ G.playerCost σ p₂ + G.walkEdgeCost W₁₂ := by
              have ha :
                  (∑ e ∈ G.pathEdgeFinset (σ p₂), G.marginalPrice σ p₁ e) ≤ G.playerCost σ p₂ := by
                rw [G.playerCost_eq_sum_marginalPrice σ p₂]
                exact sum_le_sum fun e he ↦ G.marginalPrice_le_of_mem p₁ he
              have hb :
                  (∑ e ∈ W₁₂.edges.toFinset \ G.pathEdgeFinset (σ p₂), G.marginalPrice σ p₁ e) ≤
                    G.walkEdgeCost W₁₂ := by
                calc (∑ e ∈ W₁₂.edges.toFinset \ G.pathEdgeFinset (σ p₂), G.marginalPrice σ p₁ e)
                    ≤ ∑ e ∈ W₁₂.edges.toFinset, G.marginalPrice σ p₁ e :=
                      sum_le_sum_of_subset_of_nonneg sdiff_subset
                        (fun e _ _ ↦ G.marginalPrice_nonneg σ p₁ e)
                  _ ≤ ∑ e ∈ W₁₂.edges.toFinset, G.cost e :=
                      sum_le_sum fun e _ ↦ G.marginalPrice_le_cost σ p₁ e
                  _ = G.walkEdgeCost W₁₂ := rfl
              linarith
          _ = G.walkEdgeCost W₁₂ + G.playerCost σ p₂ := add_comm _ _
      linarith
    have hdir1 := hone_way hqL0_ne hqR0_ne W_skip hWskip_base
    have hWrev_base : ∀ e ∈ W_skip.reverse.edges, e ∈ E_base := by
      intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hWskip_base e he
    have hWrev_ec : G.walkEdgeCost W_skip.reverse = G.walkEdgeCost W_skip := by
      unfold walkEdgeCost
      have hset : W_skip.reverse.edges.toFinset = W_skip.edges.toFinset := by
        ext e; simp [Walk.edges_reverse]
      rw [hset]
    have hdir2 := hone_way hqR0_ne hqL0_ne W_skip.reverse hWrev_base
    rw [hWrev_ec] at hdir2
    rw [abs_le]
    refine ⟨by linarith, by linarith⟩
  dsimp only [q, twoWingAnchor]
  have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ α := by positivity
  by_cases ht₁L : t₁ < K_L <;> by_cases ht₂L : t₂ < K_L
  · simp only [ht₁L, ht₂L, ↓reduceIte]
    have h1 := abs_le.mp (hL_hom t₁ ht₁L)
    have h2 := abs_le.mp (hL_hom t₂ ht₂L)
    rw [abs_le]; refine ⟨by linarith, by linarith⟩
  · simp only [ht₁L, ht₂L, ↓reduceIte]
    have h1 := abs_le.mp (hL_hom t₁ ht₁L)
    have h2 := abs_le.mp (hR_hom (t₂ - K_L) (by omega))
    have hb := abs_le.mp (hbridge_LR (by omega) (by omega))
    rw [abs_le]; refine ⟨by linarith, by linarith⟩
  · simp only [ht₁L, ht₂L, ↓reduceIte]
    have h1 := abs_le.mp (hR_hom (t₁ - K_L) (by omega))
    have h2 := abs_le.mp (hL_hom t₂ ht₂L)
    have hb := abs_le.mp (hbridge_LR (by omega) (by omega))
    rw [abs_le]; refine ⟨by linarith, by linarith⟩
  · simp only [ht₁L, ht₂L, ↓reduceIte]
    have h1 := abs_le.mp (hR_hom (t₁ - K_L) (by omega))
    have h2 := abs_le.mp (hR_hom (t₂ - K_L) (by omega))
    rw [abs_le]; refine ⟨by linarith, by linarith⟩

/-- **Wrap-Around Wing Truncation Lemma**:
Whenever a two-sided harmonic ball around `j₀` has total wing span `n ≤ K_L + K_R` (for `2 ≤ n`),
truncating to `K_L' := min K_L (n - 1)` and `K_R' := (n - 1) - K_L'` yields valid sub-intervals
`[j₀ - K_L', j₀]` and `[j₀, j₀ + K_R']` with `1 ≤ K_L' + K_R' = n - 1 < n`, allowing
`scheduled_prefixFree_twoWing_abandon_or_absorb` to absorb **all `n - 1` other players of the
entire game**! -/
lemma wrapAround_wing_truncation
    (Ref : Finset ℕ) (cls : ℕ → ℕ) {α n m j₀ K_L K_R : ℕ}
    (hn2 : 2 ≤ n) (hKL_le : K_L ≤ j₀) (hjKR_le : j₀ + K_R ≤ m)
    (hwrap : n ≤ K_L + K_R)
    (hval_L : IsValidHarmonicRange Ref cls α (j₀ - K_L) j₀)
    (hval_R : IsValidHarmonicRange Ref cls α j₀ (j₀ + K_R)) :
    let K_L' := min K_L (n - 1)
    let K_R' := (n - 1) - K_L'
    K_L' ≤ j₀ ∧
    j₀ + K_R' ≤ m ∧
    1 ≤ K_L' + K_R' ∧
    K_L' + K_R' = n - 1 ∧
    K_L' + K_R' < n ∧
    IsValidHarmonicRange Ref cls α (j₀ - K_L') j₀ ∧
    IsValidHarmonicRange Ref cls α j₀ (j₀ + K_R') := by
  intro K_L' K_R'
  have hKL'_le_KL : K_L' ≤ K_L := Nat.min_le_left _ _
  have hKL'_le_n1 : K_L' ≤ n - 1 := Nat.min_le_right _ _
  have hKR'_le_KR : K_R' ≤ K_R := by
    dsimp only [K_R', K_L']
    by_cases hle : K_L ≤ n - 1
    · rw [Nat.min_eq_left hle]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · exact isValidHarmonicRange_sub Ref cls α (by omega) (by omega) le_rfl hval_L
  · exact isValidHarmonicRange_sub Ref cls α le_rfl (Nat.le_add_right j₀ K_R') (by omega) hval_R

end BaseFrozenArborescenceAndCrossWingGap


/-! ## 3. Tripled-Tour Two-Sided Global Wrap-Around Payment Cap & High-Multiplicity Trajectory Cost Budgets -/

section TripledTourWrapAroundAndTrajectoryBudgets

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- **Tripled-Tour Two-Sided Global Wrap-Around Payment Cap**:
On the tripled tour `m = 3 * n` (`0 < n`), if from **any** middle-copy position `j₀ ∈ [n, 2 * n)`
either the left wing reaches `0` (`leftHarmonicStart Ref cls α j₀ = 0`) or the right wing reaches
`3 * n` (`rightHarmonicEnd (3 * n) Ref cls α j₀ = 3 * n`) at scale `α ≥ 2`, then at **every**
`IsEoptLocalMin E_opt σ` profile, **every** player `p : Player` satisfies
`playerCost σ p ≤ (17 / 256) * 256^α`. -/
theorem tripledTour_twoSided_wrapAround_playerCost_le
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_safe : ∀ e ∈ Q_left.edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_safe : ∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges,
      (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 3 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 3 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_cost_left : G.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1))
    (hQl_cost_right : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1))
    {α j₀ : ℕ} (hα : 2 ≤ α)
    (hjL : Fintype.card Player ≤ j₀) (hjR : j₀ < 2 * Fintype.card Player)
    (hwrap :
      leftHarmonicStart
        ((range (3 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
        (fun s ↦ dyadicClass256 (c_step s)) α j₀ = 0 ∨
      rightHarmonicEnd (3 * Fintype.card Player)
        ((range (3 * Fintype.card Player)).filter fun s ↦ 0 < c_step s)
        (fun s ↦ dyadicClass256 (c_step s)) α j₀ = 3 * Fintype.card Player) :
    ∀ p : Player, G.playerCost σ p ≤ (17 / 256 : ℝ) * (256 : ℝ) ^ α := by
  let n := Fintype.card Player
  let m := 3 * n
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let E_act_opt : Set (Sym2 V) :=
    {e | (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt}
  have hmin_fr0 : G.IsBaseFrozenLocalMin E_act_opt (a 0) σ := by
    refine ⟨fun p _ e he ↦ Or.inl ⟨p, he⟩, fun τ hbc ↦ hmin τ ?_⟩
    intro p e he
    by_cases hp0 : p = a 0
    · subst hp0; rw [hbc.1] at he; exact Or.inl ⟨a 0, he⟩
    · exact hbc.2 p hp0 e he
  have hstep_le_pow :
      ∀ {s : ℕ} (hsm : s < m) (hcls_s : (s ∈ Ref → cls s + 2 ≤ α)),
        c_step s ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro s hsm hcls_s
    by_cases hpos_s : 0 < c_step s
    · have href_s : s ∈ Ref := mem_filter.mpr ⟨mem_range.mpr hsm, hpos_s⟩
      have hcls2 := hcls_s href_s
      have hone_s : 1 ≤ c_step s := hc_one s hsm hpos_s
      have hlt_pow : c_step s < (256 : ℝ) ^ (cls s + 1) := (dyadicClass256_spec hone_s).2
      have hpow_le : (256 : ℝ) ^ (cls s + 1) ≤ (256 : ℝ) ^ (α - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
        have hα1 : α = (α - 1) + 1 := by omega
        conv_rhs => rw [hα1, pow_succ]
        ring
      linarith
    · have hc0 : c_step s ≤ 0 := le_of_not_gt hpos_s
      have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
      linarith
  have hcopy_cap :
      ∀ (base : ℕ),
        base % n = 0 →
        base + n ≤ m →
        G.walkEdgeCost Q_left ≤ c_step (base + n - 1) →
        IsValidHarmonicRange Ref cls α base (base + n) →
        ∀ p : Player, G.playerCost σ p ≤ (17 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro base hbase_mod hbase_le hQl_end hval_copy p
    have ha0_le : G.playerCost σ (a 0) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
      let W0 : G.graph.Walk (G.src (a 0)) (G.dst (a 0)) :=
        G.castDstWalk (hmulticast (a 0)).symm Q_left.reverse
      have hW0_safe : ∀ e ∈ W0.edges,
          (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt := by
        intro e he
        dsimp only [W0] at he
        rw [G.castDstWalk_edges, Walk.edges_reverse, List.mem_reverse] at he
        exact hQl_safe e he
      have hpay0 := G.isEoptLocalMin_playerCost_le_walkEdgeCost hmin (a 0) W0 hW0_safe
      have hW0_ec : G.walkEdgeCost W0 = G.walkEdgeCost Q_left := by
        unfold walkEdgeCost
        have hset : W0.edges.toFinset = Q_left.edges.toFinset := by
          ext e; simp [W0, G.castDstWalk_edges, Walk.edges_reverse]
        rw [hset]
      have hend_lt : base + n - 1 < m := by omega
      have hc_end : c_step (base + n - 1) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α :=
        hstep_le_pow hend_lt fun href ↦
          hval_copy.2.1 (base + n - 1)
            (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩)
      linarith
    obtain ⟨k, hk, rfl⟩ := hsurj p
    have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ α := by positivity
    by_cases hk0 : k = 0
    · subst hk0; linarith
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hn2 : 2 ≤ n := by omega
      have hbm1 : (base + 1) % n = 1 := by
        rw [Nat.add_mod, hbase_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn2]
      have ha1_le : G.playerCost σ (a 1) ≤ (2 / 256 : ℝ) * (256 : ℝ) ^ α := by
        let W_b : G.graph.Walk (G.src (a 1)) (G.src (a 0)) :=
          (G.castBothWalk_pf
            (congrArg (fun x ↦ G.src (a x)) hbase_mod)
            (congrArg (fun x ↦ G.src (a x)) hbm1)
            (Q_step base)).reverse
        let p_1 : G.graph.Path (G.src (a 1)) (G.dst (a 1)) :=
          (W_b.append
            (G.castDstWalk ((hmulticast (a 0)).trans (hmulticast (a 1)).symm) (σ (a 0)).1)).toPath
        have hWb_edges : W_b.edges.toFinset = (Q_step base).edges.toFinset := by
          ext e; simp only [W_b, List.mem_toFinset, Walk.edges_reverse, List.mem_reverse]
          erw [G.castBothWalk_edges_pf]
        have hp1_sub :
            G.pathEdgeFinset p_1 ⊆ (Q_step base).edges.toFinset ∪ G.pathEdgeFinset (σ (a 0)) := by
          intro e he
          have hm := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_1 e).mp he)
          rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hm
          rcases hm with h1 | h2
          · exact mem_union_left _ (hWb_edges ▸ List.mem_toFinset.mpr h1)
          · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ (a 0)) e).mpr h2)
        have hp1_conf : G.EoptConfined E_opt σ (Function.update σ (a 1) p_1) := by
          intro q e he
          by_cases hq1 : q = a 1
          · subst hq1; rw [Function.update_self] at he
            rcases mem_union.mp (hp1_sub he) with hQ | ha0
            · exact hQ_safe base (by omega) e (List.mem_toFinset.mp hQ)
            · exact Or.inl ⟨a 0, ha0⟩
          · rw [Function.update_of_ne hq1] at he; exact Or.inl ⟨q, he⟩
        have hpot1 := hmin (Function.update σ (a 1) p_1) hp1_conf
        have hex1 := G.rosenthalPotential_update_sub σ (a 1) p_1
        have hle_mp : G.playerCost σ (a 1) ≤
            ∑ e ∈ G.pathEdgeFinset p_1, G.marginalPrice σ (a 1) e := by
          rw [← G.playerCost_update_eq_sum_marginalPrice]; linarith
        have hdisj_sd :
            Disjoint (G.pathEdgeFinset (σ (a 0)))
              ((Q_step base).edges.toFinset \ G.pathEdgeFinset (σ (a 0))) :=
          disjoint_sdiff_self_right
        have hup1 :
            (∑ e ∈ G.pathEdgeFinset p_1, G.marginalPrice σ (a 1) e) ≤
              G.playerCost σ (a 0) + G.walkEdgeCost (Q_step base) := by
          calc (∑ e ∈ G.pathEdgeFinset p_1, G.marginalPrice σ (a 1) e)
              ≤ ∑ e ∈ G.pathEdgeFinset (σ (a 0)) ∪ (Q_step base).edges.toFinset,
                  G.marginalPrice σ (a 1) e := by
                rw [union_comm]
                exact sum_le_sum_of_subset_of_nonneg hp1_sub
                  (fun e _ _ ↦ G.marginalPrice_nonneg σ (a 1) e)
            _ = (∑ e ∈ G.pathEdgeFinset (σ (a 0)), G.marginalPrice σ (a 1) e) +
                  (∑ e ∈ (Q_step base).edges.toFinset \ G.pathEdgeFinset (σ (a 0)),
                    G.marginalPrice σ (a 1) e) := by
                rw [← union_sdiff_self_eq_union, sum_union hdisj_sd]
            _ ≤ G.playerCost σ (a 0) + G.walkEdgeCost (Q_step base) := by
                have ha :
                    (∑ e ∈ G.pathEdgeFinset (σ (a 0)), G.marginalPrice σ (a 1) e) ≤
                      G.playerCost σ (a 0) := by
                  rw [G.playerCost_eq_sum_marginalPrice σ (a 0)]
                  exact sum_le_sum fun e he ↦ G.marginalPrice_le_of_mem (a 1) he
                have hb :
                    (∑ e ∈ (Q_step base).edges.toFinset \ G.pathEdgeFinset (σ (a 0)),
                        G.marginalPrice σ (a 1) e) ≤
                      G.walkEdgeCost (Q_step base) := by
                  calc (∑ e ∈ (Q_step base).edges.toFinset \ G.pathEdgeFinset (σ (a 0)),
                          G.marginalPrice σ (a 1) e)
                      ≤ ∑ e ∈ (Q_step base).edges.toFinset, G.marginalPrice σ (a 1) e :=
                        sum_le_sum_of_subset_of_nonneg sdiff_subset
                          (fun e _ _ ↦ G.marginalPrice_nonneg σ (a 1) e)
                    _ ≤ ∑ e ∈ (Q_step base).edges.toFinset, G.cost e :=
                        sum_le_sum fun e _ ↦ G.marginalPrice_le_cost σ (a 1) e
                    _ = G.walkEdgeCost (Q_step base) := rfl
                linarith
        have hQb_cost : G.walkEdgeCost (Q_step base) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          have h1 := hQ_cost base (by omega)
          have h2 := hstep_le_pow (by omega) fun href ↦
            hval_copy.2.1 base (mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, href⟩)
          linarith
        linarith
      have hval_1k : IsValidHarmonicRange Ref cls α (base + 1) (base + k) :=
        isValidHarmonicRange_sub Ref cls α (by omega) (by omega) (by omega) hval_copy
      have hne_a0 :
          ∀ t ≤ (base + k) - (base + 1),
            a (((base + 1) + t) % Fintype.card Player) ≠ a 0 := by
        intro t ht
        have hlt_n : 1 + t < n := by omega
        have hmod_t : ((base + 1) + t) % n = 1 + t := by
          rw [show (base + 1) + t = base + (1 + t) from by omega,
              Nat.add_mod, hbase_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt_n]
        intro heq
        have hidx := hinj (by dsimp only [n] at hmod_t hlt_n; omega) hcard heq
        dsimp only [n] at hmod_t
        omega
      have habs_1k :=
        G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
          hmin_fr0 m a hinj Q_step hQ_safe c_step hc_nn hc_one hQ_cost
          (j_L := base + 1) (j_R := base + k) (by omega) (by omega) hne_a0 hval_1k
      have hmod_k : (base + k) % n = k := by
        rw [Nat.add_mod, hbase_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
      change |G.playerCost σ (a ((base + 1) % n)) -
        G.playerCost σ (a ((base + k) % n))| ≤ (256 : ℝ) ^ α / 32 at habs_1k
      rw [hbm1, hmod_k] at habs_1k
      linarith [(abs_le.mp habs_1k).1]
  rcases hwrap with hleft0 | hright3n
  · have hv0 : IsValidHarmonicRange Ref cls α 0 j₀ := by
      have hv := (leftHarmonicStart_le_and_valid Ref cls α j₀).2
      rwa [hleft0] at hv
    have hv_0n : IsValidHarmonicRange Ref cls α 0 n :=
      isValidHarmonicRange_sub Ref cls α le_rfl (Nat.zero_le n) hjL hv0
    exact hcopy_cap 0 (Nat.zero_mod n) (by omega) (by simpa using hQl_cost_left)
      (by simpa using hv_0n)
  · have hjm : j₀ ≤ m := by omega
    have hvm : IsValidHarmonicRange Ref cls α j₀ m := by
      have hv := (rightHarmonicEnd_mem_and_valid m Ref cls α hjm).2.2
      rwa [hright3n] at hv
    have hv_2n : IsValidHarmonicRange Ref cls α (2 * n) (2 * n + n) := by
      have h3 : 2 * n + n = m := by omega
      rw [h3]
      exact isValidHarmonicRange_sub Ref cls α (by omega) (by omega) le_rfl hvm
    have h2n_mod : (2 * n) % n = 0 := Nat.mul_mod_left 2 n
    have h2n_end : 2 * n + n - 1 = 3 * n - 1 := by omega
    exact hcopy_cap (2 * n) h2n_mod (by omega) (by rwa [h2n_end]) hv_2n

/-- **High-Multiplicity Full-Ball Absorption Trajectory Cost Budget**:
Along any finite potential-nonincreasing trajectory `σ : ℕ → G.Profile` of length `T`, the total
external cost `∑ t ∈ S_steps, c_ext t` of all prefix-free two-wing absorption steps whose absorbed
multiplicity `M_step t` satisfies `θ * harmonicSum (Fintype.card Player) ≤ (M_step t : ℝ)` (`θ > 0`)
and `Φ(σ (t + 1)) - Φ(σ t) ≤ -(11 / 64) * M_step t * c_ext t` is at most
`(64 / (11 * θ)) * socialCost (σ 0)`. -/
theorem highMultiplicity_absorption_trajectory_cost_le
    (hcard : 0 < Fintype.card Player)
    (T : ℕ) (σ : ℕ → G.Profile)
    (hmono : ∀ t < T, G.rosenthalPotential (σ (t + 1)) ≤ G.rosenthalPotential (σ t))
    (S_steps : Finset ℕ) (hS_sub : S_steps ⊆ range T)
    (M_step : ℕ → ℕ) (c_ext : ℕ → ℝ)
    (hc_nn : ∀ t ∈ S_steps, 0 ≤ c_ext t)
    {θ : ℝ} (hθ_pos : 0 < θ)
    (hM_ge : ∀ t ∈ S_steps, θ * harmonicSum (Fintype.card Player) ≤ (M_step t : ℝ))
    (hdrop : ∀ t ∈ S_steps,
      G.rosenthalPotential (σ (t + 1)) - G.rosenthalPotential (σ t) ≤
        -(11 / 64 : ℝ) * (M_step t : ℝ) * c_ext t) :
    (∑ t ∈ S_steps, c_ext t) ≤ (64 / (11 * θ)) * G.socialCost (σ 0) := by
  have hHn_pos : 0 < harmonicSum (Fintype.card Player) :=
    lt_of_lt_of_le zero_lt_one (harmonicSum_pos_of_pos hcard)
  have htel_all :
      ∀ m_len : ℕ,
        (∑ t ∈ range m_len, (G.rosenthalPotential (σ t) - G.rosenthalPotential (σ (t + 1)))) =
          G.rosenthalPotential (σ 0) - G.rosenthalPotential (σ m_len) := by
    intro m_len
    induction m_len with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  have htel := htel_all T
  have hpot_T_nn : 0 ≤ G.rosenthalPotential (σ T) :=
    le_trans
      (by unfold socialCost; exact sum_nonneg fun e _ ↦ G.cost_nonneg e)
      (G.socialCost_le_rosenthalPotential (σ T))
  have hpot_0_le :
      G.rosenthalPotential (σ 0) ≤
        harmonicSum (Fintype.card Player) * G.socialCost (σ 0) :=
    G.rosenthalPotential_le_harmonicSum_mul_socialCost (σ 0)
  have hsum_steps_le :
      (∑ t ∈ S_steps, ((11 / 64 : ℝ) * (θ * harmonicSum (Fintype.card Player))) * c_ext t) ≤
        harmonicSum (Fintype.card Player) * G.socialCost (σ 0) := by
    calc (∑ t ∈ S_steps, ((11 / 64 : ℝ) * (θ * harmonicSum (Fintype.card Player))) * c_ext t)
        ≤ ∑ t ∈ S_steps, ((11 / 64 : ℝ) * (M_step t : ℝ)) * c_ext t := by
          refine sum_le_sum fun t ht ↦ ?_
          have h1 : (11 / 64 : ℝ) * (θ * harmonicSum (Fintype.card Player)) ≤
              (11 / 64 : ℝ) * (M_step t : ℝ) :=
            mul_le_mul_of_nonneg_left (hM_ge t ht) (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 (hc_nn t ht)
      _ ≤ ∑ t ∈ S_steps, (G.rosenthalPotential (σ t) - G.rosenthalPotential (σ (t + 1))) := by
          refine sum_le_sum fun t ht ↦ ?_
          have hd := hdrop t ht
          linarith
      _ ≤ ∑ t ∈ range T, (G.rosenthalPotential (σ t) - G.rosenthalPotential (σ (t + 1))) :=
          sum_le_sum_of_subset_of_nonneg hS_sub
            (fun t ht _ ↦ sub_nonneg.mpr (hmono t (mem_range.mp ht)))
      _ = G.rosenthalPotential (σ 0) - G.rosenthalPotential (σ T) := htel
      _ ≤ harmonicSum (Fintype.card Player) * G.socialCost (σ 0) := by linarith
  rw [← mul_sum] at hsum_steps_le
  have hfac_pos : 0 < (11 / 64 : ℝ) * (θ * harmonicSum (Fintype.card Player)) := by positivity
  have hdiv := (le_div_iff₀' hfac_pos).mpr hsum_steps_le
  have heq_rhs :
      (harmonicSum (Fintype.card Player) * G.socialCost (σ 0)) /
          ((11 / 64 : ℝ) * (θ * harmonicSum (Fintype.card Player))) =
        (64 / (11 * θ)) * G.socialCost (σ 0) := by
    have hHn_ne : harmonicSum (Fintype.card Player) ≠ 0 := ne_of_gt hHn_pos
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
    field_simp [hHn_ne, hθ_ne]
  rwa [heq_rhs] at hdiv

/-- **Full-Game Wrap-Around (`M_step t ≥ n - 1`, `n ≥ 2`) Trajectory Cost Cap (`≤ (128 / 11) * OPT`)**:
Since `harmonicSum n ≤ n ≤ 2 * (n - 1)` for every `n ≥ 2`, all full-game wrap-around absorption
steps (`M_step t ≥ n - 1`, obtained via `wrapAround_wing_truncation`) along any
potential-nonincreasing trajectory from `σ_opt` have cumulative external cost at most
`(128 / 11) * socialCost (σ 0)`. -/
theorem fullGame_wrapAround_trajectory_cost_le
    (hn2 : 2 ≤ Fintype.card Player)
    (T : ℕ) (σ : ℕ → G.Profile)
    (hmono : ∀ t < T, G.rosenthalPotential (σ (t + 1)) ≤ G.rosenthalPotential (σ t))
    (S_wrap : Finset ℕ) (hS_sub : S_wrap ⊆ range T)
    (M_step : ℕ → ℕ) (c_ext : ℕ → ℝ)
    (hc_nn : ∀ t ∈ S_wrap, 0 ≤ c_ext t)
    (hM_full : ∀ t ∈ S_wrap, Fintype.card Player - 1 ≤ M_step t)
    (hdrop : ∀ t ∈ S_wrap,
      G.rosenthalPotential (σ (t + 1)) - G.rosenthalPotential (σ t) ≤
        -(11 / 64 : ℝ) * (M_step t : ℝ) * c_ext t) :
    (∑ t ∈ S_wrap, c_ext t) ≤ (128 / 11 : ℝ) * G.socialCost (σ 0) := by
  have hcard : 0 < Fintype.card Player := by omega
  have htheta :
      ∀ t ∈ S_wrap, (1 / 2 : ℝ) * harmonicSum (Fintype.card Player) ≤ (M_step t : ℝ) := by
    intro t ht
    have hHn_le : harmonicSum (Fintype.card Player) ≤ (Fintype.card Player : ℝ) :=
      harmonicSum_le_cast (Fintype.card Player)
    have hn_le_2 : (Fintype.card Player : ℝ) ≤ 2 * ((Fintype.card Player - 1 : ℕ) : ℝ) := by
      have h1 : Fintype.card Player ≤ 2 * (Fintype.card Player - 1) := by omega
      exact_mod_cast h1
    have hM_le : ((Fintype.card Player - 1 : ℕ) : ℝ) ≤ (M_step t : ℝ) := by
      exact_mod_cast hM_full t ht
    linarith
  have hbound := G.highMultiplicity_absorption_trajectory_cost_le hcard T σ hmono S_wrap hS_sub
    M_step c_ext hc_nn (θ := (1 / 2 : ℝ)) (by norm_num) htheta hdrop
  have hnum : (64 / (11 * (1 / 2 : ℝ))) = (128 / 11 : ℝ) := by norm_num
  rwa [hnum] at hbound

end TripledTourWrapAroundAndTrajectoryBudgets


/-! ## 4. Master Tripled-Tour Core-128 Multicast `priceOfStability` Reduction -/

section TripledTourCore128MasterReduction

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- **Unconditional `priceOfStability ≤ 33024` for Multicast Games with `≤ 128` Players**:
Extends `multicast_priceOfStability_le_1300_of_card_le_25` to `Fintype.card Player ≤ 128`,
discharging all small-and-medium player counts unconditionally so that the Core-128 tripled-tour
reduction only needs `129 ≤ Fintype.card Player`. -/
theorem multicast_priceOfStability_le_33024_of_card_le_128
    (G : ShapleyNetworkGame V Player) (r : V)
    (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard_le : Fintype.card Player ≤ 128) :
    G.priceOfStability ≤ 33024 := by
  obtain ⟨σ₀, hopt₀⟩ := G.exists_optSocialCost_eq
  obtain ⟨traj, hne, _, _, _, _, hnash⟩ :=
    G.exists_priority_trajectory_equilibrium (∅ : Set (Sym2 V)) σ₀
  let σ := traj.getLast hne
  have hsub_128 :
      G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e) ⊆
        G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ 128) := by
    intro e he
    rcases mem_filter.mp he with ⟨he_mem, hpos_l⟩
    have hle_n : G.edgeLoad σ e ≤ Fintype.card Player := card_le_univ _
    exact mem_filter.mpr ⟨he_mem, hpos_l, le_trans hle_n hcard_le⟩
  have hsc_le : G.socialCost σ ≤ 33024 * G.optSocialCost := by
    have h1 : G.socialCost σ ≤
        ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ 128),
          G.cost e :=
      sum_le_sum_of_subset_of_nonneg hsub_128 (fun e _ _ ↦ G.cost_nonneg e)
    have h2 := G.multicast_bounded_load_cost_le r hmulticast hnash 128
    push_cast at h2
    norm_num at h2
    exact h1.trans h2
  exact G.priceOfStability_le_of_isPureNash hnash (by norm_num) hsc_le

/-- **Strictly Positive-Cost Tripled-Tour Core-128 Social-Cost Reduction**:
Upgrades `multicast_posCost_socialCost_le_of_external_highLoad_crowding` to:
- the **tripled tour** `m = 3 * n` (`∑ s ∈ Ref, c_ref s ≤ 6 * OPT`), where every witness is placed
  at its middle-copy position `pos_mid p ∈ [n, 2 * n)` with a full tour copy on *both* sides, and
- **`(L = 128, factor 64)` Core-128 pruning** (`129 ≤ (visitors w).card < n` and
  `64 * playerBoundedLoadCost 128 σ (wit w) < walkCost (W w)`), so every surviving core super-edge
  automatically has witness prefix shared payment `≤ (1 / 32) * walkCost (W w)` via
  `surviving_core_witness_sharedPay_le`! -/
theorem multicast_posCost_socialCost_le_of_tripledTour_core128_crowding
    (G : ShapleyNetworkGame V Player)
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    (r : V) (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    (hnorm : (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 ≤ G.optSocialCost)
    {σ_opt σ : G.Profile}
    (hopt : G.socialCost σ_opt = G.optSocialCost)
    (hnash : G.IsPureNash σ)
    (hpot : G.rosenthalPotential σ ≤ G.rosenthalPotential σ_opt)
    (m : ℕ) (Ref : Finset ℕ) (c_ref : ℕ → ℝ)
    (href_ge_one : ∀ s ∈ Ref, 1 ≤ c_ref s)
    (htour_le : (∑ s ∈ Ref, c_ref s) ≤ 6 * G.optSocialCost)
    (pos_mid : Player → ℕ) (hpos_le : ∀ i : Player, pos_mid i ≤ m)
    (C_wrap : ℝ) (hC_wrap_nn : 0 ≤ C_wrap) (M₀ : ℕ)
    (hball_witness :
      ∀ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
        (W : ∀ u : V, G.graph.Walk u (parent u)),
        (∀ u ∈ B, (W u).IsPath) →
        (∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) →
        (∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
          ∃ hpi : parent u ∈ (σ i).1.support,
            (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi)) →
        (∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B) →
        (∀ u ∈ B, ∃ (i : Player) (hu : u ∈ (σ i).1.support),
          d_tree u = G.walkCost (((σ i).1).takeUntil u hu)) →
        let E_opt := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ_opt e
        let C := B.filter fun v ↦ G.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
        let visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
        let E_ext_cand := (B \ C).filter fun w ↦
          (1 / 2 : ℝ) * G.walkCost (W w) ≤ G.extPartEdgeCost E_opt (W w) ∧
          (256 : ℝ) ^ 2 ≤ G.walkCost (W w) ∧
          129 ≤ (visitors w).card ∧ (visitors w).card < Fintype.card Player
        let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_ref s)
        let α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
        ∃ wit : V → Player,
          (∀ w ∈ E_ext_cand, ∃ hw : w ∈ (σ (wit w)).1.support,
            G.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G.walkCost (W w)) ∧
          let E_core128 := E_ext_cand.filter fun w ↦
            64 * G.playerBoundedLoadCost 128 σ (wit w) < G.walkCost (W w)
          let E_wrap := E_core128.filter fun w ↦
            ¬ (rightHarmonicEnd m Ref cls (α w) (pos_mid (wit w)) < m)
          let E_proper := E_core128.filter fun w ↦
            rightHarmonicEnd m Ref cls (α w) (pos_mid (wit w)) < m
          (∑ w ∈ E_wrap, G.walkCost (W w)) ≤ C_wrap * G.optSocialCost ∧
          (∀ w₀ ∈ E_proper,
            ((E_proper.filter fun w ↦
              α w = α w₀ ∧
              pos_mid (wit w₀) ≤ pos_mid (wit w) ∧
              pos_mid (wit w) ≤
                rightHarmonicEnd m Ref cls (α w₀) (pos_mid (wit w₀))).image wit).card ≤ M₀)) :
    G.socialCost σ ≤
      (355983080163880 + 10 * C_wrap + 30720 * (M₀ : ℝ) * multiScaleChargingConst) *
        G.optSocialCost := by
  obtain ⟨d_tree, B, parent, W, hd_nn, hd_src, hd_step, hcover, hbranch,
      hW_path_ne, hW_disj, hW_load, hdrop_eq, hW_int, hwit_ex⟩ :=
    G.exists_multicast_posCost_enriched_superEdge_forest hpos r hmulticast hnash
  have hW_path : ∀ u ∈ B, (W u).IsPath := fun u hu ↦ (hW_path_ne u hu).1
  have hW_ne : ∀ u ∈ B, ∃ e ∈ G.graph.edgeFinset, e ∈ (W u).edges.toFinset :=
    fun u hu ↦ (hW_path_ne u hu).2
  set E_opt := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ_opt e
  set C := B.filter fun v ↦ G.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
  set visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
  set n := Fintype.card Player
  set E_ext_cand := (B \ C).filter fun w ↦
    (1 / 2 : ℝ) * G.walkCost (W w) ≤ G.extPartEdgeCost E_opt (W w) ∧
    (256 : ℝ) ^ 2 ≤ G.walkCost (W w) ∧ 129 ≤ (visitors w).card ∧ (visitors w).card < n
  set cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_ref s)
  set α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
  obtain ⟨wit, hwit_close, hwrap_le, hwit_crowd⟩ :=
    hball_witness d_tree B parent W hW_path hW_disj hdrop_eq hW_int hwit_ex
  set E_core128 := E_ext_cand.filter fun w ↦
    64 * G.playerBoundedLoadCost 128 σ (wit w) < G.walkCost (W w)
  set E_wrap := E_core128.filter fun w ↦
    ¬ (rightHarmonicEnd m Ref cls (α w) (pos_mid (wit w)) < m)
  set E_proper := E_core128.filter fun w ↦
    rightHarmonicEnd m Ref cls (α w) (pos_mid (wit w)) < m
  have hproper_sub_cand : E_proper ⊆ E_ext_cand :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hcand_sub_B : E_ext_cand ⊆ B :=
    fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ hw)).1
  have hsuper_crowd :
      ∀ w₀ ∈ E_proper,
        (E_proper.filter fun w ↦
          α w = α w₀ ∧
          pos_mid (wit w₀) ≤ pos_mid (wit w) ∧
          pos_mid (wit w) ≤
            rightHarmonicEnd m Ref cls (α w₀) (pos_mid (wit w₀))).card ≤ 512 * M₀ := by
    intro w₀ hw₀
    let Ball := E_proper.filter fun w ↦
      α w = α w₀ ∧
      pos_mid (wit w₀) ≤ pos_mid (wit w) ∧
      pos_mid (wit w) ≤ rightHarmonicEnd m Ref cls (α w₀) (pos_mid (wit w₀))
    have hfiber_le :
        ∀ p ∈ Ball.image wit, (Ball.filter fun w ↦ wit w = p).card ≤ 512 := by
      intro p _
      let Sp := Ball.filter fun w ↦ wit w = p
      have hSp_sub_cand : Sp ⊆ E_ext_cand :=
        fun w hw ↦ hproper_sub_cand (mem_of_mem_filter _ (mem_of_mem_filter _ hw))
      have hSp_sub_B : Sp ⊆ B := hSp_sub_cand.trans hcand_sub_B
      have hSp_vis : ∀ w ∈ Sp, w ∈ (σ p).1.support := by
        intro w hw
        have heq_p : wit w = p := (mem_filter.mp hw).2
        obtain ⟨hw_sup, _⟩ := hwit_close w (hSp_sub_cand hw)
        exact heq_p ▸ hw_sup
      have hSp_close :
          ∀ (w : V) (hw : w ∈ Sp),
            G.walkCost (((σ p).1).takeUntil w (hSp_vis w hw)) ≤ 2 * G.walkCost (W w) := by
        intro w hw
        have heq_p : wit w = p := (mem_filter.mp hw).2
        subst heq_p
        obtain ⟨hw_sup, hcl⟩ := hwit_close w (hSp_sub_cand hw)
        have hprf : hSp_vis w hw = hw_sup := Subsingleton.elim _ _
        rwa [hprf]
      have hSp_cls :
          ∀ w ∈ Sp,
            (256 : ℝ) ^ (α w₀) ≤ G.walkCost (W w) ∧
              G.walkCost (W w) < (256 : ℝ) ^ (α w₀ + 1) := by
        intro w hw
        have hα_eq : α w = α w₀ := (mem_filter.mp (mem_of_mem_filter _ hw)).2.1
        have hw_ge : (256 : ℝ) ^ 2 ≤ G.walkCost (W w) := (mem_filter.mp (hSp_sub_cand hw)).2.2.1
        have hw1 : 1 ≤ G.walkCost (W w) :=
          le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2) hw_ge
        have hsp := dyadicClass256_spec hw1
        change (256 : ℝ) ^ (α w) ≤ _ ∧ _ < (256 : ℝ) ^ (α w + 1) at hsp
        rwa [hα_eq] at hsp
      exact G.witness_same_class_close_superEdges_card_le_512 B parent W hW_path hW_disj hW_int
        σ p (α w₀) (fun u huB hui ↦ hdrop_eq u huB p hui) Sp hSp_sub_B hSp_vis hSp_close hSp_cls
    calc Ball.card
        ≤ 512 * (Ball.image wit).card := Finset.card_le_mul_card_image Ball 512 hfiber_le
      _ ≤ 512 * M₀ := Nat.mul_le_mul_left 512 (hwit_crowd w₀ hw₀)
  have href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s :=
    fun s hs ↦ (dyadicClass256_spec (href_ge_one s hs)).1
  have hE_proper_le :
      (∑ w ∈ E_proper, G.walkCost (W w)) ≤
        ((512 * M₀ : ℕ) : ℝ) * multiScaleChargingConst * (6 * G.optSocialCost) := by
    have h1 :=
      multiscale_crowded_harmonic_tour_charging_bound m Ref c_ref cls href_cls E_proper
        (fun w ↦ G.walkCost (W w)) (fun w _ ↦ G.walkCost_nonneg (W w))
        α (fun w ↦ pos_mid (wit w)) (512 * M₀)
        (fun w _ ↦ hpos_le (wit w))
        (fun w hw ↦ two_le_dyadicClass256 (mem_filter.mp (hproper_sub_cand hw)).2.2.1)
        (fun w hw ↦ le_of_lt (dyadicClass256_spec
          (le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 2)
            (mem_filter.mp (hproper_sub_cand hw)).2.2.1)).2)
        (fun w hw ↦ (mem_filter.mp hw).2) hsuper_crowd
    have hC_nn : 0 ≤ ((512 * M₀ : ℕ) : ℝ) * multiScaleChargingConst :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt multiScaleChargingConst_pos)
    exact h1.trans (mul_le_mul_of_nonneg_left htour_le hC_nn)
  let E_lowPref128 := E_ext_cand.filter fun w ↦
    G.walkCost (W w) ≤ 64 * G.playerBoundedLoadCost 128 σ (wit w)
  have hE_lowPref_le :
      (∑ w ∈ E_lowPref128, G.walkCost (W w)) ≤ 35598307983360 * G.optSocialCost :=
    G.boundedLoad128Prefix_superEdges_walkCost_sum_le hmulticast hnash B parent W hW_path hW_disj
      hdrop_eq hW_int E_ext_cand hcand_sub_B
      (fun w hw ↦ (mem_filter.mp hw).2.2.1) wit hwit_close
  let E_optHeavy := (B \ C).filter fun w ↦
    G.extPartEdgeCost E_opt (W w) < (1 / 2 : ℝ) * G.walkCost (W w)
  have hE_optHeavy_le : (∑ w ∈ E_optHeavy, G.walkCost (W w)) ≤ 2 * G.optSocialCost := by
    have hBC_B : B \ C ⊆ B := sdiff_subset
    have h1 := G.optHeavy_superEdges_walkCost_sum_le_two_mul_socialCost σ_opt (B \ C) parent W
      (fun u hu ↦ hW_path u (hBC_B hu))
      (fun u₁ hu₁ u₂ hu₂ hne ↦ hW_disj u₁ (hBC_B hu₁) u₂ (hBC_B hu₂) hne)
    rwa [hopt] at h1
  let E_small_B := (B \ C).filter fun w ↦ G.walkCost (W w) < (256 : ℝ) ^ 2
  have hE_small_B_le : (∑ w ∈ E_small_B, G.walkCost (W w)) ≤ G.optSocialCost := by
    have hB_card := G.superEdge_base_card_le_edgeFinset_card B parent W hW_ne hW_disj
    have hsub : E_small_B ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ hw)).1
    have hcard_le : (E_small_B.card : ℝ) ≤ (G.graph.edgeFinset.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans hB_card
    calc (∑ w ∈ E_small_B, G.walkCost (W w))
        ≤ ∑ _w ∈ E_small_B, (256 : ℝ) ^ 2 :=
          sum_le_sum fun w hw ↦ le_of_lt (mem_filter.mp hw).2
      _ = (E_small_B.card : ℝ) * (256 : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (by norm_num)
      _ ≤ G.optSocialCost := hnorm
  have hW_mem_edgeFinset :
      ∀ w : V, ∀ e ∈ (W w).edges.toFinset, e ∈ G.graph.edgeFinset := by
    intro w e he
    exact G.graph.mem_edgeFinset.mpr ((W w).edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hdisj_sub_sum_le :
      ∀ (S_sub : Finset V) (P_edge : Sym2 V → Prop) [DecidablePred P_edge],
        S_sub ⊆ B →
        (∀ w ∈ S_sub, ∀ e ∈ (W w).edges.toFinset, e ∈ G.graph.edgeFinset.filter P_edge) →
        (∑ w ∈ S_sub, G.walkCost (W w)) ≤
          ∑ e ∈ G.graph.edgeFinset.filter P_edge, G.cost e := by
    intro S_sub P_edge _ hS_sub hmem_P
    have hpair : (↑S_sub : Set V).PairwiseDisjoint (fun w ↦ (W w).edges.toFinset) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ hW_disj u₁ (hS_sub hu₁) u₂ (hS_sub hu₂) hne
    have h1 :
        (∑ w ∈ S_sub, G.walkCost (W w)) =
          ∑ w ∈ S_sub, ∑ e ∈ (W w).edges.toFinset, G.cost e := by
      refine sum_congr rfl fun w hw ↦ ?_
      rw [← G.walkEdgeCost_eq_walkCost_of_isPath (W w) (hW_path w (hS_sub hw))]
      rfl
    rw [h1, ← sum_biUnion hpair]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ G.cost_nonneg e)
    intro e he
    rcases mem_biUnion.mp he with ⟨w, hw, hew⟩
    exact hmem_P w hw e hew
  let E_low_B := (B \ C).filter fun w ↦ (visitors w).card ≤ 128
  have hE_low_B_le : (∑ w ∈ E_low_B, G.walkCost (W w)) ≤ 33024 * G.optSocialCost := by
    have hsub_B : E_low_B ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ hw)).1
    have hle_filt :=
      hdisj_sub_sum_le E_low_B (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ 128) hsub_B
        (fun w hw e he ↦ by
          have hwB := hsub_B hw
          have he_list := List.mem_toFinset.mp he
          have hload_eq := hW_load w hwB e he_list
          have hvis_pos : 0 < (visitors w).card := by
            obtain ⟨i₀, hu₀, _⟩ := hwit_ex w hwB
            exact card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hu₀⟩⟩
          exact mem_filter.mpr
            ⟨hW_mem_edgeFinset w e he, hload_eq ▸ hvis_pos, hload_eq ▸ (mem_filter.mp hw).2⟩)
    have h128 := G.multicast_bounded_load_cost_le r hmulticast hnash 128
    push_cast at h128
    norm_num at h128
    exact hle_filt.trans h128
  let E_full_B := (B \ C).filter fun w ↦ (visitors w).card = n
  have hE_full_B_le : (∑ w ∈ E_full_B, G.walkCost (W w)) ≤ G.optSocialCost := by
    have hsub_B : E_full_B ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_of_mem_filter _ hw)).1
    have hle_filt :=
      hdisj_sub_sum_le E_full_B (fun e ↦ G.edgeLoad σ e = n) hsub_B
        (fun w hw e he ↦ by
          have hwB := hsub_B hw
          have hload_eq := hW_load w hwB e (List.mem_toFinset.mp he)
          exact mem_filter.mpr ⟨hW_mem_edgeFinset w e he, hload_eq.trans (mem_filter.mp hw).2⟩)
    exact hle_filt.trans (G.multicast_full_load_cost_le hcard hopt hpot)
  have hBC_sub :
      B \ C ⊆
        (((((E_optHeavy ∪ E_small_B) ∪ E_low_B) ∪ E_full_B) ∪ E_lowPref128) ∪ E_wrap) ∪
          E_proper := by
    intro w hw
    by_cases hoptH : G.extPartEdgeCost E_opt (W w) < (1 / 2 : ℝ) * G.walkCost (W w)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, hoptH⟩))))))
    · push Not at hoptH
      by_cases hsm : G.walkCost (W w) < (256 : ℝ) ^ 2
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hsm⟩))))))
      · push Not at hsm
        by_cases hlow : (visitors w).card ≤ 128
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hlow⟩)))))
        · have h129 : 129 ≤ (visitors w).card := by omega
          have hle_n : (visitors w).card ≤ n := card_le_univ _
          by_cases hfull : (visitors w).card = n
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_right _ (mem_filter.mpr ⟨hw, hfull⟩))))
          · have hlt_n : (visitors w).card < n := lt_of_le_of_ne hle_n hfull
            have hcand : w ∈ E_ext_cand := mem_filter.mpr ⟨hw, hoptH, hsm, h129, hlt_n⟩
            by_cases hlp : G.walkCost (W w) ≤ 64 * G.playerBoundedLoadCost 128 σ (wit w)
            · exact mem_union_left _ (mem_union_left _
                (mem_union_right _ (mem_filter.mpr ⟨hcand, hlp⟩)))
            · push Not at hlp
              have hcore : w ∈ E_core128 := mem_filter.mpr ⟨hcand, hlp⟩
              by_cases hpr : rightHarmonicEnd m Ref cls (α w) (pos_mid (wit w)) < m
              · exact mem_union_right _ (mem_filter.mpr ⟨hcore, hpr⟩)
              · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hcore, hpr⟩))
  have hsum_union :
      ∀ X Y : Finset V,
        (∑ w ∈ X ∪ Y, G.walkCost (W w)) ≤
          (∑ w ∈ X, G.walkCost (W w)) + ∑ w ∈ Y, G.walkCost (W w) := by
    intro X Y
    rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
    have hs : (∑ w ∈ Y \ X, G.walkCost (W w)) ≤ ∑ w ∈ Y, G.walkCost (W w) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun w _ _ ↦ G.walkCost_nonneg (W w))
    linarith
  have hBC_sum_le :
      (∑ w ∈ B \ C, G.walkCost (W w)) ≤
        (35598308016388 + C_wrap + 3072 * (M₀ : ℝ) * multiScaleChargingConst) *
          G.optSocialCost := by
    have h1 := sum_le_sum_of_subset_of_nonneg hBC_sub (fun w _ _ ↦ G.walkCost_nonneg (W w))
    have hu1 := hsum_union
      (((((E_optHeavy ∪ E_small_B) ∪ E_low_B) ∪ E_full_B) ∪ E_lowPref128) ∪ E_wrap) E_proper
    have hu2 := hsum_union
      ((((E_optHeavy ∪ E_small_B) ∪ E_low_B) ∪ E_full_B) ∪ E_lowPref128) E_wrap
    have hu3 := hsum_union (((E_optHeavy ∪ E_small_B) ∪ E_low_B) ∪ E_full_B) E_lowPref128
    have hu4 := hsum_union ((E_optHeavy ∪ E_small_B) ∪ E_low_B) E_full_B
    have hu5 := hsum_union (E_optHeavy ∪ E_small_B) E_low_B
    have hu6 := hsum_union E_optHeavy E_small_B
    push_cast at hE_proper_le
    linarith
  have hCB : C ⊆ B := filter_subset _ B
  have hbranch_C : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card := by
    intro v hvC
    rcases mem_filter.mp hvC with ⟨hvB, hlt_d⟩
    have hnot_src : ∀ i : Player, G.src i ≠ v := by
      intro i hsrc
      rw [← hsrc, hd_src i] at hlt_d
      linarith [G.walkCost_nonneg (W (G.src i))]
    exact hbranch v hvB hnot_src
  have hfar : ∀ v ∈ C, G.walkCost (W v) ≤ (1 / 2 : ℝ) * d_tree v :=
    fun v hvC ↦ le_of_lt (mem_filter.mp hvC).2
  have hclose : ∀ w ∈ B \ C, (1 / 2 : ℝ) * d_tree w ≤ G.walkCost (W w) := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwB, hnotC⟩
    by_contra hlt
    push Not at hlt
    exact hnotC (mem_filter.mpr ⟨hwB, hlt⟩)
  have hC_sum_le :=
    G.tree_distance_far_superEdges_le_nine_mul_close d_tree hd_nn B C hCB parent W
      hd_step hbranch_C hfar hclose
  have hB_split :
      (∑ u ∈ B, G.walkCost (W u)) =
        (∑ v ∈ C, G.walkCost (W v)) + ∑ w ∈ B \ C, G.walkCost (W w) := by
    have hun : C ∪ (B \ C) = B := union_sdiff_of_subset hCB
    conv_lhs => rw [← hun]
    exact sum_union disjoint_sdiff_self_right
  have hsc_le_B : G.socialCost σ ≤ ∑ u ∈ B, G.walkCost (W u) := by
    let E_act := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ e
    have hsub_act : E_act ⊆ B.biUnion (fun u ↦ (W u).edges.toFinset) := by
      intro e he
      rcases mem_filter.mp he with ⟨hedge, hload_pos⟩
      obtain ⟨u, huB, heW⟩ := hcover e hedge hload_pos
      exact mem_biUnion.mpr ⟨u, huB, heW⟩
    have hpair_B : (↑B : Set V).PairwiseDisjoint (fun u ↦ (W u).edges.toFinset) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ hW_disj u₁ hu₁ u₂ hu₂ hne
    calc G.socialCost σ
        = ∑ e ∈ E_act, G.cost e := rfl
      _ ≤ ∑ e ∈ B.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e :=
          sum_le_sum_of_subset_of_nonneg hsub_act (fun e _ _ ↦ G.cost_nonneg e)
      _ = ∑ u ∈ B, ∑ e ∈ (W u).edges.toFinset, G.cost e := sum_biUnion hpair_B
      _ = ∑ u ∈ B, G.walkEdgeCost (W u) := rfl
      _ ≤ ∑ u ∈ B, G.walkCost (W u) := sum_le_sum fun u _ ↦ G.walkEdgeCost_le_walkCost (W u)
  have _ := hC_wrap_nn
  linarith

/-- **End-to-End General Multicast `priceOfStability` Master Reduction on the Tripled Tour (`m = 3 * n`,
`129 ≤ n`, Core-128)**:
Combines unconditional `priceOfStability ≤ 33024` for `n ≤ 128`, strict-positivity perturbation,
simultaneous floor-`1` and `|E| * 256^2 ≤ optSocialCost` rescaling, and tripled-tour (`m = 3 * n`,
middle-copy witness index `pos_mid p = pos p + n ∈ [n, 2 * n)`) Core-128 multiscale charging to
reduce an unconditional universal constant bound on `G.priceOfStability` for **all**
nonnegative-cost undirected multicast games cleanly to `C_wrap` and `M₀` on Core-128 super-edges! -/
theorem multicast_priceOfStability_le_of_tripledTour_core128_crowding
    (C_wrap : ℝ) (hC_wrap_nn : 0 ≤ C_wrap) (M₀ : ℕ)
    (hsched :
      ∀ (G' : ShapleyNetworkGame V Player) (r' : V),
        (∀ i : Player, G'.dst i = r') →
        129 ≤ Fintype.card Player →
        (∀ e ∈ G'.graph.edgeSet, 0 < G'.cost e) →
        (∀ e ∈ G'.graph.edgeFinset, 1 ≤ G'.cost e) →
        (G'.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 ≤ G'.optSocialCost →
        ∀ (σ_opt : G'.Profile), G'.socialCost σ_opt = G'.optSocialCost →
        ∀ (a : ℕ → Player),
          (∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j) →
          (∀ p : Player, ∃ j < Fintype.card Player, a j = p) →
        ∀ (Q_left : G'.graph.Walk r' (G'.src (a 0)))
          (Q_step : ∀ s : ℕ,
            G'.graph.Walk (G'.src (a (s % Fintype.card Player)))
              (G'.src (a ((s + 1) % Fintype.card Player))))
          (c_step : ℕ → ℝ),
          (∀ e ∈ Q_left.edges, 0 < G'.edgeLoad σ_opt e) →
          (∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, 0 < G'.edgeLoad σ_opt e) →
          (∀ s < 3 * Fintype.card Player, 0 ≤ c_step s) →
          (∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s) →
          (∀ s < 3 * Fintype.card Player, G'.walkEdgeCost (Q_step s) ≤ c_step s) →
          G'.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1) →
          G'.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1) →
          (∑ s ∈ range (3 * Fintype.card Player), c_step s) ≤ 6 * G'.optSocialCost →
        let n := Fintype.card Player
        let m := 3 * n
        let Ref := (range m).filter fun s ↦ 0 < c_step s
        let pos_mid : Player → ℕ := fun p ↦
          (if hp : ∃ j < n, a j = p then hp.choose else 0) + n
        ∃ σ : G'.Profile,
          G'.IsPureNash σ ∧
          G'.rosenthalPotential σ ≤ G'.rosenthalPotential σ_opt ∧
          ∀ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
            (W : ∀ u : V, G'.graph.Walk u (parent u)),
            (∀ u ∈ B, (W u).IsPath) →
            (∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ →
              Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) →
            (∀ u ∈ B, ∀ (i : Player) (hui : u ∈ (σ i).1.support),
              ∃ hpi : parent u ∈ (σ i).1.support,
                (σ i).1.dropUntil u hui = (W u).append ((σ i).1.dropUntil (parent u) hpi)) →
            (∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B) →
            (∀ u ∈ B, ∃ (i : Player) (hu : u ∈ (σ i).1.support),
              d_tree u = G'.walkCost (((σ i).1).takeUntil u hu)) →
            let E_opt := G'.graph.edgeFinset.filter fun e ↦ 0 < G'.edgeLoad σ_opt e
            let C := B.filter fun v ↦ G'.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
            let visitors : V → Finset Player := fun u ↦ univ.filter fun i ↦ u ∈ (σ i).1.support
            let E_ext_cand := (B \ C).filter fun w ↦
              (1 / 2 : ℝ) * G'.walkCost (W w) ≤ G'.extPartEdgeCost E_opt (W w) ∧
              (256 : ℝ) ^ 2 ≤ G'.walkCost (W w) ∧
              129 ≤ (visitors w).card ∧ (visitors w).card < n
            let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
            let α : V → ℕ := fun w ↦ dyadicClass256 (G'.walkCost (W w))
            ∃ wit : V → Player,
              (∀ w ∈ E_ext_cand, ∃ hw : w ∈ (σ (wit w)).1.support,
                G'.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G'.walkCost (W w)) ∧
              let E_core128 := E_ext_cand.filter fun w ↦
                64 * G'.playerBoundedLoadCost 128 σ (wit w) < G'.walkCost (W w)
              let E_wrap := E_core128.filter fun w ↦
                ¬ (rightHarmonicEnd m Ref cls (α w) (pos_mid (wit w)) < m)
              let E_proper := E_core128.filter fun w ↦
                rightHarmonicEnd m Ref cls (α w) (pos_mid (wit w)) < m
              (∑ w ∈ E_wrap, G'.walkCost (W w)) ≤ C_wrap * G'.optSocialCost ∧
              (∀ w₀ ∈ E_proper,
                ((E_proper.filter fun w ↦
                  α w = α w₀ ∧
                  pos_mid (wit w₀) ≤ pos_mid (wit w) ∧
                  pos_mid (wit w) ≤
                    rightHarmonicEnd m Ref cls (α w₀) (pos_mid (wit w₀))).image wit).card ≤ M₀))
    (G : ShapleyNetworkGame V Player) (r : V)
    (hmulticast : ∀ i : Player, G.dst i = r) :
    G.priceOfStability ≤
      355983080163880 + 10 * C_wrap + 30720 * (M₀ : ℝ) * multiScaleChargingConst := by
  let C_bound : ℝ := 355983080163880 + 10 * C_wrap + 30720 * (M₀ : ℝ) * multiScaleChargingConst
  have hhm_nn : 0 ≤ multiScaleChargingConst := le_of_lt multiScaleChargingConst_pos
  by_cases hn128 : Fintype.card Player ≤ 128
  · have hsmall := G.multicast_priceOfStability_le_33024_of_card_le_128 r hmulticast hn128
    have hM_nn : (0 : ℝ) ≤ (M₀ : ℝ) * multiScaleChargingConst :=
      mul_nonneg (Nat.cast_nonneg M₀) hhm_nn
    linarith
  · have hn129 : 129 ≤ Fintype.card Player := by omega
    have hcard_pos : 0 < Fintype.card Player := by omega
    have hC_nn : 0 ≤ C_bound := by dsimp only [C_bound]; positivity
    refine G.priceOfStability_le_of_posCost_games hC_nn fun ε hε ↦ ?_
    let G₁ := G.posCostPerturbGame ε (le_of_lt hε)
    have hpos₁ : ∀ e ∈ G₁.graph.edgeSet, 0 < G₁.cost e := fun e _ ↦
      G.posCostPerturbGame_cost_pos hε e
    have hmult₁ : ∀ i : Player, G₁.dst i = r := hmulticast
    obtain ⟨σ_opt₁, hopt₁⟩ := G₁.exists_optSocialCost_eq
    have hopt₁_nn : 0 ≤ G₁.optSocialCost := by
      rw [← hopt₁]; unfold socialCost; exact sum_nonneg fun e _ ↦ G₁.cost_nonneg e
    rcases eq_or_lt_of_le hopt₁_nn with hopt_zero | hopt_pos
    · have hsc_zero : G₁.socialCost σ_opt₁ = 0 := hopt₁.trans hopt_zero.symm
      have hno_act : ∀ e ∈ G₁.graph.edgeFinset, G₁.edgeLoad σ_opt₁ e = 0 := by
        intro e he
        by_contra hne0
        have hpos_l : 0 < G₁.edgeLoad σ_opt₁ e := Nat.pos_of_ne_zero hne0
        have he_act : e ∈ G₁.graph.edgeFinset.filter (fun e' ↦ 0 < G₁.edgeLoad σ_opt₁ e') :=
          mem_filter.mpr ⟨he, hpos_l⟩
        have hle_sc : G₁.cost e ≤ G₁.socialCost σ_opt₁ :=
          single_le_sum (fun e' _ ↦ G₁.cost_nonneg e') he_act
        have hc_pos : 0 < G₁.cost e := hpos₁ e (G₁.graph.mem_edgeFinset.mp he)
        linarith
      have hnash_zero : G₁.IsPureNash σ_opt₁ := by
        intro i p'
        have hpc_zero : G₁.playerCost σ_opt₁ i = 0 := by
          unfold playerCost
          apply sum_eq_zero
          intro e he
          have he_fin : e ∈ G₁.graph.edgeFinset :=
            G₁.graph.mem_edgeFinset.mpr
              ((σ_opt₁ i).1.edges_subset_edgeSet ((G₁.mem_pathEdgeFinset _ e).mp he))
          have hpos_l := G₁.edgeLoad_pos_of_mem he
          have hz := hno_act e he_fin
          omega
        rw [hpc_zero]
        exact G₁.playerCost_nonneg _ i
      refine G₁.priceOfStability_le_of_isPureNash hnash_zero hC_nn ?_
      rw [hsc_zero, ← hopt_zero, mul_zero]
    · have hE_ne : G₁.graph.edgeFinset.Nonempty := by
        by_contra hnot
        have hemp : G₁.graph.edgeFinset = ∅ := not_nonempty_iff_eq_empty.mp hnot
        have hsc0 : G₁.socialCost σ_opt₁ = 0 := by unfold socialCost; simp [hemp]
        linarith
      let c_min : ℝ := G₁.graph.edgeFinset.inf' hE_ne G₁.cost
      have hc_min_pos : 0 < c_min := by
        obtain ⟨e_min, he_min_mem, he_min_eq⟩ := exists_mem_eq_inf' hE_ne G₁.cost
        change 0 < G₁.graph.edgeFinset.inf' hE_ne G₁.cost
        rw [he_min_eq]
        exact hpos₁ e_min (G₁.graph.mem_edgeFinset.mp he_min_mem)
      let c_scale : ℝ :=
        max (((G₁.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2) / G₁.optSocialCost) (1 / c_min)
      have hc_scale_pos : 0 < c_scale :=
        lt_of_lt_of_le (div_pos zero_lt_one hc_min_pos) (le_max_right _ _)
      let G₂ := G₁.scaleGame c_scale (le_of_lt hc_scale_pos)
      rw [← G₁.priceOfStability_scaleGame_eq hc_scale_pos]
      have hpos₂ : ∀ e ∈ G₂.graph.edgeSet, 0 < G₂.cost e :=
        fun e he ↦ mul_pos hc_scale_pos (hpos₁ e he)
      have hge_one₂ : ∀ e ∈ G₂.graph.edgeFinset, 1 ≤ G₂.cost e := by
        intro e he
        have hc_le : c_min ≤ G₁.cost e := inf'_le G₁.cost he
        have hinv_le : 1 / c_min ≤ c_scale := le_max_right _ _
        calc (1 : ℝ)
            = (1 / c_min) * c_min := by field_simp [ne_of_gt hc_min_pos]
          _ ≤ c_scale * G₁.cost e :=
              mul_le_mul hinv_le hc_le (le_of_lt hc_min_pos) (le_of_lt hc_scale_pos)
          _ = G₂.cost e := rfl
      have hnorm₂ : (G₂.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2 ≤ G₂.optSocialCost := by
        rw [G₁.optSocialCost_scaleGame c_scale (le_of_lt hc_scale_pos)]
        have hmax₁ :
            ((G₁.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 2) / G₁.optSocialCost ≤ c_scale :=
          le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_right hmax₁ (le_of_lt hopt_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hopt_pos)] at hmul
        exact hmul
      let σ_opt₂ : G₂.Profile := σ_opt₁
      have hopt₂ : G₂.socialCost σ_opt₂ = G₂.optSocialCost := by
        calc G₂.socialCost σ_opt₂
            = c_scale * G₁.socialCost σ_opt₁ :=
              G₁.socialCost_scaleGame c_scale (le_of_lt hc_scale_pos) σ_opt₂
          _ = c_scale * G₁.optSocialCost := by rw [hopt₁]
          _ = G₂.optSocialCost :=
              (G₁.optSocialCost_scaleGame c_scale (le_of_lt hc_scale_pos)).symm
      obtain ⟨a, Q_left, Q, Q_right, hinj, hsurj, hQl_opt, hQ_opt, hQr_opt, htour₂⟩ :=
        G₂.exists_multicast_terminal_shortcut_tour σ_opt₂ r hopt₂ hmult₁ hcard_pos
      let n := Fintype.card Player
      have hn_pos : 0 < n := hcard_pos
      have hn_ge2 : 1 < n := by dsimp only [n]; omega
      let Q_step : ∀ s : ℕ, G₂.graph.Walk (G₂.src (a (s % n))) (G₂.src (a ((s + 1) % n))) :=
        fun s ↦
          if hs : s % n < n - 1 then
            G₂.castBothWalk_pf rfl
              (congrArg (fun x ↦ G₂.src (a x)) (by
                have h1 : s % n + 1 < n := by omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt hn_ge2, Nat.mod_eq_of_lt h1]))
              (Q (s % n))
          else
            G₂.castBothWalk_pf
              (congrArg (fun x ↦ G₂.src (a x)) (by
                have hlt : s % n < n := Nat.mod_lt s hn_pos
                omega))
              (congrArg (fun x ↦ G₂.src (a x)) (by
                have hlt : s % n < n := Nat.mod_lt s hn_pos
                have heq : s % n = n - 1 := by omega
                have h1 : (s + 1) % n = 0 := by
                  rw [Nat.add_mod, heq, Nat.mod_eq_of_lt hn_ge2,
                      show n - 1 + 1 = n from by omega, Nat.mod_self]
                exact h1.symm))
              (Q_right.append Q_left)
      let c_cyc : ℕ → ℝ := fun j ↦
        if j < n - 1 then G₂.walkCost (Q j)
        else if j = n - 1 then G₂.walkCost Q_right + G₂.walkCost Q_left
        else 0
      let c_step : ℕ → ℝ := fun s ↦ c_cyc (s % n)
      have hwalk_one_of_pos :
          ∀ {x y : V} (w : G₂.graph.Walk x y), 0 < G₂.walkCost w → 1 ≤ G₂.walkCost w := by
        intro x y w hw_pos
        cases w with
        | nil => rw [G₂.walkCost_nil] at hw_pos; exact False.elim (lt_irrefl 0 hw_pos)
        | cons hadj rest =>
          have hc : Walk.cons hadj rest = (Walk.cons hadj Walk.nil).append rest := rfl
          rw [hc, G₂.walkCost_append]
          have h1 : 1 ≤ G₂.walkCost (Walk.cons hadj Walk.nil) := by
            unfold walkCost
            simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero]
            exact hge_one₂ _ (G₂.graph.mem_edgeFinset.mpr hadj)
          linarith [G₂.walkCost_nonneg rest]
      have hc_cyc_nn : ∀ j : ℕ, 0 ≤ c_cyc j := by
        intro j; dsimp only [c_cyc]
        split_ifs
        · exact G₂.walkCost_nonneg _
        · exact add_nonneg (G₂.walkCost_nonneg _) (G₂.walkCost_nonneg _)
        · exact le_rfl
      have hc_cyc_one : ∀ j : ℕ, 0 < c_cyc j → 1 ≤ c_cyc j := by
        intro j hpos_j; dsimp only [c_cyc] at hpos_j ⊢
        split_ifs at hpos_j ⊢
        · exact hwalk_one_of_pos (Q j) hpos_j
        · by_cases hr_pos : 0 < G₂.walkCost Q_right
          · linarith [hwalk_one_of_pos Q_right hr_pos, G₂.walkCost_nonneg Q_left]
          · linarith [hwalk_one_of_pos Q_left (by linarith [G₂.walkCost_nonneg Q_right]),
              G₂.walkCost_nonneg Q_right]
        · exact False.elim (lt_irrefl 0 hpos_j)
      have hQl_opt_pos : ∀ e ∈ Q_left.edges, 0 < G₂.edgeLoad σ_opt₂ e :=
        fun e he ↦ (mem_filter.mp (hQl_opt e he)).2
      have hQstep_opt : ∀ s < 3 * n, ∀ e ∈ (Q_step s).edges, 0 < G₂.edgeLoad σ_opt₂ e := by
        intro s _ e he
        dsimp only [Q_step] at he
        by_cases hs : s % n < n - 1
        · rw [dite_eq_left_of_eq_true (eq_true hs)] at he
          erw [G₂.castBothWalk_edges_pf] at he
          exact (mem_filter.mp (hQ_opt (s % n) hs e he)).2
        · rw [dite_eq_right_of_eq_false (eq_false hs)] at he
          erw [G₂.castBothWalk_edges_pf] at he
          rw [Walk.edges_append, List.mem_append] at he
          rcases he with hr | hl
          · exact (mem_filter.mp (hQr_opt e hr)).2
          · exact (mem_filter.mp (hQl_opt e hl)).2
      have hc_step_nn : ∀ s < 3 * n, 0 ≤ c_step s := fun s _ ↦ hc_cyc_nn (s % n)
      have hc_step_one : ∀ s < 3 * n, 0 < c_step s → 1 ≤ c_step s :=
        fun s _ hp ↦ hc_cyc_one (s % n) hp
      have hQstep_cost : ∀ s < 3 * n, G₂.walkEdgeCost (Q_step s) ≤ c_step s := by
        intro s _
        dsimp only [Q_step, c_step, c_cyc]
        have hlt_n : s % n < n := Nat.mod_lt s hn_pos
        by_cases hs : s % n < n - 1
        · rw [dite_eq_left_of_eq_true (eq_true hs),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
          refine (le_of_eq ?_).trans (G₂.walkEdgeCost_le_walkCost (Q (s % n)))
          unfold walkEdgeCost
          congr 1
          ext e
          simp only [List.mem_toFinset]
          erw [G₂.castBothWalk_edges_pf]
        · have heq_n1 : s % n = n - 1 := by omega
          rw [dite_eq_right_of_eq_false (eq_false hs),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hs h),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h heq_n1),
              ← G₂.walkCost_append]
          refine (le_of_eq ?_).trans (G₂.walkEdgeCost_le_walkCost (Q_right.append Q_left))
          unfold walkEdgeCost
          congr 1
          ext e
          simp only [List.mem_toFinset]
          erw [G₂.castBothWalk_edges_pf]
      have hQl_end1 : G₂.walkEdgeCost Q_left ≤ c_step (n - 1) := by
        have hmod1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [c_step, c_cyc]
        rw [hmod1,
            ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl _) h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        linarith [G₂.walkEdgeCost_le_walkCost Q_left, G₂.walkCost_nonneg Q_right]
      have hQl_end3 : G₂.walkEdgeCost Q_left ≤ c_step (3 * n - 1) := by
        have h3_eq : 3 * n - 1 = 2 * n + (n - 1) := by omega
        have hmod3 : (3 * n - 1) % n = n - 1 := by
          rw [h3_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)]
        dsimp only [c_step, c_cyc]
        rw [hmod3,
            ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl _) h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        linarith [G₂.walkEdgeCost_le_walkCost Q_left, G₂.walkCost_nonneg Q_right]
      have hcyc_sum : (∑ j ∈ range n, c_cyc j) ≤ 2 * G₂.optSocialCost := by
        have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
        rw [← hn_eq, sum_range_succ]
        have h1 :
            (∑ j ∈ range (n - 1), c_cyc j) = ∑ j ∈ range (n - 1), G₂.walkCost (Q j) := by
          refine sum_congr rfl fun j hj ↦ ?_
          have hlt := mem_range.mp hj
          dsimp only [c_cyc]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
        have h2 : c_cyc (n - 1) = G₂.walkCost Q_right + G₂.walkCost Q_left := by
          dsimp only [c_cyc]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl _) h),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        rw [h1, h2]
        linarith
      have hstep_sum : (∑ s ∈ range (3 * n), c_step s) ≤ 6 * G₂.optSocialCost := by
        have h3n : 3 * n = (n + n) + n := by omega
        rw [h3n, sum_range_add, sum_range_add]
        have hcopy :
            ∀ k : ℕ, (∑ x ∈ range n, c_step (k * n + x)) = ∑ j ∈ range n, c_cyc j := by
          intro k
          refine sum_congr rfl fun x hx ↦ ?_
          dsimp only [c_step]
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (mem_range.mp hx)]
        have h0 := hcopy 0; simp only [zero_mul, zero_add] at h0
        have h1 := hcopy 1; simp only [one_mul] at h1
        have h2 := hcopy 2; rw [show 2 * n = n + n from two_mul n] at h2
        rw [h0, h1, h2]
        linarith
      obtain ⟨σ_star, hnash₂, hpot₂, hball₂⟩ :=
        hsched G₂ r hmult₁ hn129 hpos₂ hge_one₂ hnorm₂ σ_opt₂ hopt₂ a hinj hsurj
          Q_left Q_step c_step hQl_opt_pos hQstep_opt hc_step_nn hc_step_one hQstep_cost
          hQl_end1 hQl_end3 hstep_sum
      let m := 3 * n
      let Ref := (range m).filter fun s ↦ 0 < c_step s
      let pos_mid : Player → ℕ := fun p ↦
        (if hp : ∃ j < n, a j = p then hp.choose else 0) + n
      have hpos_le₂ : ∀ i : Player, pos_mid i ≤ m := by
        intro i; dsimp only [pos_mid, m]
        split_ifs with hp
        · have hlt := hp.choose_spec.1; omega
        · omega
      have href_one₂ : ∀ s ∈ Ref, 1 ≤ c_step s := by
        intro s hs
        rcases mem_filter.mp hs with ⟨hr, hps⟩
        exact hc_step_one s (mem_range.mp hr) hps
      have href_sum₂ : (∑ s ∈ Ref, c_step s) ≤ 6 * G₂.optSocialCost := by
        have hle_all : (∑ s ∈ Ref, c_step s) ≤ ∑ s ∈ range m, c_step s :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun s hs _ ↦ hc_step_nn s (mem_range.mp hs))
        exact hle_all.trans hstep_sum
      have hsc₂ :=
        G₂.multicast_posCost_socialCost_le_of_tripledTour_core128_crowding hpos₂ r hmult₁
          hcard_pos hnorm₂ hopt₂ hnash₂ hpot₂ m Ref c_step href_one₂ href_sum₂
          pos_mid hpos_le₂ C_wrap hC_wrap_nn M₀ hball₂
      exact G₂.priceOfStability_le_of_isPureNash hnash₂ hC_nn hsc₂

end TripledTourCore128MasterReduction

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
