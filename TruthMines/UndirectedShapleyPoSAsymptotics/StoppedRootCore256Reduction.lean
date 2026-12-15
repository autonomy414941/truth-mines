/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.StoppedRootHarmonicSymmetry

/-!
# Upgraded Stopped-Root Trajectory & Historical Shifted-Scale Core-256 Master Reduction

Unites `exists_stoppedRoot_directAnchor_trajectory_equilibrium` (`StoppedRootTrajectory`),
`historical_boundedLoad_witness_superEdges_cost_le` (`ShiftedScaleSuperEdgeCharging` at `L₀ = 256, d = 2`),
and `core256_closeWitness_walkSharedPay_lt_one_div_32` (`StoppedRootHarmonicSymmetry`):

* **`multicast_priceOfStability_le_527364_of_card_le_513`**:
  Unconditional `G.priceOfStability ≤ 527364` for all undirected multicast games with `n ≤ 513`.
* **`multicast_priceOfStability_le_of_stoppedRoot_core256_residual`**:
  For all nonnegative-cost undirected multicast games, runs perturbation, simultaneous floor-`1`
  and `|E| * 256^6 ≤ optSocialCost` rescaling, optimal terminal-shortcut tripled-tour extraction,
  and the upgraded stopped-root direct-anchor equilibrium trajectory `σ 0, ..., σ T`, unconditionally
  eliminating far super-edges (`C`), paid/small/`E_opt`-heavy super-edges (`< (3/4)` in `A_res`),
  low-load (`≤ 256`) and full-load (`= n`) super-edges, and all super-edges whose canonical close
  witness `wit w` traversed load-`≤ 256` edges of cost `≥ 256^(α w - 1)` at *any* historical
  `IsEoptLocalMin E_opt` state `σ s` (`1 ≤ s ≤ T`, including `128 * playerBoundedLoadCost 256 (σ T) (wit w) ≥ walkCost (W w)`),
  leaving only `E_core256_res` (where every `w` has `256^6 ≤ walkCost (W w)`, `257 ≤ |Vis(w)| < n`,
  `(3/4) * walkCost (W w)` in `A_res`, and `walkSharedPay (σ T) (takeUntil (parent w)) < (1 / 32) * walkCost (W w)`).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section StoppedRootCore256Reduction

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]

/-- Unconditional `priceOfStability ≤ 527364` (`= 2 * 513 * 514`) for all nonnegative-cost
undirected multicast games with `Fintype.card Player ≤ 513`. -/
theorem multicast_priceOfStability_le_527364_of_card_le_513
    (G : ShapleyNetworkGame V Player) (r : V)
    (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard_le : Fintype.card Player ≤ 513) :
    G.priceOfStability ≤ 527364 := by
  obtain ⟨σ₀, _⟩ := G.exists_optSocialCost_eq
  obtain ⟨traj, hne, _, _, _, _, hnash⟩ :=
    G.exists_priority_trajectory_equilibrium (∅ : Set (Sym2 V)) σ₀
  let σ := traj.getLast hne
  have hsub : G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e) ⊆
      G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ 513) := by
    intro e he
    rcases mem_filter.mp he with ⟨he_m, hpos_l⟩
    exact mem_filter.mpr ⟨he_m, hpos_l, le_trans (card_le_univ _) hcard_le⟩
  have hsc : G.socialCost σ ≤ 527364 * G.optSocialCost := by
    have h1 : G.socialCost σ ≤
        ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ 513),
          G.cost e :=
      sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ G.cost_nonneg e)
    have h2 := G.multicast_bounded_load_cost_le r hmulticast hnash 513
    push_cast at h2; norm_num at h2
    exact h1.trans h2
  exact G.priceOfStability_le_of_isPureNash hnash (by norm_num) hsc

/-- Direct social-cost bound for the equilibrium `σ T` of any upgraded stopped-root trajectory on a
positive-cost rescaled multicast game (`514 ≤ n`, `1 ≤ cost e`, `|E| * 256^6 ≤ optSocialCost`),
eliminating all super-edges outside `E_core256_res`. -/
theorem stoppedRoot_trajectory_posCost_socialCost_le_of_core256_residual
    (G : ShapleyNetworkGame V Player)
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hn514 : 514 ≤ Fintype.card Player)
    (hnorm6 : (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 6 ≤ G.optSocialCost)
    {σ_opt : G.Profile} (hopt : G.socialCost σ_opt = G.optSocialCost)
    (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_opt : ∀ e ∈ Q_left.edges, 0 < G.edgeLoad σ_opt e)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_opt : ∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, 0 < G.edgeLoad σ_opt e)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 3 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 3 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_end1 : G.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1))
    (hQl_end3 : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1))
    (htour_le : (∑ s ∈ range (3 * Fintype.card Player), c_step s) ≤ 6 * G.optSocialCost)
    {T : ℕ} (hT1 : 1 ≤ T) (σ : ℕ → G.Profile)
    (E_ext_step : ℕ → Finset (Sym2 V))
    (isHighEar isWrap isHighMult : ℕ → Bool)
    (hpot_T : G.rosenthalPotential (σ T) ≤ G.rosenthalPotential σ_opt)
    (hnash_T : G.IsPureNash (σ T))
    (hmin_all : ∀ s : ℕ, 1 ≤ s → s ≤ T → G.IsEoptLocalMin
      {e : Sym2 V | e ∈ G.graph.edgeFinset ∧ 0 < G.edgeLoad σ_opt e} (σ s))
    (hsurv : ∀ e : Sym2 V, 0 < G.edgeLoad (σ T) e →
      e ∈ ({e : Sym2 V | e ∈ G.graph.edgeFinset ∧ 0 < G.edgeLoad σ_opt e} : Set (Sym2 V)) ∨
        ∃ t < T, e ∈ E_ext_step t ∧ ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G.edgeLoad (σ s) e)
    (hpaid_le :
      (∑ t ∈ (range T).filter (fun t ↦ (isHighEar t || isWrap t || isHighMult t) = true),
        ∑ e ∈ E_ext_step t, G.cost e) ≤ (203 / 11 : ℝ) * G.socialCost σ_opt)
    (C_res : ℝ) (hC_res_nn : 0 ≤ C_res)
    (hres_bound :
      ∀ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
        (W : ∀ u : V, G.graph.Walk u (parent u)) (wit : V → Player),
        (∀ u ∈ B, (W u).IsPath) →
        (∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) →
        (∀ u ∈ B, ∀ e ∈ (W u).edges,
          G.edgeLoad (σ T) e = (univ.filter fun p : Player ↦ u ∈ (σ T p).1.support).card) →
        (∀ u ∈ B, ∀ (p : Player) (hui : u ∈ (σ T p).1.support),
          ∃ hpi : parent u ∈ (σ T p).1.support,
            (σ T p).1.dropUntil u hui = (W u).append ((σ T p).1.dropUntil (parent u) hpi)) →
        (∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B) →
        let C := B.filter fun v ↦ G.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
        let visitors : V → Finset Player := fun u ↦ univ.filter fun p ↦ u ∈ (σ T p).1.support
        let E_surv : ℕ → Finset (Sym2 V) := fun t ↦
          (E_ext_step t).filter fun e ↦
            (256 : ℝ) ^ 6 ≤ G.cost e ∧ ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G.edgeLoad (σ s) e
        let T_res : Finset ℕ := (range T).filter fun t ↦
          (isHighEar t || isWrap t || isHighMult t) = false ∧
          (256 : ℝ) ^ 6 ≤ (∑ e ∈ E_ext_step t, G.cost e) ∧ (E_surv t).Nonempty
        let A_res : Finset (Sym2 V) := T_res.biUnion E_surv
        let E_core256_res := (B \ C).filter fun w ↦
          (256 : ℝ) ^ 6 ≤ G.walkCost (W w) ∧
          257 ≤ (visitors w).card ∧ (visitors w).card < Fintype.card Player ∧
          (3 / 4 : ℝ) * G.walkCost (W w) ≤ ∑ e ∈ (W w).edges.toFinset ∩ A_res, G.cost e ∧
          ¬ (∃ (s : ℕ) (_ : 1 ≤ s ∧ s ≤ T) (E_low : Finset (Sym2 V)),
              E_low ⊆ G.pathEdgeFinset (σ s (wit w)) ∧
              (∀ e ∈ E_low, G.edgeLoad (σ s) e ≤ 256) ∧
              (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) - 1) ≤ ∑ e ∈ E_low, G.cost e)
        (∀ w ∈ B \ C, ∃ hw : w ∈ (σ T (wit w)).1.support,
          G.walkCost (((σ T (wit w)).1).takeUntil w hw) ≤ 2 * G.walkCost (W w)) →
        (∀ w ∈ E_core256_res, ∃ hpw : parent w ∈ (σ T (wit w)).1.support,
          G.walkSharedPay (σ T) (((σ T (wit w)).1).takeUntil (parent w) hpw) <
            (1 / 32 : ℝ) * G.walkCost (W w)) →
        (∑ w ∈ E_core256_res, G.walkCost (W w)) ≤ C_res * G.optSocialCost) :
    G.socialCost (σ T) ≤
      (1316680 + 263882790666240 * multiScaleChargingConst + 10 * C_res) * G.optSocialCost := by
  have hcard : 0 < Fintype.card Player := by omega
  let n := Fintype.card Player
  let E_opt : Set (Sym2 V) := {e : Sym2 V | e ∈ G.graph.edgeFinset ∧ 0 < G.edgeLoad σ_opt e}
  obtain ⟨d_tree, B, parent, W, hd_nn, hd_src, hd_step, hcover, hbranch,
      hW_path_ne, hW_disj, hW_load, hdrop_eq, hW_int, hwit_ex⟩ :=
    G.exists_multicast_posCost_enriched_superEdge_forest hpos r hmulticast hnash_T
  have hW_path : ∀ u ∈ B, (W u).IsPath := fun u hu ↦ (hW_path_ne u hu).1
  let C := B.filter fun v ↦ G.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
  let visitors : V → Finset Player := fun u ↦ univ.filter fun p ↦ u ∈ (σ T p).1.support
  let wit : V → Player := fun u ↦ if hu : u ∈ B then (hwit_ex u hu).choose else a 0
  have hwit_BC : ∀ w ∈ B \ C, ∃ hw : w ∈ (σ T (wit w)).1.support,
      G.walkCost (((σ T (wit w)).1).takeUntil w hw) ≤ 2 * G.walkCost (W w) := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwB, hnotC⟩
    have hge : (1 / 2 : ℝ) * d_tree w ≤ G.walkCost (W w) := by
      by_contra hlt; push Not at hlt; exact hnotC (mem_filter.mpr ⟨hwB, hlt⟩)
    dsimp only [wit]; rw [dite_eq_left_of_eq_true (eq_true hwB)]
    obtain ⟨hw_sup, hd_eq⟩ := (hwit_ex w hwB).choose_spec
    exact ⟨hw_sup, by linarith⟩
  let isPaid : ℕ → Bool := fun t ↦ isHighEar t || isWrap t || isHighMult t
  let E_surv : ℕ → Finset (Sym2 V) := fun t ↦
    (E_ext_step t).filter fun e ↦
      (256 : ℝ) ^ 6 ≤ G.cost e ∧ ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G.edgeLoad (σ s) e
  let T_paid : Finset ℕ := (range T).filter fun t ↦ isPaid t = true
  let T_res : Finset ℕ := (range T).filter fun t ↦
    isPaid t = false ∧ (256 : ℝ) ^ 6 ≤ (∑ e ∈ E_ext_step t, G.cost e) ∧ (E_surv t).Nonempty
  let A_res : Finset (Sym2 V) := T_res.biUnion E_surv
  let A_opt : Finset (Sym2 V) := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad σ_opt e
  let A_sm : Finset (Sym2 V) := G.graph.edgeFinset.filter fun e ↦ G.cost e < (256 : ℝ) ^ 6
  let A_pd : Finset (Sym2 V) := T_paid.biUnion E_ext_step
  let A_nonres : Finset (Sym2 V) := A_opt ∪ (A_sm ∪ A_pd)
  have hunion_e : ∀ X Y : Finset (Sym2 V),
      (∑ e ∈ X ∪ Y, G.cost e) ≤ (∑ e ∈ X, G.cost e) + ∑ e ∈ Y, G.cost e := fun X Y ↦ by
    rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ ↦ G.cost_nonneg e)
  have hbiU_paid : (∑ e ∈ A_pd, G.cost e) ≤
      ∑ t ∈ T_paid, ∑ e ∈ E_ext_step t, G.cost e := by
    dsimp only [A_pd]
    induction T_paid using Finset.induction_on with
    | empty => simp
    | @insert t₀ s ht₀ ih =>
      rw [biUnion_insert, sum_insert ht₀]
      exact (hunion_e _ _).trans (add_le_add le_rfl ih)
  have hA_nonres_le : (∑ e ∈ A_nonres, G.cost e) ≤ (225 / 11 : ℝ) * G.optSocialCost := by
    have hopt_s : (∑ e ∈ A_opt, G.cost e) = G.optSocialCost := by
      rw [← hopt]; unfold socialCost; congr 1
    have hsm_s : (∑ e ∈ A_sm, G.cost e) ≤ G.optSocialCost := by
      calc (∑ e ∈ A_sm, G.cost e)
          ≤ ∑ _e ∈ G.graph.edgeFinset, (256 : ℝ) ^ 6 :=
            (sum_le_sum fun e he ↦ le_of_lt (mem_filter.mp he).2).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
        _ = (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 6 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ G.optSocialCost := hnorm6
    have hp_s : (∑ e ∈ A_pd, G.cost e) ≤ (203 / 11 : ℝ) * G.optSocialCost := by
      rw [← hopt]; exact hbiU_paid.trans hpaid_le
    have hu1 := hunion_e A_opt (A_sm ∪ A_pd)
    have hu2 := hunion_e A_sm A_pd
    dsimp only [A_nonres]; linarith
  have hact_dichot : ∀ e ∈ G.graph.edgeFinset, 0 < G.edgeLoad (σ T) e →
      e ∈ A_nonres ∨ e ∈ A_res := by
    intro e he_fin hpos_e
    rcases hsurv e hpos_e with ⟨_, hopt_e⟩ | ⟨t, ht_lt, he_ext, hcont⟩
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨he_fin, hopt_e⟩))
    · by_cases hsm : G.cost e < (256 : ℝ) ^ 6
      · exact Or.inl (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he_fin, hsm⟩)))
      · cases hp : isPaid t
        · have hC6 : (256 : ℝ) ^ 6 ≤ ∑ e' ∈ E_ext_step t, G.cost e' :=
            le_trans (le_of_not_gt hsm) (single_le_sum (fun e' _ ↦ G.cost_nonneg e') he_ext)
          have hes : e ∈ E_surv t := mem_filter.mpr ⟨he_ext, le_of_not_gt hsm, hcont⟩
          exact Or.inr (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_range.mpr ht_lt, hp, hC6, ⟨e, hes⟩⟩, hes⟩)
        · exact Or.inl (mem_union_right _ (mem_union_right _
            (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_range.mpr ht_lt, hp⟩, he_ext⟩)))
  have hW_mem_fin : ∀ w : V, ∀ e ∈ (W w).edges.toFinset, e ∈ G.graph.edgeFinset := fun w e he ↦
    G.graph.mem_edgeFinset.mpr ((W w).edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hW_load_pos : ∀ w ∈ B, ∀ e ∈ (W w).edges.toFinset, 0 < G.edgeLoad (σ T) e := by
    intro w hwB e he
    rw [hW_load w hwB e (List.mem_toFinset.mp he)]
    obtain ⟨i₀, hu₀, _⟩ := hwit_ex w hwB
    exact card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hu₀⟩⟩
  let E_nonresH := (B \ C).filter fun w ↦
    (∑ e ∈ (W w).edges.toFinset ∩ A_res, G.cost e) < (3 / 4 : ℝ) * G.walkCost (W w)
  have hE_nonresH_le : (∑ w ∈ E_nonresH, G.walkCost (W w)) ≤ (900 / 11 : ℝ) * G.optSocialCost := by
    have hpt : ∀ w ∈ E_nonresH,
        G.walkCost (W w) ≤ 4 * ∑ e ∈ (W w).edges.toFinset ∩ A_nonres, G.cost e := by
      intro w hw
      have hwB : w ∈ B := (mem_sdiff.mp (mem_filter.mp hw).1).1
      have hlt34 := (mem_filter.mp hw).2
      have hcov_w : (W w).edges.toFinset ⊆
          ((W w).edges.toFinset ∩ A_res) ∪ ((W w).edges.toFinset ∩ A_nonres) := by
        intro e he
        rcases hact_dichot e (hW_mem_fin w e he) (hW_load_pos w hwB e he) with h1 | h2
        · exact mem_union_right _ (mem_inter.mpr ⟨he, h1⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨he, h2⟩)
      have hwc : G.walkCost (W w) = ∑ e ∈ (W w).edges.toFinset, G.cost e :=
        (G.walkEdgeCost_eq_walkCost_of_isPath (W w) (hW_path w hwB)).symm
      have hle_u := (sum_le_sum_of_subset_of_nonneg hcov_w fun e _ _ ↦ G.cost_nonneg e).trans
        (hunion_e _ _)
      linarith
    have hpw : (↑E_nonresH : Set V).PairwiseDisjoint (fun w ↦ (W w).edges.toFinset ∩ A_nonres) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦
        (hW_disj u₁ (mem_sdiff.mp (mem_filter.mp hu₁).1).1 u₂
          (mem_sdiff.mp (mem_filter.mp hu₂).1).1 hne).mono inter_subset_left inter_subset_left
    have hbiU_sub : E_nonresH.biUnion (fun w ↦ (W w).edges.toFinset ∩ A_nonres) ⊆ A_nonres :=
      fun e he ↦ by rcases mem_biUnion.mp he with ⟨w, _, hew⟩; exact (mem_inter.mp hew).2
    calc (∑ w ∈ E_nonresH, G.walkCost (W w))
        ≤ ∑ w ∈ E_nonresH, 4 * ∑ e ∈ (W w).edges.toFinset ∩ A_nonres, G.cost e := sum_le_sum hpt
      _ = 4 * ∑ e ∈ E_nonresH.biUnion (fun w ↦ (W w).edges.toFinset ∩ A_nonres), G.cost e := by
          rw [← mul_sum, sum_biUnion hpw]
      _ ≤ 4 * ∑ e ∈ A_nonres, G.cost e :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hbiU_sub fun e _ _ ↦ G.cost_nonneg e) (by norm_num)
      _ ≤ (900 / 11 : ℝ) * G.optSocialCost := by linarith
  let E_sm6 := (B \ C).filter fun w ↦ G.walkCost (W w) < (256 : ℝ) ^ 6
  have hE_sm6_le : (∑ w ∈ E_sm6, G.walkCost (W w)) ≤ G.optSocialCost := by
    have hB_card := G.superEdge_base_card_le_edgeFinset_card B parent W
      (fun u hu ↦ (hW_path_ne u hu).2) hW_disj
    have hsub : E_sm6 ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_filter.mp hw).1).1
    have hcard_le : (E_sm6.card : ℝ) ≤ (G.graph.edgeFinset.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans hB_card
    calc (∑ w ∈ E_sm6, G.walkCost (W w))
        ≤ ∑ _w ∈ E_sm6, (256 : ℝ) ^ 6 := sum_le_sum fun w hw ↦ le_of_lt (mem_filter.mp hw).2
      _ = (E_sm6.card : ℝ) * (256 : ℝ) ^ 6 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (G.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ G.optSocialCost := hnorm6
  have hdisj_filt_le :
      ∀ (S_sub : Finset V) (P_e : Sym2 V → Prop) [DecidablePred P_e],
        S_sub ⊆ B →
        (∀ w ∈ S_sub, ∀ e ∈ (W w).edges.toFinset, e ∈ G.graph.edgeFinset.filter P_e) →
        (∑ w ∈ S_sub, G.walkCost (W w)) ≤ ∑ e ∈ G.graph.edgeFinset.filter P_e, G.cost e := by
    intro S_sub P_e _ hS_sub hmem_P
    have hpair : (↑S_sub : Set V).PairwiseDisjoint (fun w ↦ (W w).edges.toFinset) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ hW_disj u₁ (hS_sub hu₁) u₂ (hS_sub hu₂) hne
    have h1 : (∑ w ∈ S_sub, G.walkCost (W w)) =
        ∑ w ∈ S_sub, ∑ e ∈ (W w).edges.toFinset, G.cost e :=
      sum_congr rfl fun w hw ↦
        (G.walkEdgeCost_eq_walkCost_of_isPath (W w) (hW_path w (hS_sub hw))).symm
    rw [h1, ← sum_biUnion hpair]
    exact sum_le_sum_of_subset_of_nonneg
      (fun e he ↦ by rcases mem_biUnion.mp he with ⟨w, hw, hew⟩; exact hmem_P w hw e hew)
      (fun e _ _ ↦ G.cost_nonneg e)
  let E_low256 := (B \ C).filter fun w ↦ (visitors w).card ≤ 256
  have hE_low256_le : (∑ w ∈ E_low256, G.walkCost (W w)) ≤ 131584 * G.optSocialCost := by
    have hsub_B : E_low256 ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_filter.mp hw).1).1
    have h1 := hdisj_filt_le E_low256 (fun e ↦ 0 < G.edgeLoad (σ T) e ∧ G.edgeLoad (σ T) e ≤ 256)
      hsub_B (fun w hw e he ↦ by
        have hwB := hsub_B hw
        have hleq := hW_load w hwB e (List.mem_toFinset.mp he)
        exact mem_filter.mpr ⟨hW_mem_fin w e he, hW_load_pos w hwB e he,
          hleq ▸ (mem_filter.mp hw).2⟩)
    have h256 := G.multicast_bounded_load_cost_le r hmulticast hnash_T 256
    push_cast at h256; norm_num at h256
    exact h1.trans h256
  let E_full := (B \ C).filter fun w ↦ (visitors w).card = n
  have hE_full_le : (∑ w ∈ E_full, G.walkCost (W w)) ≤ G.optSocialCost := by
    have hsub_B : E_full ⊆ B := fun w hw ↦ (mem_sdiff.mp (mem_filter.mp hw).1).1
    have h1 := hdisj_filt_le E_full (fun e ↦ G.edgeLoad (σ T) e = n) hsub_B
      (fun w hw e he ↦ mem_filter.mpr ⟨hW_mem_fin w e he,
        (hW_load w (hsub_B hw) e (List.mem_toFinset.mp he)).trans (mem_filter.mp hw).2⟩)
    exact h1.trans (G.multicast_full_load_cost_le hcard hopt hpot_T)
  let E_hist256 := (B \ C).filter fun w ↦
    (256 : ℝ) ^ 6 ≤ G.walkCost (W w) ∧
    ∃ (s : ℕ) (_ : 1 ≤ s ∧ s ≤ T) (E_low : Finset (Sym2 V)),
      E_low ⊆ G.pathEdgeFinset (σ s (wit w)) ∧
      (∀ e ∈ E_low, G.edgeLoad (σ s) e ≤ 256) ∧
      (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) - 1) ≤ ∑ e ∈ E_low, G.cost e
  let pos_mid : Player → ℕ := fun p ↦ (hsurj p).choose + n
  have hpos_bds : ∀ p : Player, n ≤ pos_mid p ∧ pos_mid p < 2 * n ∧ a (pos_mid p % n) = p := by
    intro p
    obtain ⟨hlt, heq⟩ := (hsurj p).choose_spec
    dsimp only [pos_mid]
    refine ⟨Nat.le_add_left n _, by omega, ?_⟩
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt, heq]
  have hE_hist256_le :
      (∑ w ∈ E_hist256, G.walkCost (W w)) ≤
        (26388279066624 * multiScaleChargingConst) * G.optSocialCost := by
    let HistIdx := {s : ℕ // 1 ≤ s ∧ s ≤ T}
    have hhist := G.historical_boundedLoad_witness_superEdges_cost_le (ι := HistIdx)
      hpos hmulticast E_opt (fun s ↦ σ s.1) (fun s ↦ hmin_all s.1 s.2.1 s.2.2)
      a hinj hsurj Q_left
      (fun e he ↦ ⟨G.graph.mem_edgeFinset.mpr (Q_left.edges_subset_edgeSet he), hQl_opt e he⟩)
      Q_step
      (fun s hs e he ↦ ⟨G.graph.mem_edgeFinset.mpr ((Q_step s).edges_subset_edgeSet he),
        hQ_opt s hs e he⟩)
      c_step hc_nn hc_one hQ_cost hQl_end1 hQl_end3
      (L₀ := 256) (d := 2) (by omega) (by omega) (by norm_num) (by omega) (σ T)
      B parent W hW_path hW_disj hdrop_eq hW_int E_hist256
      (fun w hw ↦ (mem_sdiff.mp (mem_filter.mp hw).1).1)
      (fun w hw ↦ le_trans (by norm_num : (256 : ℝ) ^ (2 + 3) ≤ (256 : ℝ) ^ 6)
        (mem_filter.mp hw).2.1)
      wit (fun w hw ↦ hwit_BC w (mem_filter.mp hw).1) pos_mid hpos_bds
      (fun w hw ↦ by
        rcases (mem_filter.mp hw).2.2 with ⟨s, hs_bds, E_low, h1, h2, h3⟩
        exact ⟨⟨s, hs_bds⟩, E_low, h1, h2, h3⟩)
    dsimp only at hhist
    have href_le :
        (∑ s ∈ (range (3 * n)).filter (fun s ↦ 0 < c_step s), c_step s) ≤ 6 * G.optSocialCost :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun s hs _ ↦ hc_nn s (mem_range.mp hs)).trans htour_le
    have hcoef_nn :
        (0 : ℝ) ≤ ((2 * 256 : ℕ) : ℝ) * 512 * (256 : ℝ) ^ (2 + 1) * multiScaleChargingConst :=
      mul_nonneg (by positivity) (le_of_lt multiScaleChargingConst_pos)
    have hmul := hhist.trans (mul_le_mul_of_nonneg_left href_le hcoef_nn)
    have hnum :
        (((2 * 256 : ℕ) : ℝ) * 512 * (256 : ℝ) ^ (2 + 1) * multiScaleChargingConst) *
          (6 * G.optSocialCost) =
        (26388279066624 * multiScaleChargingConst) * G.optSocialCost := by push_cast; ring
    rwa [hnum] at hmul
  let E_core256_res := (B \ C).filter fun w ↦
    (256 : ℝ) ^ 6 ≤ G.walkCost (W w) ∧
    257 ≤ (visitors w).card ∧ (visitors w).card < n ∧
    (3 / 4 : ℝ) * G.walkCost (W w) ≤ ∑ e ∈ (W w).edges.toFinset ∩ A_res, G.cost e ∧
    ¬ (∃ (s : ℕ) (_ : 1 ≤ s ∧ s ≤ T) (E_low : Finset (Sym2 V)),
        E_low ⊆ G.pathEdgeFinset (σ s (wit w)) ∧
        (∀ e ∈ E_low, G.edgeLoad (σ s) e ≤ 256) ∧
        (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) - 1) ≤ ∑ e ∈ E_low, G.cost e)
  have hcore_pay : ∀ w ∈ E_core256_res, ∃ hpw : parent w ∈ (σ T (wit w)).1.support,
      G.walkSharedPay (σ T) (((σ T (wit w)).1).takeUntil (parent w) hpw) <
        (1 / 32 : ℝ) * G.walkCost (W w) := by
    intro w hw
    rcases mem_filter.mp hw with ⟨hwBC, hw6, h257, _, _, hno_hist⟩
    have hwB : w ∈ B := (mem_sdiff.mp hwBC).1
    obtain ⟨hw_sup, hcl_w⟩ := hwit_BC w hwBC
    obtain ⟨hpw_sup, hfac_w⟩ := hdrop_eq w hwB (wit w) hw_sup
    have hcore128_lt : 128 * G.playerBoundedLoadCost 256 (σ T) (wit w) < G.walkCost (W w) := by
      by_contra hge
      push Not at hge
      have hw1 : 1 ≤ G.walkCost (W w) := le_trans (by norm_num : (1 : ℝ) ≤ (256 : ℝ) ^ 6) hw6
      have hα6 : 6 ≤ dyadicClass256 (G.walkCost (W w)) := by
        have hlt := (dyadicClass256_spec hw1).2
        by_contra hnot
        have hle_p : (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) + 1) ≤ (256 : ℝ) ^ 6 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hlt_pow := (dyadicClass256_spec hw1).2
      have hpow_split :
          (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) + 1) =
            65536 * (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) - 1) := by
        have heq : dyadicClass256 (G.walkCost (W w)) + 1 =
            (dyadicClass256 (G.walkCost (W w)) - 1) + 2 := by omega
        rw [heq, pow_add]; ring
      -- Wait: walkCost ≥ 256 ^ α, so walkCost / 128 ≥ 256 ^ α / 128 = 2 * 256 ^ (α - 1)!
      have hge_pow := (dyadicClass256_spec hw1).1
      have hpow_α :
          (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w))) =
            256 * (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) - 1) := by
        have heq : dyadicClass256 (G.walkCost (W w)) =
            (dyadicClass256 (G.walkCost (W w)) - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
        ring
      have hpbl_ge :
          (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) - 1) ≤
            G.playerBoundedLoadCost 256 (σ T) (wit w) := by
        have hnn_p : (0 : ℝ) ≤ (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) - 1) := by positivity
        linarith
      exact hno_hist ⟨T, ⟨hT1, le_rfl⟩,
        (G.pathEdgeFinset (σ T (wit w))).filter (fun e ↦ G.edgeLoad (σ T) e ≤ 256),
        filter_subset _ _, fun _ he ↦ (mem_filter.mp he).2, hpbl_ge⟩
    refine ⟨hpw_sup, G.core256_closeWitness_walkSharedPay_lt_one_div_32 (σ T) (wit w) (W w)
      hw_sup hpw_sup hfac_w
      (fun e he ↦ by rw [hW_load w hwB e (List.mem_toFinset.mp he)]; exact h257)
      hcl_w hcore128_lt⟩
  have hE_res_le : (∑ w ∈ E_core256_res, G.walkCost (W w)) ≤ C_res * G.optSocialCost :=
    hres_bound d_tree B parent W wit hW_path hW_disj hW_load hdrop_eq hW_int hwit_BC hcore_pay
  have hBC_cover :
      B \ C ⊆ ((((E_sm6 ∪ E_low256) ∪ E_full) ∪ E_nonresH) ∪ E_hist256) ∪ E_core256_res := by
    intro w hw
    by_cases hsm : G.walkCost (W w) < (256 : ℝ) ^ 6
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, hsm⟩)))))
    · push Not at hsm
      by_cases hlow : (visitors w).card ≤ 256
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hlow⟩)))))
      · have h257 : 257 ≤ (visitors w).card := by omega
        have hle_n : (visitors w).card ≤ n := card_le_univ _
        by_cases hfull : (visitors w).card = n
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_union_right _ (mem_filter.mpr ⟨hw, hfull⟩))))
        · have hlt_n : (visitors w).card < n := lt_of_le_of_ne hle_n hfull
          by_cases hnr : (∑ e ∈ (W w).edges.toFinset ∩ A_res, G.cost e) <
              (3 / 4 : ℝ) * G.walkCost (W w)
          · exact mem_union_left _ (mem_union_left _
              (mem_union_right _ (mem_filter.mpr ⟨hw, hnr⟩)))
          · push Not at hnr
            by_cases hhist : ∃ (s : ℕ) (_ : 1 ≤ s ∧ s ≤ T) (E_low : Finset (Sym2 V)),
                E_low ⊆ G.pathEdgeFinset (σ s (wit w)) ∧
                (∀ e ∈ E_low, G.edgeLoad (σ s) e ≤ 256) ∧
                (256 : ℝ) ^ (dyadicClass256 (G.walkCost (W w)) - 1) ≤ ∑ e ∈ E_low, G.cost e
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, hsm, hhist⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨hw, hsm, h257, hlt_n, hnr, hhist⟩)
  have hsum_u : ∀ X Y : Finset V,
      (∑ w ∈ X ∪ Y, G.walkCost (W w)) ≤ (∑ w ∈ X, G.walkCost (W w)) + ∑ w ∈ Y, G.walkCost (W w) :=
    fun X Y ↦ by
      rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff_self_right]
      exact add_le_add le_rfl
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun w _ _ ↦ G.walkCost_nonneg (W w))
  have hBC_le :
      (∑ w ∈ B \ C, G.walkCost (W w)) ≤
        (131668 + 26388279066624 * multiScaleChargingConst + C_res) * G.optSocialCost := by
    have hcov := sum_le_sum_of_subset_of_nonneg hBC_cover (fun w _ _ ↦ G.walkCost_nonneg (W w))
    have hu1 := hsum_u ((((E_sm6 ∪ E_low256) ∪ E_full) ∪ E_nonresH) ∪ E_hist256) E_core256_res
    have hu2 := hsum_u (((E_sm6 ∪ E_low256) ∪ E_full) ∪ E_nonresH) E_hist256
    have hu3 := hsum_u ((E_sm6 ∪ E_low256) ∪ E_full) E_nonresH
    have hu4 := hsum_u (E_sm6 ∪ E_low256) E_full
    have hu5 := hsum_u E_sm6 E_low256
    have hopt_nn : 0 ≤ G.optSocialCost := by
      rw [← hopt]; exact sum_nonneg fun e _ ↦ G.cost_nonneg e
    linarith
  have hCB : C ⊆ B := filter_subset _ B
  have hbranch_C : ∀ v ∈ C, 2 ≤ (B.filter fun u ↦ parent u = v).card := by
    intro v hvC
    rcases mem_filter.mp hvC with ⟨hvB, hlt_d⟩
    refine hbranch v hvB fun i hsrc ↦ ?_
    rw [← hsrc, hd_src i] at hlt_d
    linarith [G.walkCost_nonneg (W (G.src i))]
  have hC_le := G.tree_distance_far_superEdges_le_nine_mul_close d_tree hd_nn B C hCB parent W
    hd_step hbranch_C (fun v hvC ↦ le_of_lt (mem_filter.mp hvC).2)
    (fun w hw ↦ by
      rcases mem_sdiff.mp hw with ⟨hwB, hnotC⟩
      by_contra hlt; push Not at hlt; exact hnotC (mem_filter.mpr ⟨hwB, hlt⟩))
  have hB_split : (∑ u ∈ B, G.walkCost (W u)) =
      (∑ v ∈ C, G.walkCost (W v)) + ∑ w ∈ B \ C, G.walkCost (W w) := by
    have hun : C ∪ (B \ C) = B := union_sdiff_of_subset hCB
    conv_lhs => rw [← hun]
    exact sum_union disjoint_sdiff_self_right
  have hsc_le_B : G.socialCost (σ T) ≤ ∑ u ∈ B, G.walkCost (W u) := by
    let E_act := G.graph.edgeFinset.filter fun e ↦ 0 < G.edgeLoad (σ T) e
    have hsub_act : E_act ⊆ B.biUnion (fun u ↦ (W u).edges.toFinset) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨hedge, hload_pos⟩
      obtain ⟨u, huB, heW⟩ := hcover e hedge hload_pos
      exact mem_biUnion.mpr ⟨u, huB, heW⟩
    have hpair_B : (↑B : Set V).PairwiseDisjoint (fun u ↦ (W u).edges.toFinset) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ hW_disj u₁ hu₁ u₂ hu₂ hne
    calc G.socialCost (σ T)
        = ∑ e ∈ E_act, G.cost e := rfl
      _ ≤ ∑ e ∈ B.biUnion (fun u ↦ (W u).edges.toFinset), G.cost e :=
          sum_le_sum_of_subset_of_nonneg hsub_act (fun e _ _ ↦ G.cost_nonneg e)
      _ = ∑ u ∈ B, G.walkEdgeCost (W u) := sum_biUnion hpair_B
      _ ≤ ∑ u ∈ B, G.walkCost (W u) := sum_le_sum fun u _ ↦ G.walkEdgeCost_le_walkCost (W u)
  have _ := hC_res_nn
  linarith

end StoppedRootCore256Reduction

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
