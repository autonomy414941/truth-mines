/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.StoppedRootCore256Reduction

/-!
# End-to-End General Nonnegative-Cost Multicast `priceOfStability` Master Reduction on the Upgraded Stopped-Root Trajectory

Connects `multicast_priceOfStability_le_527364_of_card_le_513`, strict-positivity perturbation,
simultaneous floor-`1` and `|E| * 256^6 ≤ optSocialCost` rescaling, optimal terminal-shortcut
tripled-tour extraction, `exists_stoppedRoot_directAnchor_trajectory_equilibrium`
(`StoppedRootTrajectory`), and `stoppedRoot_trajectory_posCost_socialCost_le_of_core256_residual`
(`StoppedRootCore256Reduction`) into a single end-to-end master reduction
`multicast_priceOfStability_le_of_stoppedRoot_core256_residual` for all nonnegative-cost
undirected multicast games.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section StoppedRootMasterReduction

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]

private def castBothWalk_srmr (G : ShapleyNetworkGame V Player)
    {x x' y y' : V} (hx : x = x') (hy : y = y') (w : G.graph.Walk x y) : G.graph.Walk x' y' :=
  hx ▸ hy ▸ w

private lemma castBothWalk_edges_srmr (G : ShapleyNetworkGame V Player)
    {x x' y y' : V} (hx : x = x') (hy : y = y') (w : G.graph.Walk x y) :
    (G.castBothWalk_srmr hx hy w).edges = w.edges := by
  subst hx; subst hy; rfl

/-- **End-to-End General Multicast `priceOfStability` Master Reduction on the Upgraded
Minimum-Cost Closest-Visitor & Stopped-Root Direct-Anchor Trajectory**:
Reduces a universal constant upper bound on `G.priceOfStability` for **all** nonnegative-cost
undirected multicast games (`∀ i : Player, G.dst i = r`) to bounding `E_core256_res` along the
explicit equilibrium trajectory `exists_stoppedRoot_directAnchor_trajectory_equilibrium`. -/
theorem multicast_priceOfStability_le_of_stoppedRoot_core256_residual
    (C_res : ℝ) (hC_res_nn : 0 ≤ C_res)
    (hres_all :
      ∀ (G' : ShapleyNetworkGame V Player) (r' : V),
        (∀ i : Player, G'.dst i = r') →
        514 ≤ Fintype.card Player →
        (∀ e ∈ G'.graph.edgeSet, 0 < G'.cost e) →
        (∀ e ∈ G'.graph.edgeFinset, 1 ≤ G'.cost e) →
        (G'.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 6 ≤ G'.optSocialCost →
        ∀ (σ_opt : G'.Profile), G'.socialCost σ_opt = G'.optSocialCost →
        ∀ (a : ℕ → Player),
          (∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j) →
          (∀ p : Player, ∃ k < Fintype.card Player, a k = p) →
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
        let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
        let E_opt : Set (Sym2 V) :=
          {e : Sym2 V | e ∈ G'.graph.edgeFinset ∧ 0 < G'.edgeLoad σ_opt e}
        ∀ (T : ℕ) (σ : ℕ → G'.Profile) (j_step L_step M_step : ℕ → ℕ)
          (E_ext_step : ℕ → Finset (Sym2 V))
          (isHighEar isWrap isHighMult : ℕ → Bool),
          1 ≤ T →
          σ 0 = σ_opt →
          (∀ t < T, G'.rosenthalPotential (σ (t + 1)) ≤ G'.rosenthalPotential (σ t)) →
          G'.rosenthalPotential (σ T) ≤ G'.rosenthalPotential σ_opt →
          G'.IsPureNash (σ T) →
          (∀ t : ℕ, 1 ≤ t → t ≤ T → G'.IsEoptLocalMin E_opt (σ t)) →
          (∀ t < T, n ≤ j_step t ∧ j_step t < 2 * n) →
          (∀ t : ℕ, 1 ≤ t → t < T →
            G'.IsCriticalZeroLoadExtEar E_opt (σ t) (E_ext_step t) ∧
            (∀ S' : Finset (Sym2 V), G'.IsCriticalZeroLoadExtEar E_opt (σ t) S' →
              (∑ e ∈ E_ext_step t, G'.cost e) ≤ ∑ e ∈ S', G'.cost e) ∧
            (∃ (z v_m : V) (P_ab : G'.graph.Walk z v_m),
              let Vis := univ.filter fun p : Player ↦ z ∈ (σ t p).1.support
              Vis.card = L_step t ∧ a ((j_step t) % n) ∈ Vis ∧
              (∀ (hu : z ∈ (σ t (a ((j_step t) % n))).1.support) (p : Player)
                (hp : z ∈ (σ t p).1.support),
                G'.walkCost (((σ t (a ((j_step t) % n))).1).takeUntil z hu) ≤
                  G'.walkCost (((σ t p).1).takeUntil z hp)) ∧
              (∀ p ∈ Vis, P_ab.edges.toFinset ⊆ G'.pathEdgeFinset (σ t p)) ∧
              (L_step t : ℝ) * (∑ e ∈ E_ext_step t, G'.cost e) < G'.walkEdgeCost P_ab)) →
          (∀ t < T, ∀ e ∈ E_ext_step t, G'.edgeLoad (σ t) e = 0 ∧ e ∉ E_opt) →
          (∀ t < T, ∀ p : Player, ∀ e ∈ G'.pathEdgeFinset (σ (t + 1) p),
            (∃ q : Player, e ∈ G'.pathEdgeFinset (σ t q)) ∨ e ∈ E_opt ∨ e ∈ E_ext_step t) →
          (∀ t < T, (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G'.cost e) →
            let α := dyadicClass256 (∑ e ∈ E_ext_step t, G'.cost e)
            0 < leftHarmonicStart Ref cls α (j_step t) ∧
              rightHarmonicEnd m Ref cls α (j_step t) < m) →
          (∀ t < T, isHighEar t = false → isWrap t = false → isHighMult t = false →
            (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G'.cost e) →
            (∃ e ∈ E_ext_step t, 0 < G'.edgeLoad (σ (t + 1)) e) →
            let C_ext := ∑ e ∈ E_ext_step t, G'.cost e
            let α := dyadicClass256 C_ext
            let K_L := j_step t - leftHarmonicStart Ref cls α (j_step t)
            let K_R := rightHarmonicEnd m Ref cls α (j_step t) - j_step t
            1 ≤ t ∧
            ¬ (5 ≤ L_step t ∧ 2 * harmonicSum n ≤ (L_step t : ℝ)) ∧
            K_L + K_R < n ∧
            (1 ≤ K_L + K_R →
              G'.HasPostRelaxationStoppedRootDeletion (r := r') E_opt a
                (σ t) (σ (t + 1)) (j_step t) K_L K_R (M_step t) C_ext)) →
          ∀ (d_tree : V → ℝ) (B : Finset V) (parent : V → V)
            (W : ∀ u : V, G'.graph.Walk u (parent u)) (wit : V → Player),
            (∀ u ∈ B, (W u).IsPath) →
            (∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset) →
            (∀ u ∈ B, ∀ e ∈ (W u).edges,
              G'.edgeLoad (σ T) e = (univ.filter fun p : Player ↦ u ∈ (σ T p).1.support).card) →
            (∀ u ∈ B, ∀ (p : Player) (hui : u ∈ (σ T p).1.support),
              ∃ hpi : parent u ∈ (σ T p).1.support,
                (σ T p).1.dropUntil u hui = (W u).append ((σ T p).1.dropUntil (parent u) hpi)) →
            (∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B) →
            let C := B.filter fun v ↦ G'.walkCost (W v) < (1 / 2 : ℝ) * d_tree v
            let visitors : V → Finset Player := fun u ↦ univ.filter fun p ↦ u ∈ (σ T p).1.support
            let E_surv : ℕ → Finset (Sym2 V) := fun t ↦
              (E_ext_step t).filter fun e ↦
                (256 : ℝ) ^ 6 ≤ G'.cost e ∧ ∀ s : ℕ, t + 1 ≤ s → s ≤ T → 0 < G'.edgeLoad (σ s) e
            let T_res : Finset ℕ := (range T).filter fun t ↦
              (isHighEar t || isWrap t || isHighMult t) = false ∧
              (256 : ℝ) ^ 6 ≤ (∑ e ∈ E_ext_step t, G'.cost e) ∧ (E_surv t).Nonempty
            let A_res : Finset (Sym2 V) := T_res.biUnion E_surv
            let E_core256_res := (B \ C).filter fun w ↦
              (256 : ℝ) ^ 6 ≤ G'.walkCost (W w) ∧
              257 ≤ (visitors w).card ∧ (visitors w).card < n ∧
              (3 / 4 : ℝ) * G'.walkCost (W w) ≤ ∑ e ∈ (W w).edges.toFinset ∩ A_res, G'.cost e ∧
              ¬ (∃ (s : ℕ) (_ : 1 ≤ s ∧ s ≤ T) (E_low : Finset (Sym2 V)),
                  E_low ⊆ G'.pathEdgeFinset (σ s (wit w)) ∧
                  (∀ e ∈ E_low, G'.edgeLoad (σ s) e ≤ 256) ∧
                  (256 : ℝ) ^ (dyadicClass256 (G'.walkCost (W w)) - 1) ≤ ∑ e ∈ E_low, G'.cost e)
            (∀ w ∈ B \ C, ∃ hw : w ∈ (σ T (wit w)).1.support,
              G'.walkCost (((σ T (wit w)).1).takeUntil w hw) ≤ 2 * G'.walkCost (W w)) →
            (∀ w ∈ E_core256_res, ∃ hpw : parent w ∈ (σ T (wit w)).1.support,
              G'.walkSharedPay (σ T) (((σ T (wit w)).1).takeUntil (parent w) hpw) <
                (1 / 32 : ℝ) * G'.walkCost (W w)) →
            (∑ w ∈ E_core256_res, G'.walkCost (W w)) ≤ C_res * G'.optSocialCost)
    (G : ShapleyNetworkGame V Player) (r : V)
    (hmulticast : ∀ i : Player, G.dst i = r) :
    G.priceOfStability ≤
      1316680 + 263882790666240 * multiScaleChargingConst + 10 * C_res := by
  let C_bound : ℝ := 1316680 + 263882790666240 * multiScaleChargingConst + 10 * C_res
  have hhm_nn : 0 ≤ multiScaleChargingConst := le_of_lt multiScaleChargingConst_pos
  by_cases hn513 : Fintype.card Player ≤ 513
  · have hsmall := multicast_priceOfStability_le_527364_of_card_le_513 G r hmulticast hn513
    linarith
  · have hn514 : 514 ≤ Fintype.card Player := by omega
    have hcard_pos : 0 < Fintype.card Player := by omega
    have hC_nn : 0 ≤ C_bound := by dsimp only [C_bound]; positivity
    refine G.priceOfStability_le_of_posCost_games hC_nn fun ε hε ↦ ?_
    let G₁ := G.posCostPerturbGame ε (le_of_lt hε)
    have hpos₁ : ∀ e ∈ G₁.graph.edgeSet, 0 < G₁.cost e := fun e _ ↦
      G.posCostPerturbGame_cost_pos hε e
    obtain ⟨σ_opt₁, hopt₁⟩ := G₁.exists_optSocialCost_eq
    have hopt₁_nn : 0 ≤ G₁.optSocialCost := by
      rw [← hopt₁]; unfold socialCost; exact sum_nonneg fun e _ ↦ G₁.cost_nonneg e
    rcases eq_or_lt_of_le hopt₁_nn with hopt_zero | hopt_pos
    · have hsc_zero : G₁.socialCost σ_opt₁ = 0 := hopt₁.trans hopt_zero.symm
      have hno_act : ∀ e ∈ G₁.graph.edgeFinset, G₁.edgeLoad σ_opt₁ e = 0 := by
        intro e he
        by_contra hne0
        have he_act : e ∈ G₁.graph.edgeFinset.filter (fun e' ↦ 0 < G₁.edgeLoad σ_opt₁ e') :=
          mem_filter.mpr ⟨he, Nat.pos_of_ne_zero hne0⟩
        have hle_sc : G₁.cost e ≤ G₁.socialCost σ_opt₁ :=
          single_le_sum (fun e' _ ↦ G₁.cost_nonneg e') he_act
        linarith [hpos₁ e (G₁.graph.mem_edgeFinset.mp he)]
      have hnash_zero : G₁.IsPureNash σ_opt₁ := by
        intro i p'
        have hpc_zero : G₁.playerCost σ_opt₁ i = 0 := by
          unfold playerCost
          apply sum_eq_zero; intro e he
          have he_fin : e ∈ G₁.graph.edgeFinset :=
            G₁.graph.mem_edgeFinset.mpr
              ((σ_opt₁ i).1.edges_subset_edgeSet ((G₁.mem_pathEdgeFinset _ e).mp he))
          have hpos_l := G₁.edgeLoad_pos_of_mem he
          have hz := hno_act e he_fin; omega
        rw [hpc_zero]; exact G₁.playerCost_nonneg _ i
      refine G₁.priceOfStability_le_of_isPureNash hnash_zero hC_nn ?_
      rw [hsc_zero, ← hopt_zero, mul_zero]
    · have hE_ne : G₁.graph.edgeFinset.Nonempty := by
        by_contra hnot
        have hemp := not_nonempty_iff_eq_empty.mp hnot
        have hsc0 : G₁.socialCost σ_opt₁ = 0 := by unfold socialCost; simp [hemp]
        linarith
      let c_min : ℝ := G₁.graph.edgeFinset.inf' hE_ne G₁.cost
      have hc_min_pos : 0 < c_min := by
        obtain ⟨e_min, he_mem, he_eq⟩ := exists_mem_eq_inf' hE_ne G₁.cost
        change 0 < G₁.graph.edgeFinset.inf' hE_ne G₁.cost; rw [he_eq]
        exact hpos₁ e_min (G₁.graph.mem_edgeFinset.mp he_mem)
      let c_scale : ℝ :=
        max (((G₁.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 6) / G₁.optSocialCost) (1 / c_min)
      have hc_scale_pos : 0 < c_scale :=
        lt_of_lt_of_le (div_pos zero_lt_one hc_min_pos) (le_max_right _ _)
      let G₂ := G₁.scaleGame c_scale (le_of_lt hc_scale_pos)
      rw [← G₁.priceOfStability_scaleGame_eq hc_scale_pos]
      have hpos₂ : ∀ e ∈ G₂.graph.edgeSet, 0 < G₂.cost e :=
        fun e he ↦ mul_pos hc_scale_pos (hpos₁ e he)
      have hge_one₂ : ∀ e ∈ G₂.graph.edgeFinset, 1 ≤ G₂.cost e := by
        intro e he
        have hc_le : c_min ≤ G₁.cost e := inf'_le G₁.cost he
        calc (1 : ℝ) = (1 / c_min) * c_min := by field_simp [ne_of_gt hc_min_pos]
          _ ≤ c_scale * G₁.cost e :=
              mul_le_mul (le_max_right _ _) hc_le (le_of_lt hc_min_pos) (le_of_lt hc_scale_pos)
          _ = G₂.cost e := rfl
      have hnorm₂ : (G₂.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 6 ≤ G₂.optSocialCost := by
        rw [G₁.optSocialCost_scaleGame c_scale (le_of_lt hc_scale_pos)]
        have hmax₁ : ((G₁.graph.edgeFinset.card : ℝ) * (256 : ℝ) ^ 6) / G₁.optSocialCost ≤ c_scale :=
          le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_right hmax₁ (le_of_lt hopt_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hopt_pos)] at hmul
        exact hmul
      let σ_opt₂ : G₂.Profile := σ_opt₁
      have hopt₂ : G₂.socialCost σ_opt₂ = G₂.optSocialCost := by
        calc G₂.socialCost σ_opt₂
            = c_scale * G₁.socialCost σ_opt₁ :=
              G₁.socialCost_scaleGame c_scale (le_of_lt hc_scale_pos) σ_opt₂
          _ = G₂.optSocialCost := by
              rw [hopt₁, ← G₁.optSocialCost_scaleGame c_scale (le_of_lt hc_scale_pos)]
      obtain ⟨a, Q_left, Q, Q_right, hinj, hsurj, hQl_opt, hQ_opt, hQr_opt, htour₂⟩ :=
        G₂.exists_multicast_terminal_shortcut_tour σ_opt₂ r hopt₂ hmulticast hcard_pos
      let n := Fintype.card Player
      have hn_ge2 : 1 < n := by dsimp only [n]; omega
      let Q_step : ∀ s : ℕ, G₂.graph.Walk (G₂.src (a (s % n))) (G₂.src (a ((s + 1) % n))) :=
        fun s ↦
          if hs : s % n < n - 1 then
            G₂.castBothWalk_srmr rfl
              (congrArg (fun x ↦ G₂.src (a x)) (by
                have h1 : s % n + 1 < n := by omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt hn_ge2, Nat.mod_eq_of_lt h1]))
              (Q (s % n))
          else
            G₂.castBothWalk_srmr
              (congrArg (fun x ↦ G₂.src (a x)) (by
                have hlt : s % n < n := Nat.mod_lt s hcard_pos; omega))
              (congrArg (fun x ↦ G₂.src (a x)) (by
                have hlt : s % n < n := Nat.mod_lt s hcard_pos
                have heq : s % n = n - 1 := by omega
                rw [Nat.add_mod, heq, Nat.mod_eq_of_lt hn_ge2,
                    show n - 1 + 1 = n from by omega, Nat.mod_self]))
              (Q_right.append Q_left)
      let c_cyc : ℕ → ℝ := fun j ↦
        if j < n - 1 then G₂.walkCost (Q j)
        else if j = n - 1 then G₂.walkCost Q_right + G₂.walkCost Q_left else 0
      let c_step : ℕ → ℝ := fun s ↦ c_cyc (s % n)
      have hwalk_one : ∀ {x y : V} (w : G₂.graph.Walk x y), 0 < G₂.walkCost w → 1 ≤ G₂.walkCost w := by
        intro x y w hw_pos
        cases w with
        | nil => rw [G₂.walkCost_nil] at hw_pos; exact False.elim (lt_irrefl 0 hw_pos)
        | cons hadj rest =>
          have hc : Walk.cons hadj rest = (Walk.cons hadj Walk.nil).append rest := rfl
          rw [hc, G₂.walkCost_append]
          have h1 : 1 ≤ G₂.walkCost (Walk.cons hadj Walk.nil) := by
            unfold walkCost; simp; exact hge_one₂ _ (G₂.graph.mem_edgeFinset.mpr hadj)
          linarith [G₂.walkCost_nonneg rest]
      have hc_step_nn : ∀ s < 3 * n, 0 ≤ c_step s := fun s _ ↦ by
        dsimp only [c_step, c_cyc]
        split_ifs
        · exact G₂.walkCost_nonneg _
        · exact add_nonneg (G₂.walkCost_nonneg _) (G₂.walkCost_nonneg _)
        · exact le_rfl
      have hc_step_one : ∀ s < 3 * n, 0 < c_step s → 1 ≤ c_step s := fun s _ hp ↦ by
        dsimp only [c_step, c_cyc] at hp ⊢
        split_ifs at hp ⊢
        · exact hwalk_one (Q (s % n)) hp
        · by_cases hr_p : 0 < G₂.walkCost Q_right
          · linarith [hwalk_one Q_right hr_p, G₂.walkCost_nonneg Q_left]
          · linarith [hwalk_one Q_left (by linarith [G₂.walkCost_nonneg Q_right]),
              G₂.walkCost_nonneg Q_right]
        · exact False.elim (lt_irrefl 0 hp)
      have hQl_opt_pos : ∀ e ∈ Q_left.edges, 0 < G₂.edgeLoad σ_opt₂ e :=
        fun e he ↦ (mem_filter.mp (hQl_opt e he)).2
      have hQstep_opt : ∀ s < 3 * n, ∀ e ∈ (Q_step s).edges, 0 < G₂.edgeLoad σ_opt₂ e := by
        intro s _ e he; dsimp only [Q_step] at he
        by_cases hs : s % n < n - 1
        · rw [dite_eq_left_of_eq_true (eq_true hs)] at he; erw [G₂.castBothWalk_edges_srmr] at he
          exact (mem_filter.mp (hQ_opt (s % n) hs e he)).2
        · rw [dite_eq_right_of_eq_false (eq_false hs)] at he; erw [G₂.castBothWalk_edges_srmr] at he
          rw [Walk.edges_append, List.mem_append] at he
          exact he.elim (fun hr ↦ (mem_filter.mp (hQr_opt e hr)).2)
            (fun hl ↦ (mem_filter.mp (hQl_opt e hl)).2)
      have hQstep_cost : ∀ s < 3 * n, G₂.walkEdgeCost (Q_step s) ≤ c_step s := by
        intro s _; dsimp only [Q_step, c_step, c_cyc]
        have hlt_n : s % n < n := Nat.mod_lt s hcard_pos
        by_cases hs : s % n < n - 1
        · rw [dite_eq_left_of_eq_true (eq_true hs), ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
          refine (le_of_eq ?_).trans (G₂.walkEdgeCost_le_walkCost (Q (s % n)))
          unfold walkEdgeCost; congr 1; ext e; simp only [List.mem_toFinset]
          erw [G₂.castBothWalk_edges_srmr]
        · have heq_n1 : s % n = n - 1 := by omega
          rw [dite_eq_right_of_eq_false (eq_false hs),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hs h),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h heq_n1), ← G₂.walkCost_append]
          refine (le_of_eq ?_).trans (G₂.walkEdgeCost_le_walkCost (Q_right.append Q_left))
          unfold walkEdgeCost; congr 1; ext e; simp only [List.mem_toFinset]
          erw [G₂.castBothWalk_edges_srmr]
      have hQl_end1 : G₂.walkEdgeCost Q_left ≤ c_step (n - 1) := by
        have hmod1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [c_step, c_cyc]
        rw [hmod1, ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl _) h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        linarith [G₂.walkEdgeCost_le_walkCost Q_left, G₂.walkCost_nonneg Q_right]
      have hQl_end3 : G₂.walkEdgeCost Q_left ≤ c_step (3 * n - 1) := by
        have hmod3 : (3 * n - 1) % n = n - 1 := by
          rw [show 3 * n - 1 = 2 * n + (n - 1) from by omega,
              Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        dsimp only [c_step, c_cyc]
        rw [hmod3, ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl _) h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        linarith [G₂.walkEdgeCost_le_walkCost Q_left, G₂.walkCost_nonneg Q_right]
      have hcyc_sum : (∑ j ∈ range n, c_cyc j) ≤ 2 * G₂.optSocialCost := by
        have hn_pos : 0 < n := hcard_pos
        rw [← Nat.sub_add_cancel hn_pos, sum_range_succ]
        have h1 : (∑ j ∈ range (n - 1), c_cyc j) = ∑ j ∈ range (n - 1), G₂.walkCost (Q j) :=
          sum_congr rfl fun j hj ↦ by
            dsimp only [c_cyc]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_range.mp hj))]
        have h2 : c_cyc (n - 1) = G₂.walkCost Q_right + G₂.walkCost Q_left := by
          dsimp only [c_cyc]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl _) h),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        rw [h1, h2]; linarith
      have hstep_sum : (∑ s ∈ range (3 * n), c_step s) ≤ 6 * G₂.optSocialCost := by
        rw [show 3 * n = (n + n) + n from by omega, sum_range_add, sum_range_add]
        have hcopy : ∀ k : ℕ, (∑ x ∈ range n, c_step (k * n + x)) = ∑ j ∈ range n, c_cyc j :=
          fun k ↦ sum_congr rfl fun x hx ↦ by
            dsimp only [c_step]
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                Nat.mod_eq_of_lt (mem_range.mp hx)]
        have h0 := hcopy 0; simp only [zero_mul, zero_add] at h0
        have h1 := hcopy 1; simp only [one_mul] at h1
        have h2 := hcopy 2; rw [show 2 * n = n + n from two_mul n] at h2
        rw [h0, h1, h2]; linarith
      let E_opt₂ : Set (Sym2 V) :=
        {e : Sym2 V | e ∈ G₂.graph.edgeFinset ∧ 0 < G₂.edgeLoad σ_opt₂ e}
      obtain ⟨T, σ, j_step, L_step, M_step, E_ext_step, isHighEar, isWrap, isHighMult,
        hT1, h0, hmono, hpot_T, hnash_T, hmin_all, hj_bds, hcrit_all, hExt_p, hstep_p,
        hsurv_T, hno_hit, _, _, _, hpaid_le, hres_p⟩ :=
        G₂.exists_stoppedRoot_directAnchor_trajectory_equilibrium hpos₂ hmulticast (by omega)
          E_opt₂ σ_opt₂
          (fun p e he ↦ ⟨G₂.pathEdgeFinset_subset_edgeFinset (σ_opt₂ p) he,
            G₂.edgeLoad_pos_of_mem he⟩)
          a hinj hsurj Q_left
          (fun e he ↦ ⟨G₂.graph.mem_edgeFinset.mpr (Q_left.edges_subset_edgeSet he),
            hQl_opt_pos e he⟩)
          Q_step
          (fun s hs e he ↦ ⟨G₂.graph.mem_edgeFinset.mpr ((Q_step s).edges_subset_edgeSet he),
            hQstep_opt s hs e he⟩)
          c_step hc_step_nn hc_step_one hQstep_cost hQl_end1 hQl_end3
      have hsc₂ :=
        stoppedRoot_trajectory_posCost_socialCost_le_of_core256_residual G₂ hpos₂ hmulticast
          hn514 hnorm₂ hopt₂ a hinj hsurj Q_left hQl_opt_pos Q_step hQstep_opt c_step
          hc_step_nn hc_step_one hQstep_cost hQl_end1 hQl_end3 hstep_sum
          hT1 σ E_ext_step isHighEar isWrap isHighMult hpot_T hnash_T hmin_all hsurv_T hpaid_le
          C_res hC_res_nn
          (hres_all G₂ r hmulticast hn514 hpos₂ hge_one₂ hnorm₂ σ_opt₂ hopt₂ a hinj hsurj
            Q_left Q_step c_step hQl_opt_pos hQstep_opt hc_step_nn hc_step_one hQstep_cost
            hQl_end1 hQl_end3 hstep_sum T σ j_step L_step M_step E_ext_step
            isHighEar isWrap isHighMult hT1 h0 hmono hpot_T hnash_T hmin_all hj_bds
            hcrit_all hExt_p hstep_p hno_hit hres_p)
      exact G₂.priceOfStability_le_of_isPureNash hnash_T hC_nn hsc₂

end StoppedRootMasterReduction

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
