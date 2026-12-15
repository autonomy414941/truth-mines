/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.StoppedRootChainDeletion

/-!
# Heavy-Chain-Stopped Root & Direct Ball-Anchor Two-Wing Absorption

Eliminates the `lcaBridgeWalk` backward-walking loophole of `scheduled_lcaTrimmed_fullPrefix_abandon_or_absorb`:

1. **Direct Ball-Anchor Routing (`hball_direct`)**:
   Every wing anchor `q t` (`t < K`) belongs to its own partition cell `D t` with `P_in = P_br_pre`,
   so `lcaBridgeWalk` has zero edges and `τ_abs (q t)` uses *only* `Q_step ∪ pathEdgeFinset (σ_act i)`
   (`100%` abandonment of every anchor edge outside `Q_step ∪ σ_act(i)`).
2. **Per-Anchor Heavy-Chain-Stopped Roots & Earliest-Hit Outside Assignment (`hchain_zero`)**:
   Stops `w_br t` inside `q t`'s own `IsStoppedRootPrefixValid` pool (`walkSharedPay ≤ (1 / 32) * C₀`
   and no heavy same-visitor chain `≥ (1 / 16) * C₀`), assigns outside visitors to their earliest hit
   `w_br (s_of p)`, achieves `Φ(τ_abs) - Φ(σ_act) < -(11 / 64) * M * C₀`, and deletes an internal
   outgoing edge `e_del ∈ W_chain` on every heavy same-visitor chain reaching `S_pool`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section StoppedRootDirectAnchorAbsorption

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

omit [Fintype V] in
private lemma takeUntil_start_eq_nil_sr {H : SimpleGraph V} {a b : V}
    (W : H.Walk a b) (ha : a ∈ W.support) : W.takeUntil a ha = Walk.nil := by
  cases W <;> simp [Walk.takeUntil]

private lemma solo_abandon_or_neighbor_payment_ge_sr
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
    · subst hpi; dsimp only [τ_ab] at he; rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      exact hsub.elim (hWnb_base e)
        (fun hq ↦ hother_base q_nb hq_ne e ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq))
    · dsimp only [τ_ab] at he; rw [Function.update_of_ne hpi] at he
      exact hother_base p hpi e he
  have hτ_ab_zero : ∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0 := fun e he ↦ by
    unfold ShapleyNetworkGame.edgeLoad; rw [card_eq_zero, filter_eq_empty_iff]
    exact fun p _ hep ↦ hExt_not_base e he (hτ_ab_base p e hep)
  by_cases habandon : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
  · exact Or.inl ⟨τ_ab, hτ_ab_base, hτ_ab_zero, habandon⟩
  · refine Or.inr ?_
    have hpc_le_ab : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
        G.playerCost τ_ab i - G.playerCost σ_fr i at hex
      linarith
    have hsub_ab : G.pathEdgeFinset (τ_ab i) ⊆
        W_nb.edges.toFinset ∪ G.pathEdgeFinset (σ_fr q_nb) := fun e he ↦ by
      dsimp only [τ_ab] at he; rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      exact hsub.elim (fun hQ ↦ mem_union_left _ (List.mem_toFinset.mpr hQ))
        (fun hq ↦ mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq))
    have hpoint_ab : ∀ e ∈ G.pathEdgeFinset (τ_ab i),
        G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
          (if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
            (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then
              G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) := fun e he ↦ by
      have hl_ab_pos : 0 < G.edgeLoad τ_ab e := G.edgeLoad_pos_of_mem he
      by_cases heq₀ : e ∈ G.pathEdgeFinset (σ_fr q_nb)
      · have hl_ge : G.edgeLoad σ_fr e ≤ G.edgeLoad τ_ab e := card_le_card fun p hp ↦ by
          rw [mem_filter] at hp ⊢; refine ⟨mem_univ p, ?_⟩
          by_cases hpi : p = i
          · rwa [hpi]
          · dsimp only [τ_ab]; rw [Function.update_of_ne hpi]; exact hp.2
        have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ_fr e : ℝ) :=
          Nat.cast_pos.mpr (card_pos.mpr ⟨q_nb, mem_filter.mpr ⟨mem_univ q_nb, heq₀⟩⟩)
        have hlg_r : (G.edgeLoad σ_fr e : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ge
        have hdiv_le := div_le_div_of_nonneg_left (G.cost_nonneg e) hl_σ_pos hlg_r
        have hQ_nn : 0 ≤ (if e ∈ W_nb.edges.toFinset then G.cost e else 0) := by
          split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
        simp only [heq₀, ↓reduceIte]; linarith
      · have heQ : e ∈ W_nb.edges.toFinset := (mem_union.mp (hsub_ab he)).resolve_right heq₀
        have h1r : (1 : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ab_pos
        have hdiv1 : G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e := by
          simpa using div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
        simp only [heQ, heq₀, ↓reduceIte, add_zero]; exact hdiv1
    have hpc_ab_upper : G.playerCost τ_ab i ≤ G.walkEdgeCost W_nb + G.playerCost σ_fr q_nb := by
      unfold ShapleyNetworkGame.playerCost
      calc (∑ e ∈ G.pathEdgeFinset (τ_ab i), G.cost e / (G.edgeLoad τ_ab e : ℝ))
          ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then
                  G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0)) :=
            (sum_le_sum hpoint_ab).trans
              (sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
                fun e _ _ ↦ add_nonneg
                  (by split_ifs <;> [exact G.cost_nonneg e; exact le_rfl])
                  (by split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl]))
        _ = G.walkEdgeCost W_nb +
              ∑ e ∈ G.pathEdgeFinset (σ_fr q_nb), G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            rw [sum_add_distrib]; congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr
                (fun e he ↦ G.graph.mem_edgeFinset.mpr (W_nb.edges_subset_edgeSet (List.mem_toFinset.mp he)))]
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ_fr q_nb))]
    linarith

/-- **Scheduled Stopped-Root & Direct-Anchor Two-Wing Abandon-or-Absorb Theorem**:
Freezing `i = a (j₀ % n)` guarantees either solo abandonment of `E_ext` back to load `0` inside
`E_base` strictly lowering `Φ`, or simultaneous direct-anchor stopped-root two-wing absorption
`(σ_fr, τ_abs, w_br, M)` with `Φ(τ_abs) - Φ(σ_act) < -(11 / 64) * M * C₀`, 100% direct tour routing
of every ball anchor `q t`, and load-`0` external-edge deletion on every heavy same-visitor chain. -/
theorem scheduled_stoppedRoot_directAnchor_abandon_or_absorb
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_opt E_base : Set (Sym2 V)) (m : ℕ) (a : ℕ → Player)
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
    let C₀ : ℝ := ∑ e ∈ E_ext, G.cost e
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ (σ_fr τ_abs : G.Profile) (w_br : ℕ → V) (M : ℕ),
      G.BaseConfinedExcept E_base i σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base i σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      K ≤ M ∧
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
        e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i)) ∧
      (∀ t < K, ∃ hw : w_br t ∈ (σ_fr (q t)).1.support,
        w_br t ≠ r ∧
        G.IsStoppedRootPrefixValid E_opt σ_fr i C₀ (((σ_fr (q t)).1).takeUntil (w_br t) hw)) ∧
      (∀ t < K, (G.nonFrozenVisitors σ_fr i (w_br t)).card ≤ M) ∧
      (∀ t < K, ∀ e ∈ G.pathEdgeFinset (τ_abs (q t)),
        (∃ s < m, e ∈ (Q_step s).edges.toFinset) ∨ e ∈ G.pathEdgeFinset (σ_act i)) ∧
      (∀ (t : ℕ) (_ : t < K) {v₀ u₀ : V}
        (hv₀ : v₀ ∈ (σ_fr (q t)).1.support)
        (hu₀ : u₀ ∈ (((σ_fr (q t)).1).takeUntil v₀ hv₀).support),
        G.IsStoppedRootPrefixValid E_opt σ_fr i C₀
          (((σ_fr (q t)).1).takeUntil u₀
            (Walk.support_takeUntil_subset_support _ hv₀ hu₀)) →
        (∀ x ∈ ((((σ_fr (q t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀).support,
          x ≠ v₀ →
          G.nonFrozenVisitors σ_fr i x = G.nonFrozenVisitors σ_fr i u₀) →
        (1 / 16 : ℝ) * C₀ ≤
          G.walkExtSetCost E_opt ((((σ_fr (q t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀) →
        ∃ e_del ∈ ((((σ_fr (q t)).1).takeUntil v₀ hv₀).dropUntil u₀ hu₀).edges.toFinset,
          ((∀ s < m, e_del ∉ (Q_step s).edges.toFinset) →
            e_del ∉ G.pathEdgeFinset (σ_act i) →
            G.edgeLoad τ_abs e_del = 0) ∧
          ((∀ s < K, q s ∈ G.nonFrozenVisitors σ_fr i u₀ →
              ∀ hv_s : v₀ ∈ (σ_fr (q s)).1.support,
                G.walkSharedPay σ_fr (((σ_fr (q s)).1).takeUntil v₀ hv_s) ≤ (1 / 32 : ℝ) * C₀) →
            e_del ∉ E_opt)) ∧
      G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
        -(11 / 64 : ℝ) * (M : ℝ) * C₀) := by
  intro n i K q_L q_R q C₀
  have hcard : 0 < Fintype.card Player := by omega
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hmod_ne_of_lt : ∀ {x y : ℕ}, x < y → y - x < n → a (x % n) ≠ a (y % n) := by
    intro x y hxy hdiff heq_a
    have hmod_eq := hinj (Nat.mod_lt x hcard) (Nat.mod_lt y hcard) heq_a
    let d := y - x
    have hy_eq : y = x + d := by omega
    have hadd_mod : (x + d) % n = (x % n + d) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hdiff]
    have hx_lt : x % n < n := Nat.mod_lt x hcard
    rw [hy_eq, hadd_mod] at hmod_eq
    dsimp only [n, d] at hmod_eq hadd_mod hx_lt hy_eq hdiff ⊢
    by_cases hsum_lt : x % Fintype.card Player + (y - x) < Fintype.card Player
    · rw [Nat.mod_eq_of_lt hsum_lt] at hmod_eq; omega
    · have hsub_lt : x % Fintype.card Player + (y - x) - Fintype.card Player < Fintype.card Player := by omega
      have hrw : x % Fintype.card Player + (y - x) =
          (x % Fintype.card Player + (y - x) - Fintype.card Player) + Fintype.card Player := by omega
      rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hmod_eq
      omega
  let pos_idx : ℕ → ℕ := fun t ↦ if t < K_L then (j₀ - 1) - t else (j₀ + (t - K_L)) + 1
  have hq_eq_pos : ∀ t < K, q t = a ((pos_idx t) % n) := fun t _ ↦ by
    dsimp only [q, twoWingAnchor, q_L, q_R, pos_idx]; split_ifs <;> rfl
  have hpos_bounds : ∀ t < K, j₀ - K_L ≤ pos_idx t ∧ pos_idx t ≤ j₀ + K_R ∧ pos_idx t ≠ j₀ := by
    intro t _; dsimp only [pos_idx]; split_ifs <;> refine ⟨by omega, by omega, by omega⟩
  have hq_ne_i : ∀ t < K, q t ≠ i := fun t ht ↦ by
    rw [hq_eq_pos t ht]; dsimp only [i]
    rcases hpos_bounds t ht with ⟨_, _, hne_j⟩
    exact (lt_or_gt_of_ne hne_j).elim (fun h ↦ hmod_ne_of_lt h (by omega))
      (fun h ↦ Ne.symm (hmod_ne_of_lt h (by omega)))
  have hq_inj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → q t₁ = q t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq_q
    rw [hq_eq_pos t₁ ht₁, hq_eq_pos t₂ ht₂] at heq_q
    rcases hpos_bounds t₁ ht₁ with ⟨_, _, _⟩; rcases hpos_bounds t₂ ht₂ with ⟨_, _, _⟩
    have hp_eq : pos_idx t₁ = pos_idx t₂ := by
      by_contra hne_p
      exact (lt_or_gt_of_ne hne_p).elim (fun h ↦ hmod_ne_of_lt h (by omega) heq_q)
        (fun h ↦ hmod_ne_of_lt h (by omega) heq_q.symm)
    dsimp only [pos_idx] at hp_eq; split_ifs at hp_eq <;> omega
  obtain ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, hsole_fr⟩ :=
    G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_other_base
  have hfr_i : σ_fr i = σ_act i := hbc_fr.1
  have hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base := hbc_fr.2
  have hExt_sub_fr : E_ext ⊆ G.pathEdgeFinset (σ_fr i) := by rwa [hfr_i]
  have hExt_load1 : ∀ e ∈ E_ext, G.edgeLoad σ_fr e = 1 :=
    fun e he ↦ hsole_fr e (hExt_sub he) (hExt_not_base e he)
  have hstep_le_pow : ∀ {s : ℕ} (hsm : s < m), (s ∈ Ref → cls s + 2 ≤ α) →
      G.walkEdgeCost (Q_step s) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro s hsm hcls_s
    have h1 := hQ_cost s hsm
    by_cases hpos_s : 0 < c_step s
    · have href_s : s ∈ Ref := mem_filter.mpr ⟨mem_range.mpr hsm, hpos_s⟩
      have hcls2 := hcls_s href_s
      have hlt_pow : c_step s < (256 : ℝ) ^ (cls s + 1) :=
        (dyadicClass256_spec (hc_one s hsm hpos_s)).2
      have hpow_le : (256 : ℝ) ^ (cls s + 1) ≤ (256 : ℝ) ^ (α - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
        have hα1 : α = (α - 1) + 1 := by omega
        conv_rhs => rw [hα1, pow_succ]
        ring
      linarith
    · have hc0 := le_of_not_gt hpos_s
      have hnn_p : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
      linarith
  have hleft_or_hom :
      (∃ τ_ab : G.Profile,
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
        (∀ e ∈ E_ext, G.edgeLoad τ_ab e = 0) ∧
        G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
      (∀ t < K_L,
        G.playerCost σ_fr i - G.playerCost σ_fr (q_L t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    by_cases hKL_pos : 0 < K_L
    · let W_nbL : G.graph.Walk (G.src i) (G.src (q_L 0)) :=
        (G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) (by omega : (j₀ - 1) + 1 = j₀))
          (Q_step (j₀ - 1))).reverse
      have hWnbL_edges : W_nbL.edges.toFinset = (Q_step (j₀ - 1)).edges.toFinset := by
        ext e; simp [W_nbL, G.castDstWalk_edges, Walk.edges_reverse]
      have hWnbL_base : ∀ e ∈ W_nbL.edges, e ∈ E_base := fun e he ↦
        hQ_base (j₀ - 1) (by omega) e (List.mem_toFinset.mp (hWnbL_edges ▸ List.mem_toFinset.mpr he))
      have hqL0_ne : q_L 0 ≠ i := by
        have h0 : q 0 = q_L 0 := by dsimp only [q, twoWingAnchor]; simp [hKL_pos]
        rw [← h0]; exact hq_ne_i 0 (by omega)
      rcases G.solo_abandon_or_neighbor_payment_ge_sr hmulticast E_base hqL0_ne
          hother_base E_ext hExt_not_base W_nbL hWnbL_base with ⟨τ_ab, h1, h2, hlt⟩ | hgeL
      · exact Or.inl ⟨τ_ab, h1, h2, lt_of_lt_of_le hlt hpot_fr_le⟩
      · refine Or.inr fun t ht ↦ ?_
        have hWnbL_ec : G.walkEdgeCost W_nbL = G.walkEdgeCost (Q_step (j₀ - 1)) := by
          unfold walkEdgeCost; rw [hWnbL_edges]
        have hcostL : G.walkEdgeCost W_nbL ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          rw [hWnbL_ec]
          exact hstep_le_pow (by omega) fun href ↦
            hval_L.2.1 (j₀ - 1) (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩)
        have habsL := G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le
          hmulticast hcard hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
          (j_L := j₀ - 1 - t) (j_R := j₀ - 1) (by omega) (by omega)
          (fun x hx ↦ hmod_ne_of_lt (by omega) (by omega))
          (isValidHarmonicRange_sub Ref cls α (by omega) (by omega) (by omega) hval_L)
        change |G.playerCost σ_fr (q_L t) - G.playerCost σ_fr (q_L 0)| ≤
          (256 : ℝ) ^ α / 32 at habsL
        linarith [(abs_le.mp habsL).1]
    · exact Or.inr fun _ ht ↦ False.elim (by omega)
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
    · have hqR0_ne : q_R 0 ≠ i := by
        have hKR0 : q K_L = q_R 0 := by dsimp only [q, twoWingAnchor]; simp
        rw [← hKR0]; exact hq_ne_i K_L (by omega)
      rcases G.solo_abandon_or_neighbor_payment_ge_sr hmulticast E_base hqR0_ne
          hother_base E_ext hExt_not_base (Q_step j₀) (fun e he ↦ hQ_base j₀ (by omega) e he) with
        ⟨τ_ab, h1, h2, hlt⟩ | hgeR
      · exact Or.inl ⟨τ_ab, h1, h2, lt_of_lt_of_le hlt hpot_fr_le⟩
      · refine Or.inr fun u hu ↦ ?_
        have hcostR : G.walkEdgeCost (Q_step j₀) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α :=
          hstep_le_pow (by omega) fun href ↦
            hval_R.2.1 j₀ (mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, href⟩)
        have habsR := G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le
          hmulticast hcard hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
          (j_L := j₀ + 1) (j_R := (j₀ + 1) + u) (by omega) (by omega)
          (fun x hx ↦ Ne.symm (hmod_ne_of_lt (by omega) (by omega)))
          (isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ u) (by omega) hval_R)
        change |G.playerCost σ_fr (q_R 0) - G.playerCost σ_fr (a (((j₀ + 1) + u) % n))| ≤
          (256 : ℝ) ^ α / 32 at habsR
        have hqR_eq : a (((j₀ + 1) + u) % n) = q_R u := by dsimp only [q_R]; congr 2; omega
        rw [hqR_eq] at habsR
        linarith [(abs_le.mp habsR).2]
    · exact Or.inr fun _ hu ↦ False.elim (by omega)
  rcases hright_or_hom with hab_R | hhom_R
  · exact Or.inl hab_R
  have hhom_i : ∀ t < K, G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤
      (9 / 256 : ℝ) * (256 : ℝ) ^ α := fun t ht ↦ by
    dsimp only [q, twoWingAnchor]; split_ifs with htL
    · exact hhom_L t htL
    · exact hhom_R (t - K_L) (by omega)
  have hpow_pos : (0 : ℝ) < (256 : ℝ) ^ α := by positivity
  have hC0_pos : 0 < C₀ := lt_of_lt_of_le hpow_pos hExt_cls
  have hci_ge_C0 : C₀ ≤ G.playerCost σ_fr i := by
    unfold ShapleyNetworkGame.playerCost
    calc C₀
        = ∑ e ∈ E_ext, G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
          sum_congr rfl fun e he ↦ by rw [hExt_load1 e he, Nat.cast_one, div_one]
      _ ≤ ∑ e ∈ G.pathEdgeFinset (σ_fr i), G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hExt_sub_fr
            (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
  let S_pool : ℕ → Finset V := fun t ↦
    ((σ_fr (q t)).1.support.toFinset).filter fun y ↦
      ∀ hy : y ∈ (σ_fr (q t)).1.support,
        G.IsStoppedRootPrefixValid E_opt σ_fr i C₀ (((σ_fr (q t)).1).takeUntil y hy)
  have hSpool_ne : ∀ t : ℕ, (S_pool t).Nonempty := fun t ↦
    ⟨G.src (q t), mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.start_mem_support _), fun hx ↦ by
      have htk0 := takeUntil_start_eq_nil_sr (σ_fr (q t)).1 hx
      rw [htk0]; exact G.isStoppedRootPrefixValid_nil E_opt σ_fr i hC0_pos _⟩⟩
  let dropLen : Player → V → ℕ := fun p x ↦
    if hx : x ∈ (σ_fr p).1.support then ((σ_fr p).1.dropUntil x hx).length else 0
  let w_br : ℕ → V := fun t ↦
    if _ : t < K then (exists_min_image (S_pool t) (dropLen (q t)) (hSpool_ne t)).choose
    else G.src (q t)
  have hw_spec : ∀ (t : ℕ) (_ : t < K),
      w_br t ∈ S_pool t ∧ ∀ y ∈ S_pool t, dropLen (q t) (w_br t) ≤ dropLen (q t) y := by
    intro t ht
    have hsp := (exists_min_image (S_pool t) (dropLen (q t)) (hSpool_ne t)).choose_spec
    dsimp only [w_br]; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact hsp
  have hw_sup : ∀ t < K, w_br t ∈ (σ_fr (q t)).1.support :=
    fun t ht ↦ List.mem_toFinset.mp (mem_filter.mp (hw_spec t ht).1).1
  have hw_valid : ∀ (t : ℕ) (ht : t < K),
      G.IsStoppedRootPrefixValid E_opt σ_fr i C₀
        (((σ_fr (q t)).1).takeUntil (w_br t) (hw_sup t ht)) :=
    fun t ht ↦ (mem_filter.mp (hw_spec t ht).1).2 (hw_sup t ht)
  have hw_ne_r : ∀ t < K, w_br t ≠ r := by
    intro t ht hwr
    have hr_sup : r ∈ (σ_fr (q t)).1.support := hwr ▸ hw_sup t ht
    have hr_pay : G.walkSharedPay σ_fr (((σ_fr (q t)).1).takeUntil r hr_sup) ≤ (1 / 32 : ℝ) * C₀ := by
      have hv := (hw_valid t ht).1
      have hcongr : (((σ_fr (q t)).1).takeUntil (w_br t) (hw_sup t ht)).edges =
          (((σ_fr (q t)).1).takeUntil r hr_sup).edges := by
        have hfn : ∀ (x y : V) (hxy : x = y) (hx : x ∈ (σ_fr (q t)).1.support)
            (hy : y ∈ (σ_fr (q t)).1.support),
            (((σ_fr (q t)).1).takeUntil x hx).edges = (((σ_fr (q t)).1).takeUntil y hy).edges := by
          intro _ _ hxy _ _; subst hxy; rfl
        exact hfn _ _ hwr _ _
      unfold walkSharedPay at hv ⊢; rwa [← hcongr]
    have hdrop_nil :
        G.castDstWalk (hmulticast (q t)) (((σ_fr (q t)).1).dropUntil r hr_sup) = Walk.nil := by
      have hpath := G.castDstWalk_isPath_aet (hmulticast (q t)) ((σ_fr (q t)).2.dropUntil hr_sup)
      cases hw : G.castDstWalk (hmulticast (q t)) (((σ_fr (q t)).1).dropUntil r hr_sup) with
      | nil => rfl
      | cons _ rest =>
        rw [hw, Walk.cons_isPath_iff] at hpath
        exact False.elim (hpath.2 (Walk.end_mem_support rest))
    have hdrop_pay0 : G.walkSharedPay σ_fr (((σ_fr (q t)).1).dropUntil r hr_sup) = 0 := by
      rw [← G.walkSharedPay_castDstWalk σ_fr (hmulticast (q t)), hdrop_nil]
      unfold walkSharedPay; simp
    have hq_pay_le : G.playerCost σ_fr (q t) ≤ (1 / 32 : ℝ) * C₀ := by
      rw [G.playerCost_eq_takeUntil_add_dropUntil σ_fr (q t) hr_sup, hdrop_pay0, add_zero]
      exact hr_pay
    have hgap_t := hhom_i t ht
    linarith
  have hw_max : ∀ (t : ℕ) (ht : t < K) (y : V) (hy : y ∈ (σ_fr (q t)).1.support),
      G.IsStoppedRootPrefixValid E_opt σ_fr i C₀ (((σ_fr (q t)).1).takeUntil y hy) →
      w_br t ∈ (((σ_fr (q t)).1).dropUntil y hy).support := by
    intro t ht y hy hy_val
    have hy_pool : y ∈ S_pool t := mem_filter.mpr ⟨List.mem_toFinset.mpr hy, fun _ ↦ hy_val⟩
    rcases isPath_dichotomy_dropUntil_sr (σ_fr (q t)).2 hy (hw_sup t ht) with hok | hrev
    · exact hok
    · have hmin_l := (hw_spec t ht).2 y hy_pool
      dsimp only [dropLen] at hmin_l
      rw [dite_eq_left_of_eq_true (eq_true (hw_sup t ht)),
        dite_eq_left_of_eq_true (eq_true hy)] at hmin_l
      obtain ⟨hle, heq_fn⟩ := isPath_dropUntil_length_le_and_eq_sr (σ_fr (q t)).2
        (hw_sup t ht) hrev hy
      have hy_eq : y = w_br t := heq_fn (Nat.le_antisymm hle hmin_l)
      rw [← hy_eq]; exact Walk.start_mem_support _
  let P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t) := fun t ↦
    if ht : t < K then ((σ_fr (q t)).1).takeUntil (w_br t) (hw_sup t ht)
    else by
      have heq : w_br t = G.src (q t) := dite_eq_right_of_eq_false (eq_false ht)
      exact heq ▸ Walk.nil
  have hPbr_eq : ∀ (t : ℕ) (ht : t < K),
      P_br_pre t = ((σ_fr (q t)).1).takeUntil (w_br t) (hw_sup t ht) := fun t ht ↦ by
    dsimp only [P_br_pre]; exact dite_eq_left_of_eq_true (eq_true ht)
  let E_br_suf : ℕ → Finset (Sym2 V) := fun t ↦
    if ht : t < K then (((σ_fr (q t)).1).dropUntil (w_br t) (hw_sup t ht)).edges.toFinset else ∅
  have hPbr_sub : ∀ t < K, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (q t)) := by
    intro t ht e he; rw [hPbr_eq t ht] at he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr (q t)).1 (hw_sup t ht), Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hqt_decomp : ∀ t < K, G.pathEdgeFinset (σ_fr (q t)) ⊆
      (P_br_pre t).edges.toFinset ∪ E_br_suf t := by
    intro t ht e he
    rw [hPbr_eq t ht]; dsimp only [E_br_suf]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hedg := (G.mem_pathEdgeFinset (σ_fr (q t)) e).mp he
    rw [← Walk.take_spec (σ_fr (q t)).1 (hw_sup t ht), Walk.edges_append, List.mem_append] at hedg
    exact hedg.elim (fun h1 ↦ mem_union_left _ (List.mem_toFinset.mpr h1))
      (fun h2 ↦ mem_union_right _ (List.mem_toFinset.mpr h2))
  let takeLen : Player → V → ℕ := fun p x ↦
    if hx : x ∈ (σ_fr p).1.support then ((σ_fr p).1.takeUntil x hx).length else 0
  let Hit : Player → Finset ℕ := fun p ↦ (range K).filter fun s ↦ w_br s ∈ (σ_fr p).1.support
  let Out_all : Finset Player := univ.filter fun p ↦
    p ≠ i ∧ (∀ s < K, q s ≠ p) ∧ (Hit p).Nonempty
  let s_of : Player → ℕ := fun p ↦
    if hp : p ∈ Out_all then
      (exists_min_image (Hit p) (fun s ↦ takeLen p (w_br s)) (mem_filter.mp hp).2.2.2).choose
    else K
  have hsof_spec : ∀ p ∈ Out_all,
      s_of p ∈ Hit p ∧ ∀ s ∈ Hit p, takeLen p (w_br (s_of p)) ≤ takeLen p (w_br s) := by
    intro p hp
    have hsp := (exists_min_image (Hit p) (fun s ↦ takeLen p (w_br s))
      (mem_filter.mp hp).2.2.2).choose_spec
    dsimp only [s_of]; rw [dite_eq_left_of_eq_true (eq_true hp)]; exact hsp
  let D : ℕ → Finset Player := fun t ↦
    if _ : t < K then {q t} ∪ Out_all.filter (fun p ↦ s_of p = t) else ∅
  have hqt_mem_D : ∀ t < K, q t ∈ D t := fun t ht ↦ by
    dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact mem_union_left _ (mem_singleton_self _)
  have hi_not_D : ∀ t < K, i ∉ D t := fun t ht hm ↦ by
    dsimp only [D] at hm; rw [dite_eq_left_of_eq_true (eq_true ht)] at hm
    rcases mem_union.mp hm with hs | hf
    · exact hq_ne_i t ht (mem_singleton.mp hs).symm
    · exact (mem_filter.mp (mem_filter.mp hf).1).2.1 rfl
  have hD_ne_i : ∀ t < K, ∀ p ∈ D t, p ≠ i := fun t ht p hp hpi ↦ hi_not_D t ht (hpi ▸ hp)
  have hD_vis_wb : ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
      w_br t ∈ (σ_fr p).1.support := by
    intro t ht p hp
    dsimp only [D] at hp; rw [dite_eq_left_of_eq_true (eq_true ht)] at hp
    rcases mem_union.mp hp with hs | hf
    · rw [mem_singleton.mp hs]; exact hw_sup t ht
    · rcases mem_filter.mp hf with ⟨hp_out, hsof_eq⟩
      have hm := (hsof_spec p hp_out).1
      rw [hsof_eq] at hm; exact (mem_filter.mp hm).2
  have hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂) := by
    intro t₁ t₂ ht₁ ht₂ hne
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    dsimp only [D] at hp₁ hp₂
    rw [dite_eq_left_of_eq_true (eq_true ht₁)] at hp₁
    rw [dite_eq_left_of_eq_true (eq_true ht₂)] at hp₂
    rcases mem_union.mp hp₁ with hs₁ | hf₁
    · have heq1 := mem_singleton.mp hs₁
      rcases mem_union.mp hp₂ with hs₂ | hf₂
      · exact hne (hq_inj ht₁ ht₂ (heq1.symm.trans (mem_singleton.mp hs₂)))
      · exact (mem_filter.mp (mem_filter.mp hf₂).1).2.2.1 t₁ ht₁ heq1.symm
    · rcases mem_union.mp hp₂ with hs₂ | hf₂
      · exact (mem_filter.mp (mem_filter.mp hf₁).1).2.2.1 t₂ ht₂ (mem_singleton.mp hs₂).symm
      · exact hne ((mem_filter.mp hf₁).2.symm.trans (mem_filter.mp hf₂).2)
  have hD_cover : ∀ t < K, ∀ p : Player, p ≠ i → w_br t ∈ (σ_fr p).1.support →
      ∃ s < K, p ∈ D s := by
    intro t ht p hp_ne hp_vis
    by_cases hanc : ∃ s < K, q s = p
    · rcases hanc with ⟨s, hs, rfl⟩; exact ⟨s, hs, hqt_mem_D s hs⟩
    · push Not at hanc
      have hp_out : p ∈ Out_all := mem_filter.mpr ⟨mem_univ p, hp_ne, hanc,
        ⟨t, mem_filter.mpr ⟨mem_range.mpr ht, hp_vis⟩⟩⟩
      have hs_lt : s_of p < K := mem_range.mp (mem_filter.mp (hsof_spec p hp_out).1).1
      refine ⟨s_of p, hs_lt, ?_⟩
      dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true hs_lt)]
      exact mem_union_right _ (mem_filter.mpr ⟨hp_out, rfl⟩)
  have hD_earliest : ∀ (s' : ℕ) (hs' : s' < K) (p : Player) (hp : p ∈ D s'),
      p ≠ q s' → ∀ (s : ℕ) (_ : s < K) (hvis : w_br s ∈ (σ_fr p).1.support),
        (((σ_fr p).1).takeUntil (w_br s') (hD_vis_wb s' hs' p hp)).length ≤
          (((σ_fr p).1).takeUntil (w_br s) hvis).length := by
    intro s' hs' p hp hp_ne_q s hs hvis
    dsimp only [D] at hp; rw [dite_eq_left_of_eq_true (eq_true hs')] at hp
    rcases mem_union.mp hp with hs_eq | hf
    · exact False.elim (hp_ne_q (mem_singleton.mp hs_eq))
    · rcases mem_filter.mp hf with ⟨hp_out, hsof_eq⟩
      have hle := (hsof_spec p hp_out).2 s (mem_filter.mpr ⟨mem_range.mpr hs, hvis⟩)
      rw [hsof_eq] at hle
      dsimp only [takeLen] at hle
      rwa [dite_eq_left_of_eq_true (eq_true (hD_vis_wb s' hs' p _)),
        dite_eq_left_of_eq_true (eq_true hvis)] at hle
  let P_in : ∀ t < K, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t) :=
    fun t ht p hp ↦ ((σ_fr p).1).takeUntil (w_br t) (hD_vis_wb t ht p hp)
  have hPin_sub : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p) := by
    intro t ht p hp e he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr p).1 (hD_vis_wb t ht p hp), Walk.edges_append]
    exact List.mem_append_left _ (List.mem_toFinset.mp he)
  have hD_drop_eq : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      (((σ_fr p).1).dropUntil (w_br t) (hD_vis_wb t ht p hp)).edges.toFinset = E_br_suf t := by
    intro t ht p hp
    dsimp only [E_br_suf]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    rw [G.isBaseFrozenLocalMin_posCost_dropUntil_eq hpos hmulticast hmin_fr
      (hD_ne_i t ht p hp) (hq_ne_i t ht) (hD_vis_wb t ht p hp) (hw_sup t ht), G.castDstWalk_edges]
  have hsuf_sub_D : ∀ (t : ℕ) (_ : t < K) (p : Player) (_ : p ∈ D t),
      E_br_suf t ⊆ G.pathEdgeFinset (σ_fr p) := by
    intro t ht p hp e he
    rw [← hD_drop_eq t ht p hp] at he
    rw [G.mem_pathEdgeFinset, ← Walk.take_spec (σ_fr p).1 (hD_vis_wb t ht p hp), Walk.edges_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp he)
  have hPin_disj : ∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
      Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t) := by
    intro t ht p hp; rw [← hD_drop_eq t ht p hp]
    exact isPath_takeUntil_disjoint_dropUntil_aet (σ_fr p).2 (hD_vis_wb t ht p hp)
  let Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h)
    | 0 =>
      if hj : 1 ≤ j₀ then
        G.castBothWalk_sr rfl
          (congrArg (fun x ↦ G.src (a (x % n))) (by omega : (j₀ - 1) + 1 = j₀)) (Q_step (j₀ - 1))
      else
        G.castBothWalk_sr rfl
          (congrArg (fun x ↦ G.src (a (x % n))) (by omega : j₀ - 1 - 0 = j₀)) Walk.nil
    | h' + 1 =>
      if hj : h' + 1 < j₀ then
        G.castBothWalk_sr rfl
          (congrArg (fun x ↦ G.src (a (x % n)))
            (by omega : (j₀ - 1 - (h' + 1)) + 1 = j₀ - 1 - h')) (Q_step (j₀ - 1 - (h' + 1)))
      else
        G.castBothWalk_sr rfl
          (congrArg (fun x ↦ G.src (a (x % n)))
            (by omega : j₀ - 1 - (h' + 1) = j₀ - 1 - h')) Walk.nil
  let Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h)
    | 0 => (Q_step j₀).reverse
    | h' + 1 => (Q_step (j₀ + (h' + 1))).reverse
  have hQL_edges : ∀ h < K_L, (Q_L h).edges.toFinset = (Q_step (j₀ - 1 - h)).edges.toFinset := by
    intro h hh; cases h with
    | zero =>
      have hj : 1 ≤ j₀ := by omega
      dsimp only [Q_L]; rw [dite_eq_left_of_eq_true (eq_true hj), Nat.sub_zero]
      erw [G.castBothWalk_edges_sr]; rfl
    | succ h' =>
      have hj : h' + 1 < j₀ := by omega
      dsimp only [Q_L]; rw [dite_eq_left_of_eq_true (eq_true hj)]
      erw [G.castBothWalk_edges_sr]; rfl
  have hQR_edges : ∀ h < K_R, (Q_R h).edges.toFinset = (Q_step (j₀ + h)).edges.toFinset := by
    intro h _
    have hrev_fs : ∀ {x y : V} (P : G.graph.Walk x y), P.reverse.edges.toFinset = P.edges.toFinset :=
      fun P ↦ by ext e; simp [Walk.edges_reverse]
    cases h with
    | zero => exact hrev_fs (Q_step j₀)
    | succ h' => exact hrev_fs (Q_step (j₀ + (h' + 1)))
  have hdst_all : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i :=
    fun _ _ p _ ↦ (hmulticast p).trans (hmulticast i).symm
  let τ_abs := G.lcaTwoWingAbsorbProfile σ_fr (σ_fr i).1
    K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
  let M : ℕ := ∑ t ∈ range K, (D t).card
  have hKL_sum : K_L ≤ ∑ t ∈ range K_L, (D t).card := by
    calc K_L = ∑ _t ∈ range K_L, 1 := by simp
      _ ≤ ∑ t ∈ range K_L, (D t).card := sum_le_sum fun t ht ↦
          card_pos.mpr ⟨q t, hqt_mem_D t (lt_of_lt_of_le (mem_range.mp ht) (Nat.le_add_right _ _))⟩
  have hKR_sum : K_R ≤ ∑ u ∈ range K_R, (D (K_L + u)).card := by
    calc K_R = ∑ _u ∈ range K_R, 1 := by simp
      _ ≤ ∑ u ∈ range K_R, (D (K_L + u)).card := sum_le_sum fun u hu ↦
          card_pos.mpr ⟨q (K_L + u), hqt_mem_D (K_L + u) (by have := mem_range.mp hu; omega)⟩
  have hM_split : M = (∑ t ∈ range K_L, (D t).card) + ∑ u ∈ range K_R, (D (K_L + u)).card :=
    sum_range_add (fun t ↦ (D t).card) K_L K_R
  have hK_le_M : K ≤ M := by rw [hM_split]; exact Nat.add_le_add hKL_sum hKR_sum
  have hσ_fr_i_edges : (σ_fr i).1.edges.toFinset = G.pathEdgeFinset (σ_fr i) := by
    ext e; simp [ShapleyNetworkGame.pathEdgeFinset]
  have hτ_supp : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
      e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i) := by
    have hconf := G.eoptConfined_lcaTwoWingAbsorbProfile E_base σ_fr (σ_fr i).1
      K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
      (by rw [hσ_fr_i_edges]) hPbr_sub hPin_sub
      (fun h hh e he ↦ Or.inr (hQ_base (j₀ - 1 - h) (by omega) e
        (List.mem_toFinset.mp ((hQL_edges h hh) ▸ List.mem_toFinset.mpr he))))
      (fun h hh e he ↦ Or.inr (hQ_base (j₀ + h) (by omega) e
        (List.mem_toFinset.mp ((hQR_edges h hh) ▸ List.mem_toFinset.mpr he))))
    intro p e he
    rcases hconf p e he with ⟨q', hq'⟩ | hbase
    · by_cases hq'i : q' = i
      · subst hq'i; rw [hfr_i] at hq'; exact Or.inr hq'
      · exact Or.inl (hother_base q' hq'i e hq')
    · exact Or.inl hbase
  have habs := G.rosenthalPotential_lcaTwoWingAbsorb_sub_le σ_fr E_ext hExt_sub_fr hExt_load1
    K_L K_R q_L q_R Q_L Q_R w_br P_br_pre E_br_suf D hdst_all P_in hD_disj hi_not_D
    hPbr_sub hqt_decomp hPin_sub hsuf_sub_D hPin_disj
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
    Nat.cast_sum (range K) (fun t ↦ (D t).card)
  have hterm_ear : -((M : ℝ) + 1 - harmonicSum (M + 1)) * C₀ ≤ -(1 / 2 : ℝ) * (M : ℝ) * C₀ := by
    have hhalf := harmonicSum_succ_sub_one_le_half M
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith : -((M : ℝ) + 1 - harmonicSum (M + 1)) ≤ -(1 / 2 : ℝ) * (M : ℝ))
      (le_of_lt hC0_pos)
    linarith
  have hterm_gap :
      (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t))) ≤
        (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    calc (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) :=
          sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hhom_i t (mem_range.mp ht)) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ α) := by rw [← sum_mul, ← hM_cast]
  have hterm_rev :
      (∑ t ∈ range K, (2 * ((D t).card : ℝ)) *
          (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) ≤
        (M : ℝ) * ((1 / 16 : ℝ) * C₀) := by
    calc (∑ t ∈ range K, (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((1 / 16 : ℝ) * C₀) := sum_le_sum fun t ht ↦ by
          have hlt := mem_range.mp ht
          have h1 : (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
              (1 / 32 : ℝ) * C₀ := by
            rw [hPbr_eq t hlt]; exact (hw_valid t hlt).1
          have h2 : (0 : ℝ) ≤ ((D t).card : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = (M : ℝ) * ((1 / 16 : ℝ) * C₀) := by rw [← sum_mul, ← hM_cast]
  have hterm_QL := indexedWing_connector_cost_le_sr m c_step hc_nn hc_one (by omega) hval_L
    (fun h ↦ j₀ - 1 - h) (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ heq ↦ by omega) D hKL_sum (fun h ↦ G.walkEdgeCost (Q_L h))
    (fun _ _ ↦ G.walkEdgeCost_nonneg _)
    (fun h hh ↦ by
      have hec : G.walkEdgeCost (Q_L h) = G.walkEdgeCost (Q_step (j₀ - 1 - h)) := by
        unfold walkEdgeCost; rw [hQL_edges h hh]
      rw [hec]; exact hQ_cost (j₀ - 1 - h) (by omega))
  have hterm_QR := indexedWing_connector_cost_le_sr m c_step hc_nn hc_one hjKR_le hval_R
    (fun h ↦ j₀ + h) (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ heq ↦ by omega) (fun u ↦ D (K_L + u)) hKR_sum (fun h ↦ G.walkEdgeCost (Q_R h))
    (fun _ _ ↦ G.walkEdgeCost_nonneg _)
    (fun h hh ↦ by
      have hec : G.walkEdgeCost (Q_R h) = G.walkEdgeCost (Q_step (j₀ + h)) := by
        unfold walkEdgeCost; rw [hQR_edges h hh]
      rw [hec]; exact hQ_cost (j₀ + h) (by omega))
  have hterm_Q_both :
      (∑ h ∈ range K_L, harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R, harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) ≤
        (M : ℝ) * ((256 : ℝ) ^ α / 32) := by
    have hsp : (M : ℝ) = ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) +
        ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) := by exact_mod_cast hM_split
    rw [hsp, add_mul]; exact add_le_add hterm_QL hterm_QR
  have hdrop_act : G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
      -(11 / 64 : ℝ) * (M : ℝ) * C₀ := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (le_trans hK1 hK_le_M)
    have hpow_le_ext : (M : ℝ) * (256 : ℝ) ^ α ≤ (M : ℝ) * C₀ :=
      mul_le_mul_of_nonneg_left hExt_cls (le_of_lt hM_pos_r)
    have hMC_pos : 0 < (M : ℝ) * C₀ := mul_pos hM_pos_r hC0_pos
    change G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr ≤
      -((M : ℝ) + 1 - harmonicSum (M + 1)) * C₀ +
        (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ_fr i - G.playerCost σ_fr (q t))) +
        (∑ t ∈ range K, (2 * ((D t).card : ℝ)) *
          (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) +
        (∑ h ∈ range K_L, harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R, harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) at habs
    linarith [habs, hpot_fr_le, hterm_ear, hterm_gap, hterm_rev, hterm_Q_both, hpow_le_ext, hMC_pos]
  have hvis_wb_le_M : ∀ t < K, (G.nonFrozenVisitors σ_fr i (w_br t)).card ≤ M := fun t ht ↦ by
    have hsub_bi : G.nonFrozenVisitors σ_fr i (w_br t) ⊆ (range K).biUnion D := fun p hp ↦ by
      rcases (mem_filter.mp hp).2 with ⟨hp_ne, hp_vis⟩
      obtain ⟨s, hs, hps⟩ := hD_cover t ht p hp_ne hp_vis
      exact mem_biUnion.mpr ⟨s, mem_range.mpr hs, hps⟩
    have hpw : ((range K : Finset ℕ) : Set ℕ).PairwiseDisjoint D :=
      fun s₁ hs₁ s₂ hs₂ hne ↦ hD_disj (mem_range.mp hs₁) (mem_range.mp hs₂) hne
    exact (card_le_card hsub_bi).trans_eq (card_biUnion hpw)
  have hball_direct : ∀ t < K, ∀ e ∈ G.pathEdgeFinset (τ_abs (q t)),
      (∃ s < m, e ∈ (Q_step s).edges.toFinset) ∨ e ∈ G.pathEdgeFinset (σ_act i) := by
    intro t ht e he
    have hex_t : ∃ s < K, q t ∈ D s := ⟨t, ht, hqt_mem_D t ht⟩
    dsimp only [τ_abs, lcaTwoWingAbsorbProfile] at he
    rw [dite_eq_left_of_eq_true (eq_true hex_t)] at he
    let t_f := Nat.find hex_t
    have htf_lt : t_f < K := (Nat.find_spec hex_t).1
    have htf_mem : q t ∈ D t_f := (Nat.find_spec hex_t).2
    have htf_eq : t_f = t := by
      by_contra hne
      exact Finset.disjoint_left.mp (hD_disj htf_lt ht hne) htf_mem (hqt_mem_D t ht)
    rcases G.mem_pathEdgeFinset_lcaTwoWingAbsorbPath (σ_fr i).1 K_L Q_L Q_R w_br P_br_pre
        t_f (hdst_all t_f htf_lt (q t) htf_mem) (P_in t_f htf_lt (q t) htf_mem) he with
      hlca | (hback | hPi)
    · exfalso
      have hlca_nil :
          (G.lcaBridgeWalk (P_in t_f htf_lt (q t) htf_mem) (P_br_pre t_f)).edges = [] := by
        have hfn : ∀ (s₁ s₂ : ℕ) (hs : s₁ = s₂) (hs₁ : s₁ < K) (hm₁ : q s₂ ∈ D s₁),
            (G.lcaBridgeWalk (P_in s₁ hs₁ (q s₂) hm₁) (P_br_pre s₁)).edges = [] := by
          intro s₁ s₂ hs hs₁ hm₁; subst hs
          have hpeq : P_in s₁ hs₁ (q s₁) hm₁ = P_br_pre s₁ := by
            dsimp only [P_in]; rw [hPbr_eq s₁ hs₁]
          rw [hpeq]
          exact G.lcaBridgeWalk_self_edges_eq_nil (P_br_pre s₁)
            (by rw [hPbr_eq s₁ hs₁]; exact (σ_fr (q s₁)).2.takeUntil (hw_sup s₁ hs₁))
        exact hfn t_f t htf_eq htf_lt htf_mem
      rw [hlca_nil] at hlca; simp at hlca
    · rcases G.mem_edges_twoWingBackWalk K_L Q_L Q_R t_f (List.mem_toFinset.mp hback) with
        ⟨htL, h, hh_le, hmL⟩ | ⟨htR, h, hh_le, hmR⟩
      · refine Or.inl ⟨j₀ - 1 - h, by omega, ?_⟩
        rw [← hQL_edges h (lt_of_le_of_lt hh_le htL)]; exact List.mem_toFinset.mpr hmL
      · refine Or.inl ⟨j₀ + h, by omega, ?_⟩
        rw [← hQR_edges h (by omega)]; exact List.mem_toFinset.mpr hmR
    · rw [hσ_fr_i_edges, hfr_i] at hPi; exact Or.inr hPi
  refine Or.inr ⟨σ_fr, τ_abs, w_br, M, hbc_fr, hmin_fr, hpot_fr_le, hK_le_M, hτ_supp,
    fun t ht ↦ ⟨hw_sup t ht, hw_ne_r t ht, hw_valid t ht⟩,
    hvis_wb_le_M, hball_direct, ?_, hdrop_act⟩
  intro t ht v₀ u₀ hv₀ hu₀ hu₀_val hconst hheavy
  obtain ⟨e_del, he_W, he_zero, he_not_opt⟩ :=
    G.stoppedRoot_heavyChain_exists_deleted_edge hpos hmulticast hmin_fr hC0_pos
      K_L K_R q_L q_R hq_ne_i Q_L Q_R w_br hw_sup hw_ne_r hw_valid hw_max
      P_br_pre hPbr_eq D hdst_all hD_vis_wb hD_ne_i hD_cover hD_earliest
      P_in (fun _ _ _ _ ↦ rfl) ht hv₀ hu₀ hu₀_val hconst hheavy
  refine ⟨e_del, he_W, fun hnot_Q hnot_act ↦ he_zero ?_ ?_ (by rwa [hfr_i]), he_not_opt⟩
  · intro h hh; rw [hQL_edges h hh]; exact hnot_Q (j₀ - 1 - h) (by omega)
  · intro h hh; rw [hQR_edges h hh]; exact hnot_Q (j₀ + h) (by omega)

end StoppedRootDirectAnchorAbsorption

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
