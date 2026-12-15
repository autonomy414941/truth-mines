/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.AnchorGapMaximalRootPartition

/-!
# Shifted-Scale Bounded-Load Two-Wing Ball Exclusion at `IsEoptLocalMin` Profiles

Applies `rosenthalPotential_boundedLoadLcaTwoWingAbsorb_sub_le` (`BoundedLoadTwoWingCoalescing`)
together with `exists_anchorGap_maximalRoot_twoWing_partition` (`AnchorGapMaximalRootPartition`) at
a dyadically shifted harmonic ball scale `β = α - d` (`1 ≤ d`, `d + 2 ≤ α`) directly to any
`IsEoptLocalMin E_opt σ` profile (with zero external edge addition, since `lcaTwoWingAbsorbProfile`
is `EoptConfined E_opt σ`):

* **`isEoptLocalMin_boundedLoad_shiftedBall_exclusion`**:
  Whenever `81 * L₀ * (L₀ + 1) < 128 * 256 ^ d` (`1 ≤ L₀`, `1 ≤ d`, `2 * L₀ < n`), no player
  `i = a (j₀ % n)` (`n ≤ j₀ < 2 * n`) at any `IsEoptLocalMin E_opt σ` profile can traverse a
  bounded-load edge set `E_low ⊆ pathEdgeFinset (σ i)` (`∀ e ∈ E_low, edgeLoad σ e ≤ L₀`) of cost
  `≥ 256 ^ α` (`d + 2 ≤ α`) unless the shifted two-sided harmonic ball `[l_{α - d}(j₀), r_{α - d}(j₀)]`
  is strictly interior (`0 < l_{α - d}(j₀)` and `r_{α - d}(j₀) < 3 * n`, zero wrap-around) and has
  total two-wing width `(j₀ - l_{α - d}(j₀)) + (r_{α - d}(j₀) - j₀) < 2 * L₀`.
* **`isEoptLocalMin_load128_shifted2Ball_width_lt_256` &
  `isEoptLocalMin_load19_shifted1Ball_width_lt_38`**:
  Concrete specializations to `(L₀ = 128, d = 2)` (`< 256` width for `4 ≤ α`, `257 ≤ n`) and
  `(L₀ = 19, d = 1)` (`< 38` width for `3 ≤ α`, `39 ≤ n`).
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section ShiftedBallBoundedLoadExclusion

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

private def castBothWalk_sbl {x x' y y' : V} (hx : x = x') (hy : y = y')
    (w : G.graph.Walk x y) : G.graph.Walk x' y' :=
  hx ▸ hy ▸ w

private lemma castBothWalk_edges_sbl {x x' y y' : V} (hx : x = x') (hy : y = y')
    (w : G.graph.Walk x y) :
    (G.castBothWalk_sbl hx hy w).edges = w.edges := by
  subst hx; subst hy; rfl

private lemma isEoptLocalMin_neighbor_playerCost_sub_le_sbl
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    {i q_nb : Player} (hq_ne : q_nb ≠ i)
    (W_nb : G.graph.Walk (G.src i) (G.src q_nb))
    (hWnb_safe : ∀ e ∈ W_nb.edges, (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt) :
    G.playerCost σ i - G.playerCost σ q_nb ≤ G.walkEdgeCost W_nb := by
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    (W_nb.append
      (G.castDstWalk ((hmulticast q_nb).trans (hmulticast i).symm) (σ q_nb).1)).toPath
  let τ : G.Profile := Function.update σ i p_ab
  have hconf : G.EoptConfined E_opt σ τ := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      change e ∈ G.pathEdgeFinset (Function.update σ p p_ab p) at he
      rw [Function.update_self] at he
      have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, List.mem_append] at hedg
      rcases hedg with h1 | h2
      · exact hWnb_safe e h1
      · rw [G.castDstWalk_edges] at h2
        exact Or.inl ⟨q_nb, (G.mem_pathEdgeFinset (σ q_nb) e).mpr h2⟩
    · change e ∈ G.pathEdgeFinset (Function.update σ i p_ab p) at he
      rw [Function.update_of_ne hpi] at he
      exact Or.inl ⟨p, he⟩
  have hpot_ge : G.rosenthalPotential σ ≤ G.rosenthalPotential τ := hmin τ hconf
  have hexact := G.rosenthalPotential_update_sub σ i p_ab
  have hpay_i : G.playerCost τ i ≤ G.walkEdgeCost W_nb + G.playerCost σ q_nb := by
    have hpt :
        ∀ e ∈ G.pathEdgeFinset (τ i),
          G.cost e / (G.edgeLoad τ e : ℝ) ≤
            (if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
              (if e ∈ G.pathEdgeFinset (σ q_nb) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) := by
      intro e he_τ
      have he_sub : e ∈ W_nb.edges.toFinset ∨ e ∈ G.pathEdgeFinset (σ q_nb) := by
        change e ∈ G.pathEdgeFinset (Function.update σ i p_ab i) at he_τ
        rw [Function.update_self] at he_τ
        have hedg := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he_τ)
        rw [Walk.edges_append, List.mem_append] at hedg
        rcases hedg with h1 | h2
        · exact Or.inl (List.mem_toFinset.mpr h1)
        · rw [G.castDstWalk_edges] at h2
          exact Or.inr ((G.mem_pathEdgeFinset (σ q_nb) e).mpr h2)
      have hpos_τ : (1 : ℝ) ≤ (G.edgeLoad τ e : ℝ) := by
        exact_mod_cast G.edgeLoad_pos_of_mem he_τ
      by_cases heW : e ∈ W_nb.edges.toFinset
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h heW)]
        have h1 : G.cost e / (G.edgeLoad τ e : ℝ) ≤ G.cost e :=
          div_le_self (G.cost_nonneg e) hpos_τ
        have h2 : (0 : ℝ) ≤
            if e ∈ G.pathEdgeFinset (σ q_nb) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
          split_ifs
          · exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
          · exact le_rfl
        linarith
      · have heq : e ∈ G.pathEdgeFinset (σ q_nb) := he_sub.resolve_left heW
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (heW h), zero_add,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h heq)]
        have hpos_σ : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
          by exact_mod_cast G.edgeLoad_pos_of_mem heq
        have hload_le : G.edgeLoad σ e ≤ G.edgeLoad τ e := by
          unfold ShapleyNetworkGame.edgeLoad
          refine card_le_card fun p hp ↦ ?_
          have hep : e ∈ G.pathEdgeFinset (σ p) := (mem_filter.mp hp).2
          refine mem_filter.mpr ⟨mem_univ p, ?_⟩
          by_cases hpi : p = i
          · subst hpi; exact he_τ
          · change e ∈ G.pathEdgeFinset (Function.update σ i p_ab p)
            rwa [Function.update_of_ne hpi]
        exact div_le_div_of_nonneg_left (G.cost_nonneg e) hpos_σ (by exact_mod_cast hload_le)
    calc G.playerCost τ i
        ≤ ∑ e ∈ G.pathEdgeFinset (τ i),
            ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
              (if e ∈ G.pathEdgeFinset (σ q_nb) then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) :=
          sum_le_sum hpt
      _ ≤ ∑ e ∈ G.graph.edgeFinset,
            ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
              (if e ∈ G.pathEdgeFinset (σ q_nb) then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
          refine sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset (τ i))
            fun e _ _ ↦ add_nonneg ?_ ?_
          · split_ifs; exact G.cost_nonneg e; exact le_rfl
          · split_ifs; exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl
      _ = G.walkEdgeCost W_nb + G.playerCost σ q_nb := by
          rw [sum_add_distrib, ← sum_filter, ← sum_filter]
          have hW_sub : W_nb.edges.toFinset ⊆ G.graph.edgeFinset := fun e he ↦
            G.graph.mem_edgeFinset.mpr (W_nb.edges_subset_edgeSet (List.mem_toFinset.mp he))
          have hq_sub : G.pathEdgeFinset (σ q_nb) ⊆ G.graph.edgeFinset :=
            G.pathEdgeFinset_subset_edgeFinset (σ q_nb)
          have hf1 : G.graph.edgeFinset.filter (fun e ↦ e ∈ W_nb.edges.toFinset) =
              W_nb.edges.toFinset := by
            ext e; simp only [mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hW_sub h, h⟩⟩
          have hf2 : G.graph.edgeFinset.filter (fun e ↦ e ∈ G.pathEdgeFinset (σ q_nb)) =
              G.pathEdgeFinset (σ q_nb) := by
            ext e; simp only [mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hq_sub h, h⟩⟩
          rw [hf1, hf2]; rfl
  have _ := hq_ne
  linarith

/-- **Shifted-Scale Bounded-Load Two-Wing Ball Exclusion at `IsEoptLocalMin` Profiles**:
At any `IsEoptLocalMin E_opt σ` profile of a strictly positive-cost multicast game, for any load
cap `1 ≤ L₀` and dyadic shift `1 ≤ d` satisfying `81 * L₀ * (L₀ + 1) < 128 * 256 ^ d` and
`2 * L₀ < Fintype.card Player`, whenever player `i = a (j₀ % n)` (`n ≤ j₀ < 2 * n`) traverses a
bounded-load edge set `E_low ⊆ pathEdgeFinset (σ i)` (`∀ e ∈ E_low, edgeLoad σ e ≤ L₀`) of cost
`256 ^ α ≤ ∑ e ∈ E_low, cost e` (`d + 2 ≤ α`), the shifted class-`(α - d)` two-sided harmonic ball
around `j₀` never hits the tour boundaries (`0 < l_{α - d}(j₀)` and `r_{α - d}(j₀) < 3 * n`, zero
wrap-around) and contains strictly fewer than `2 * L₀` other tour indices. -/
theorem isEoptLocalMin_boundedLoad_shiftedBall_exclusion
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_opt : ∀ e ∈ Q_left.edges, e ∈ E_opt)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_opt : ∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 3 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 3 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_end1 : G.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1))
    (hQl_end3 : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1))
    {L₀ d α j₀ : ℕ}
    (hL0_pos : 1 ≤ L₀) (hd_pos : 1 ≤ d)
    (hgain : 81 * (L₀ : ℝ) * ((L₀ : ℝ) + 1) < 128 * (256 : ℝ) ^ d)
    (hn_gt : 2 * L₀ < Fintype.card Player)
    (hdα : d + 2 ≤ α)
    (hjL : Fintype.card Player ≤ j₀) (hjR : j₀ < 2 * Fintype.card Player)
    (E_low : Finset (Sym2 V))
    (hLow_sub : E_low ⊆ G.pathEdgeFinset (σ (a (j₀ % Fintype.card Player))))
    (hLow_load : ∀ e ∈ E_low, G.edgeLoad σ e ≤ L₀)
    (hLow_cls : (256 : ℝ) ^ α ≤ ∑ e ∈ E_low, G.cost e) :
    let n := Fintype.card Player
    let m := 3 * n
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
    let β := α - d
    0 < leftHarmonicStart Ref cls β j₀ ∧
    rightHarmonicEnd m Ref cls β j₀ < m ∧
    (j₀ - leftHarmonicStart Ref cls β j₀) + (rightHarmonicEnd m Ref cls β j₀ - j₀) < 2 * L₀ := by
  intro n m Ref cls β
  have hcard : 0 < Fintype.card Player := by omega
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  have hβ2 : 2 ≤ β := by dsimp only [β]; omega
  have hα_eq : α = β + d := by dsimp only [β]; omega
  let i : Player := a (j₀ % n)
  let C_low : ℝ := ∑ e ∈ E_low, G.cost e
  have hClow_ge : (256 : ℝ) ^ d * (256 : ℝ) ^ β ≤ C_low := by
    have h1 : (256 : ℝ) ^ α = (256 : ℝ) ^ d * (256 : ℝ) ^ β := by
      rw [hα_eq, pow_add]; ring
    linarith
  have hpowβ_pos : (0 : ℝ) < (256 : ℝ) ^ β := by positivity
  have hpowd_ge : (256 : ℝ) ≤ (256 : ℝ) ^ d := by
    calc (256 : ℝ) = (256 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (256 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd_pos
  have hL0_pos_r : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL0_pos
  have hpay_i_ge : C_low / (L₀ : ℝ) ≤ G.playerCost σ i := by
    unfold ShapleyNetworkGame.playerCost
    have hsub_sum :=
      sum_le_sum_of_subset_of_nonneg hLow_sub
        (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg (G.edgeLoad σ e)))
    have hlow_div :
        C_low / (L₀ : ℝ) ≤ ∑ e ∈ E_low, G.cost e / (G.edgeLoad σ e : ℝ) := by
      have hdiv_rw : C_low / (L₀ : ℝ) = ∑ e ∈ E_low, G.cost e / (L₀ : ℝ) := by
        dsimp only [C_low]
        simp_rw [div_eq_mul_inv]
        exact sum_mul E_low G.cost (L₀ : ℝ)⁻¹
      rw [hdiv_rw]
      refine sum_le_sum fun e he ↦ ?_
      have hpos_e : (0 : ℝ) < (G.edgeLoad σ e : ℝ) :=
        by exact_mod_cast G.edgeLoad_pos_of_mem (hLow_sub he)
      exact div_le_div_of_nonneg_left (G.cost_nonneg e) hpos_e
        (by exact_mod_cast hLow_load e he)
    exact hlow_div.trans hsub_sum
  have hno_bdy :
      0 < leftHarmonicStart Ref cls β j₀ ∧ rightHarmonicEnd m Ref cls β j₀ < m := by
    have hrend_le_m : rightHarmonicEnd m Ref cls β j₀ ≤ m :=
      (rightHarmonicEnd_mem_and_valid m Ref cls β (by dsimp only [m, n]; omega)).2.1
    by_contra hbad
    have hor : leftHarmonicStart Ref cls β j₀ = 0 ∨ rightHarmonicEnd m Ref cls β j₀ = m := by
      rcases Nat.eq_zero_or_pos (leftHarmonicStart Ref cls β j₀) with h0 | hpos_l
      · exact Or.inl h0
      · exact Or.inr (le_antisymm hrend_le_m (not_lt.mp fun hlt ↦ hbad ⟨hpos_l, hlt⟩))
    have hcap :=
      G.tripledTour_twoSided_wrapAround_playerCost_le hmulticast hcard hmin
        a hinj hsurj Q_left (fun e he ↦ Or.inr (hQl_opt e he))
        Q_step (fun s hs e he ↦ Or.inr (hQ_opt s hs e he))
        c_step hc_nn hc_one hQ_cost hQl_end1 hQl_end3 hβ2 hjL hjR hor i
    have h17_lt : (17 / 256 : ℝ) * (L₀ : ℝ) < (256 : ℝ) ^ d := by
      have h1 : (1 : ℝ) ≤ (L₀ : ℝ) + 1 := by linarith
      nlinarith
    have hdiv_gt : (17 / 256 : ℝ) * (256 : ℝ) ^ β < C_low / (L₀ : ℝ) := by
      rw [lt_div_iff₀ hL0_pos_r]
      nlinarith
    linarith
  refine ⟨hno_bdy.1, hno_bdy.2, ?_⟩
  by_contra hwidth_ge
  have hwidth :
      2 * L₀ ≤ (j₀ - leftHarmonicStart Ref cls β j₀) + (rightHarmonicEnd m Ref cls β j₀ - j₀) :=
    not_lt.mp hwidth_ge
  let K_L0 := j₀ - leftHarmonicStart Ref cls β j₀
  let K_R0 := rightHarmonicEnd m Ref cls β j₀ - j₀
  have hval_L0 : IsValidHarmonicRange Ref cls β (j₀ - K_L0) j₀ := by
    have hl_le_j0 := (leftHarmonicStart_le_and_valid Ref cls β j₀).1
    have heq : j₀ - K_L0 = leftHarmonicStart Ref cls β j₀ := by dsimp only [K_L0]; omega
    rw [heq]; exact (leftHarmonicStart_le_and_valid Ref cls β j₀).2
  have hj0_le_m : j₀ ≤ m := by dsimp only [m, n]; omega
  have hval_R0 : IsValidHarmonicRange Ref cls β j₀ (j₀ + K_R0) := by
    have hj0_le_r := (rightHarmonicEnd_mem_and_valid m Ref cls β hj0_le_m).1
    have heq : j₀ + K_R0 = rightHarmonicEnd m Ref cls β j₀ := by dsimp only [K_R0]; omega
    rw [heq]
    exact (rightHarmonicEnd_mem_and_valid m Ref cls β hj0_le_m).2.2
  have hKL0_le : K_L0 ≤ j₀ := Nat.sub_le _ _
  have hjKR0_le : j₀ + K_R0 ≤ m := by
    have h1 := hno_bdy.2; dsimp only [K_R0]; omega
  have hex_wings :
      ∃ K_L K_R : ℕ,
        K_L ≤ j₀ ∧ j₀ + K_R ≤ m ∧ 2 * L₀ ≤ K_L + K_R ∧ K_L + K_R < n ∧
        IsValidHarmonicRange Ref cls β (j₀ - K_L) j₀ ∧
        IsValidHarmonicRange Ref cls β j₀ (j₀ + K_R) := by
    by_cases hlt_n : K_L0 + K_R0 < n
    · exact ⟨K_L0, K_R0, hKL0_le, hjKR0_le, hwidth, hlt_n, hval_L0, hval_R0⟩
    · have htr := wrapAround_wing_truncation Ref cls hn2 hKL0_le hjKR0_le
        (not_lt.mp hlt_n) hval_L0 hval_R0
      exact ⟨min K_L0 (n - 1), (n - 1) - min K_L0 (n - 1),
        htr.1, htr.2.1, by dsimp only [n] at *; omega, htr.2.2.2.2.1,
        htr.2.2.2.2.2.1, htr.2.2.2.2.2.2⟩
  rcases hex_wings with ⟨K_L, K_R, hKL_le, hjKR_le, hK_ge, hK_lt, hval_L, hval_R⟩
  let K := K_L + K_R
  let E_base : Set (Sym2 V) :=
    {e : Sym2 V | (∃ q : Player, e ∈ G.pathEdgeFinset (σ q)) ∨ e ∈ E_opt}
  have hmin_fr : G.IsBaseFrozenLocalMin E_base i σ :=
    G.isBaseFrozenLocalMin_of_isEoptLocalMin hmin i
  have hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base :=
    fun s hs e he ↦ Or.inr (hQ_opt s hs e he)
  let q_L : ℕ → Player := fun t ↦ a (((j₀ - 1) - t) % n)
  let q_R : ℕ → Player := fun u ↦ a (((j₀ + u) + 1) % n)
  let q : ℕ → Player := twoWingAnchor q_L q_R K_L
  have hmod_ne_of_lt : ∀ {x y : ℕ}, x < y → y - x < n → a (x % n) ≠ a (y % n) := by
    intro x y hxy hdiff heq_a
    have hmod_eq : x % n = y % n := hinj (Nat.mod_lt x hcard) (Nat.mod_lt y hcard) heq_a
    let δ := y - x
    have hy_eq : y = x + δ := by omega
    have hadd_mod : (x + δ) % n = (x % n + δ) % n := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hdiff]
    rw [hy_eq, hadd_mod] at hmod_eq
    have hx_lt : x % n < n := Nat.mod_lt x hcard
    by_cases hsum_lt : x % n + δ < n
    · rw [Nat.mod_eq_of_lt hsum_lt] at hmod_eq; omega
    · have hsub_lt : x % n + δ - n < n := by omega
      have hrw : x % n + δ = (x % n + δ - n) + n := by omega
      rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hmod_eq; omega
  let pos_idx : ℕ → ℕ := fun t ↦ if t < K_L then (j₀ - 1) - t else (j₀ + (t - K_L)) + 1
  have hq_eq_pos : ∀ t < K, q t = a ((pos_idx t) % n) := by
    intro t _; dsimp only [q, twoWingAnchor, q_L, q_R, pos_idx]; split_ifs <;> rfl
  have hpos_bounds : ∀ t < K, j₀ - K_L ≤ pos_idx t ∧ pos_idx t ≤ j₀ + K_R ∧ pos_idx t ≠ j₀ := by
    intro t _; dsimp only [pos_idx]; split_ifs <;> refine ⟨by omega, by omega, by omega⟩
  have hq_ne_i : ∀ t < K, q t ≠ i := by
    intro t ht; rw [hq_eq_pos t ht]; dsimp only [i]
    rcases lt_or_gt_of_ne (hpos_bounds t ht).2.2 with hlt | hgt
    · exact hmod_ne_of_lt hlt (by have := hpos_bounds t ht; omega)
    · exact Ne.symm (hmod_ne_of_lt hgt (by have := hpos_bounds t ht; omega))
  have hq_inj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K → t₂ < K → q t₁ = q t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq_q
    rw [hq_eq_pos t₁ ht₁, hq_eq_pos t₂ ht₂] at heq_q
    have hp_eq : pos_idx t₁ = pos_idx t₂ := by
      by_contra hne_p
      rcases lt_or_gt_of_ne hne_p with hlt | hgt
      · exact hmod_ne_of_lt hlt
          (by have := hpos_bounds t₁ ht₁; have := hpos_bounds t₂ ht₂; omega) heq_q
      · exact hmod_ne_of_lt hgt
          (by have := hpos_bounds t₁ ht₁; have := hpos_bounds t₂ ht₂; omega) heq_q.symm
    dsimp only [pos_idx] at hp_eq; split_ifs at hp_eq <;> omega
  have hstep_le_pow :
      ∀ {s : ℕ} (hsm : s < m) (hcls_s : s ∈ Ref → cls s + 2 ≤ β),
        G.walkEdgeCost (Q_step s) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ β := by
    intro s hsm hcls_s
    have h1 := hQ_cost s hsm
    by_cases hpos_s : 0 < c_step s
    · have href_s : s ∈ Ref := mem_filter.mpr ⟨mem_range.mpr hsm, hpos_s⟩
      have hlt_pow : c_step s < (256 : ℝ) ^ (cls s + 1) :=
        (dyadicClass256_spec (hc_one s hsm hpos_s)).2
      have hpow_le : (256 : ℝ) ^ (cls s + 1) ≤ (256 : ℝ) ^ (β - 1) :=
        pow_le_pow_right₀ (by norm_num) (by have := hcls_s href_s; omega)
      have hpow_eq : (256 : ℝ) ^ (β - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ β := by
        have hβ1 : β = (β - 1) + 1 := by omega
        conv_rhs => rw [hβ1, pow_succ]
        ring
      linarith
    · linarith [show (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ β by positivity]
  have hhom_i :
      ∀ t < K, G.playerCost σ i - G.playerCost σ (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ β := by
    intro t ht
    dsimp only [q, twoWingAnchor]
    split_ifs with htL
    · have hidx_eq : ((j₀ - 1) + 1) = j₀ := by omega
      let W_nbL : G.graph.Walk (G.src i) (G.src (q_L 0)) :=
        (G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) hidx_eq) (Q_step (j₀ - 1))).reverse
      have hWnbL_edges : W_nbL.edges.toFinset = (Q_step (j₀ - 1)).edges.toFinset := by
        ext e; simp [W_nbL, G.castDstWalk_edges, Walk.edges_reverse]
      have hWnbL_safe : ∀ e ∈ W_nbL.edges,
          (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt := fun e he ↦
        Or.inr (hQ_opt (j₀ - 1) (by omega) e
          (List.mem_toFinset.mp (hWnbL_edges ▸ List.mem_toFinset.mpr he)))
      have hqL0_ne : q_L 0 ≠ i := by
        have h0 : q 0 = q_L 0 := by
          dsimp only [q, twoWingAnchor]
          exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by omega))
        rw [← h0]; exact hq_ne_i 0 (by omega)
      have hnb := G.isEoptLocalMin_neighbor_playerCost_sub_le_sbl hmulticast hmin hqL0_ne
        W_nbL hWnbL_safe
      have hWnbL_ec : G.walkEdgeCost W_nbL = G.walkEdgeCost (Q_step (j₀ - 1)) := by
        unfold walkEdgeCost; rw [hWnbL_edges]
      have hcostL : G.walkEdgeCost W_nbL ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ β := by
        rw [hWnbL_ec]
        exact hstep_le_pow (by omega) fun href ↦
          hval_L.2.1 (j₀ - 1) (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩)
      have hval_subL : IsValidHarmonicRange Ref cls β (j₀ - 1 - t) (j₀ - 1) :=
        isValidHarmonicRange_sub Ref cls β (by omega) (by omega) (by omega) hval_L
      have habsL :=
        G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
          hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
          (j_L := j₀ - 1 - t) (j_R := j₀ - 1) (by omega) (by omega)
          (fun x hx ↦ hmod_ne_of_lt (by omega) (by omega)) hval_subL
      change |G.playerCost σ (q_L t) - G.playerCost σ (q_L 0)| ≤ (256 : ℝ) ^ β / 32 at habsL
      linarith [(abs_le.mp habsL).1]
    · let u := t - K_L
      have hu : u < K_R := by omega
      have hqR0_ne : q_R 0 ≠ i := by
        have h0 : q K_L = q_R 0 := by
          dsimp only [q, twoWingAnchor]
          rw [ite_eq_right_iff.mpr fun hlt ↦ False.elim ((lt_irrefl K_L) hlt), Nat.sub_self]
        rw [← h0]; exact hq_ne_i K_L (by omega)
      have hnb := G.isEoptLocalMin_neighbor_playerCost_sub_le_sbl hmulticast hmin hqR0_ne
        (Q_step j₀) (fun e he ↦ Or.inr (hQ_opt j₀ (by omega) e he))
      have hcostR : G.walkEdgeCost (Q_step j₀) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ β :=
        hstep_le_pow (by omega) fun href ↦
          hval_R.2.1 j₀ (mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, href⟩)
      have hval_subR : IsValidHarmonicRange Ref cls β (j₀ + 1) ((j₀ + 1) + u) :=
        isValidHarmonicRange_sub Ref cls β (by omega) (Nat.le_add_right _ u) (by omega) hval_R
      have habsR :=
        G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
          hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
          (j_L := j₀ + 1) (j_R := (j₀ + 1) + u) (by omega) (by omega)
          (fun x hx ↦ Ne.symm (hmod_ne_of_lt (by omega) (by omega))) hval_subR
      change |G.playerCost σ (q_R 0) - G.playerCost σ (a (((j₀ + 1) + u) % n))| ≤
        (256 : ℝ) ^ β / 32 at habsR
      have hqR_eq : a (((j₀ + 1) + u) % n) = q_R u := by dsimp only [q_R]; congr 2; omega
      rw [hqR_eq] at habsR
      linarith [(abs_le.mp habsR).2]
  have hanchor_gap :=
    G.isBaseFrozenLocalMin_twoWing_anchor_cost_abs_sub_le hmulticast m a hinj
      Q_step hQ_base c_step hc_nn hc_one hQ_cost hKL_le hjKR_le hK_lt hval_L hval_R hmin_fr
  obtain ⟨w_br, P_br_pre, E_br_suf, D, P_in,
    hD_ge1, hD_disj, hi_not_D, hPbr_sub, hqt_decomp, hPbr_pay, hPin_sub, hsuf_sub, hPin_disj⟩ :=
    G.exists_anchorGap_maximalRoot_twoWing_partition hpos hmulticast hmin_fr
      hpowβ_pos K q hq_ne_i hq_inj hanchor_gap
  let Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h)
    | 0 =>
      if hj : 1 ≤ j₀ then
        G.castBothWalk_sbl rfl
          (congrArg (fun x ↦ G.src (a (x % n))) (by omega : (j₀ - 1) + 1 = j₀))
          (Q_step (j₀ - 1))
      else
        G.castBothWalk_sbl rfl
          (congrArg (fun x ↦ G.src (a (x % n))) (by omega : j₀ - 1 - 0 = j₀))
          Walk.nil
    | h' + 1 =>
      if hj : h' + 1 < j₀ then
        G.castBothWalk_sbl rfl
          (congrArg (fun x ↦ G.src (a (x % n)))
            (by omega : (j₀ - 1 - (h' + 1)) + 1 = j₀ - 1 - h'))
          (Q_step (j₀ - 1 - (h' + 1)))
      else
        G.castBothWalk_sbl rfl
          (congrArg (fun x ↦ G.src (a (x % n)))
            (by omega : j₀ - 1 - (h' + 1) = j₀ - 1 - h'))
          Walk.nil
  let Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h)
    | 0 => (Q_step j₀).reverse
    | h' + 1 => (Q_step (j₀ + (h' + 1))).reverse
  have hQL_edges : ∀ h < K_L, (Q_L h).edges.toFinset = (Q_step (j₀ - 1 - h)).edges.toFinset := by
    intro h hh
    cases h with
    | zero =>
      have hj : 1 ≤ j₀ := by omega
      dsimp only [Q_L]
      rw [dite_eq_left_of_eq_true (eq_true hj), Nat.sub_zero]; erw [G.castBothWalk_edges_sbl]; rfl
    | succ h' =>
      have hj : h' + 1 < j₀ := by omega
      dsimp only [Q_L]
      rw [dite_eq_left_of_eq_true (eq_true hj)]; erw [G.castBothWalk_edges_sbl]; rfl
  have hQR_edges : ∀ h < K_R, (Q_R h).edges.toFinset = (Q_step (j₀ + h)).edges.toFinset := by
    intro h _
    have hrev_fs : ∀ {x y : V} (P : G.graph.Walk x y),
        P.reverse.edges.toFinset = P.edges.toFinset := fun P ↦ by ext e; simp [Walk.edges_reverse]
    cases h with
    | zero => exact hrev_fs (Q_step j₀)
    | succ h' => exact hrev_fs (Q_step (j₀ + (h' + 1)))
  have hdst_all : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i :=
    fun _ _ p _ ↦ (hmulticast p).trans (hmulticast i).symm
  let τ := G.lcaTwoWingAbsorbProfile σ (σ i).1 K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
  have hσi_edges : (σ i).1.edges.toFinset = G.pathEdgeFinset (σ i) := by
    ext e; simp [ShapleyNetworkGame.pathEdgeFinset]
  have hconf_τ : G.EoptConfined E_opt σ τ :=
    G.eoptConfined_lcaTwoWingAbsorbProfile E_opt σ (σ i).1 K_L K_R q_L q_R Q_L Q_R
      w_br P_br_pre D hdst_all P_in (by rw [hσi_edges]) hPbr_sub hPin_sub
      (fun h hh e he ↦ Or.inr (hQ_opt (j₀ - 1 - h) (by omega) e
        (List.mem_toFinset.mp ((hQL_edges h hh) ▸ List.mem_toFinset.mpr he))))
      (fun h hh e he ↦ Or.inr (hQ_opt (j₀ + h) (by omega) e
        (List.mem_toFinset.mp ((hQR_edges h hh) ▸ List.mem_toFinset.mpr he))))
  let M : ℕ := ∑ t ∈ range K, (D t).card
  have hKL_sum : K_L ≤ ∑ t ∈ range K_L, (D t).card := by
    calc K_L = ∑ _t ∈ range K_L, 1 := by simp
      _ ≤ ∑ t ∈ range K_L, (D t).card :=
          sum_le_sum fun t ht ↦ (hD_ge1 t (by have := mem_range.mp ht; omega)).1
  have hKR_sum : K_R ≤ ∑ u ∈ range K_R, (D (K_L + u)).card := by
    calc K_R = ∑ _u ∈ range K_R, 1 := by simp
      _ ≤ ∑ u ∈ range K_R, (D (K_L + u)).card :=
          sum_le_sum fun u hu ↦ (hD_ge1 (K_L + u) (by have := mem_range.mp hu; omega)).1
  have hM_split : M = (∑ t ∈ range K_L, (D t).card) + ∑ u ∈ range K_R, (D (K_L + u)).card :=
    sum_range_add (fun t ↦ (D t).card) K_L K_R
  have hM_ge : 2 * L₀ ≤ M := le_trans hK_ge (by rw [hM_split]; exact Nat.add_le_add hKL_sum hKR_sum)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have h1 : 1 ≤ M := by omega
    exact_mod_cast h1
  have hdrop :
      G.rosenthalPotential τ - G.rosenthalPotential σ ≤
        -((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * C_low +
          (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t))) +
          (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
          (∑ h ∈ range K_L,
            harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
          (∑ h ∈ range K_R,
            harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) :=
    G.rosenthalPotential_boundedLoadLcaTwoWingAbsorb_sub_le σ L₀ E_low hLow_sub hLow_load
      K_L K_R q_L q_R Q_L Q_R w_br P_br_pre E_br_suf D hdst_all P_in
      hD_disj hi_not_D hM_ge hPbr_sub hqt_decomp hPin_sub hsuf_sub hPin_disj
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
    Nat.cast_sum (range K) (fun t ↦ (D t).card)
  have hterm_gap :
      (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t))) ≤
        (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ β) := by
    calc (∑ t ∈ range K, ((D t).card : ℝ) * (G.playerCost σ i - G.playerCost σ (q t)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ β) :=
          sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hhom_i t (mem_range.mp ht))
            (Nat.cast_nonneg _)
      _ = (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ β) := by rw [← sum_mul, ← hM_cast]
  have hterm_rev :
      (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) ≤
        (M : ℝ) * ((1 / 4 : ℝ) * (256 : ℝ) ^ β) := by
    calc (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((1 / 4 : ℝ) * (256 : ℝ) ^ β) := by
          refine sum_le_sum fun t ht ↦ ?_
          have h1 := hPbr_pay t (mem_range.mp ht)
          have h2 : (0 : ℝ) ≤ ((D t).card : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = (M : ℝ) * ((1 / 4 : ℝ) * (256 : ℝ) ^ β) := by rw [← sum_mul, ← hM_cast]
  have hterm_QL :
      (∑ h ∈ range K_L, harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) ≤
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) * ((256 : ℝ) ^ β / 32) :=
    wing_harmonic_connector_budget_le m c_step hc_nn hc_one (by omega) hval_L
      (fun h ↦ j₀ - 1 - h)
      (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun h₁ h₂ hh₁ hh₂ heq ↦ by omega) D hKL_sum
      (fun h ↦ G.walkEdgeCost (Q_L h))
      (fun h _ ↦ sum_nonneg fun e _ ↦ G.cost_nonneg e)
      (fun h hh ↦ by
        have hec : G.walkEdgeCost (Q_L h) = G.walkEdgeCost (Q_step (j₀ - 1 - h)) := by
          unfold walkEdgeCost; rw [hQL_edges h hh]
        rw [hec]; exact hQ_cost (j₀ - 1 - h) (by omega))
  have hterm_QR :
      (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) ≤
        ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) * ((256 : ℝ) ^ β / 32) :=
    wing_harmonic_connector_budget_le m c_step hc_nn hc_one hjKR_le hval_R
      (fun h ↦ j₀ + h)
      (fun h hh ↦ mem_Ico.mpr ⟨Nat.le_add_right j₀ h, Nat.add_lt_add_left hh j₀⟩)
      (fun h₁ h₂ _ _ heq ↦ by omega) (fun u ↦ D (K_L + u)) hKR_sum
      (fun h ↦ G.walkEdgeCost (Q_R h))
      (fun h _ ↦ sum_nonneg fun e _ ↦ G.cost_nonneg e)
      (fun h hh ↦ by
        have hec : G.walkEdgeCost (Q_R h) = G.walkEdgeCost (Q_step (j₀ + h)) := by
          unfold walkEdgeCost; rw [hQR_edges h hh]
        rw [hec]; exact hQ_cost (j₀ + h) (by omega))
  have hM_split_r :
      (M : ℝ) =
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) +
          ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) := by
    exact_mod_cast hM_split
  have hdenom_pos : (0 : ℝ) < 2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1) := by positivity
  have hgain_term :
      -((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * C_low ≤
        -((M : ℝ) * (((256 : ℝ) ^ d / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * (256 : ℝ) ^ β)) := by
    have hfac : (0 : ℝ) ≤ (M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)) :=
      div_nonneg (le_of_lt hM_pos) (le_of_lt hdenom_pos)
    have hmul := mul_le_mul_of_nonneg_left hClow_ge hfac
    have hrew :
        (M : ℝ) * (((256 : ℝ) ^ d / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * (256 : ℝ) ^ β) =
          ((M : ℝ) / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * ((256 : ℝ) ^ d * (256 : ℝ) ^ β) := by
      ring
    linarith
  have hstrict_coef :
      (81 / 256 : ℝ) < (256 : ℝ) ^ d / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1)) := by
    rw [lt_div_iff₀ hdenom_pos]; linarith
  have hpot_ge : 0 ≤ G.rosenthalPotential τ - G.rosenthalPotential σ :=
    sub_nonneg.mpr (hmin τ hconf_τ)
  have hcomb :
      G.rosenthalPotential τ - G.rosenthalPotential σ ≤
        (M : ℝ) * ((256 : ℝ) ^ β) *
          ((81 / 256 : ℝ) - (256 : ℝ) ^ d / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) := by
    have hM_mul_32 :
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) * ((256 : ℝ) ^ β / 32) +
          ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) * ((256 : ℝ) ^ β / 32) =
        (M : ℝ) * ((256 : ℝ) ^ β / 32) := by
      rw [← add_mul, ← hM_split_r]
    have halg_comb :
        -((M : ℝ) * (((256 : ℝ) ^ d / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) * (256 : ℝ) ^ β)) +
          (M : ℝ) * ((9 / 256 : ℝ) * (256 : ℝ) ^ β) +
          (M : ℝ) * ((1 / 4 : ℝ) * (256 : ℝ) ^ β) +
          (M : ℝ) * ((256 : ℝ) ^ β / 32) =
        (M : ℝ) * ((256 : ℝ) ^ β) *
          ((81 / 256 : ℝ) - (256 : ℝ) ^ d / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) := by
      ring
    linarith [hdrop, hgain_term, hterm_gap, hterm_rev, hterm_QL, hterm_QR, hM_mul_32, halg_comb]
  have hneg :
      (M : ℝ) * ((256 : ℝ) ^ β) *
          ((81 / 256 : ℝ) - (256 : ℝ) ^ d / (2 * (L₀ : ℝ) * ((L₀ : ℝ) + 1))) < 0 := by
    have hprod_pos : (0 : ℝ) < (M : ℝ) * (256 : ℝ) ^ β := mul_pos hM_pos hpowβ_pos
    nlinarith
  linarith

/-- Concrete Core-`128` specialization (`L₀ = 128`, `d = 2`, `4 ≤ α`, `257 ≤ n`): at every
`IsEoptLocalMin E_opt σ` state, any bounded-load (`≤ 128`) edge subset `E_low ⊆ pathEdgeFinset (σ i)`
of cost `≥ 256 ^ α` forces `0 < leftHarmonicStart (α - 2) j₀`, `rightHarmonicEnd (3 * n) (α - 2) j₀ < 3 * n`,
and two-wing shifted ball width `< 256`. -/
theorem isEoptLocalMin_load128_shifted2Ball_width_lt_256
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_opt : ∀ e ∈ Q_left.edges, e ∈ E_opt)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_opt : ∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 3 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 3 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_end1 : G.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1))
    (hQl_end3 : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1))
    (hn257 : 257 ≤ Fintype.card Player)
    {α j₀ : ℕ} (hα4 : 4 ≤ α)
    (hjL : Fintype.card Player ≤ j₀) (hjR : j₀ < 2 * Fintype.card Player)
    (E_low : Finset (Sym2 V))
    (hLow_sub : E_low ⊆ G.pathEdgeFinset (σ (a (j₀ % Fintype.card Player))))
    (hLow_load : ∀ e ∈ E_low, G.edgeLoad σ e ≤ 128)
    (hLow_cls : (256 : ℝ) ^ α ≤ ∑ e ∈ E_low, G.cost e) :
    let n := Fintype.card Player
    let m := 3 * n
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
    0 < leftHarmonicStart Ref cls (α - 2) j₀ ∧
    rightHarmonicEnd m Ref cls (α - 2) j₀ < m ∧
    (j₀ - leftHarmonicStart Ref cls (α - 2) j₀) +
      (rightHarmonicEnd m Ref cls (α - 2) j₀ - j₀) < 256 := by
  simpa using G.isEoptLocalMin_boundedLoad_shiftedBall_exclusion hpos hmulticast hmin
    a hinj hsurj Q_left hQl_opt Q_step hQ_opt c_step hc_nn hc_one hQ_cost hQl_end1 hQl_end3
    (L₀ := 128) (d := 2) (by omega) (by omega) (by norm_num) (by omega) hα4 hjL hjR
    E_low hLow_sub hLow_load hLow_cls

/-- Concrete single-shift specialization (`L₀ = 19`, `d = 1`, `3 ≤ α`, `39 ≤ n`): at every
`IsEoptLocalMin E_opt σ` state, any bounded-load (`≤ 19`) edge subset `E_low ⊆ pathEdgeFinset (σ i)`
of cost `≥ 256 ^ α` forces `0 < leftHarmonicStart (α - 1) j₀`, `rightHarmonicEnd (3 * n) (α - 1) j₀ < 3 * n`,
and two-wing shifted ball width `< 38`. -/
theorem isEoptLocalMin_load19_shifted1Ball_width_lt_38
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    {E_opt : Set (Sym2 V)} {σ : G.Profile} (hmin : G.IsEoptLocalMin E_opt σ)
    (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player → a x = a y → x = y)
    (hsurj : ∀ p : Player, ∃ k < Fintype.card Player, a k = p)
    (Q_left : G.graph.Walk r (G.src (a 0)))
    (hQl_opt : ∀ e ∈ Q_left.edges, e ∈ E_opt)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_opt : ∀ s < 3 * Fintype.card Player, ∀ e ∈ (Q_step s).edges, e ∈ E_opt)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < 3 * Fintype.card Player, 0 ≤ c_step s)
    (hc_one : ∀ s < 3 * Fintype.card Player, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < 3 * Fintype.card Player, G.walkEdgeCost (Q_step s) ≤ c_step s)
    (hQl_end1 : G.walkEdgeCost Q_left ≤ c_step (Fintype.card Player - 1))
    (hQl_end3 : G.walkEdgeCost Q_left ≤ c_step (3 * Fintype.card Player - 1))
    (hn39 : 39 ≤ Fintype.card Player)
    {α j₀ : ℕ} (hα3 : 3 ≤ α)
    (hjL : Fintype.card Player ≤ j₀) (hjR : j₀ < 2 * Fintype.card Player)
    (E_low : Finset (Sym2 V))
    (hLow_sub : E_low ⊆ G.pathEdgeFinset (σ (a (j₀ % Fintype.card Player))))
    (hLow_load : ∀ e ∈ E_low, G.edgeLoad σ e ≤ 19)
    (hLow_cls : (256 : ℝ) ^ α ≤ ∑ e ∈ E_low, G.cost e) :
    let n := Fintype.card Player
    let m := 3 * n
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
    0 < leftHarmonicStart Ref cls (α - 1) j₀ ∧
    rightHarmonicEnd m Ref cls (α - 1) j₀ < m ∧
    (j₀ - leftHarmonicStart Ref cls (α - 1) j₀) +
      (rightHarmonicEnd m Ref cls (α - 1) j₀ - j₀) < 38 := by
  simpa using G.isEoptLocalMin_boundedLoad_shiftedBall_exclusion hpos hmulticast hmin
    a hinj hsurj Q_left hQl_opt Q_step hQ_opt c_step hc_nn hc_one hQ_cost hQl_end1 hQl_end3
    (L₀ := 19) (d := 1) (by omega) (by omega) (by norm_num) (by omega) hα3 hjL hjR
    E_low hLow_sub hLow_load hLow_cls

end ShiftedBallBoundedLoadExclusion

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
