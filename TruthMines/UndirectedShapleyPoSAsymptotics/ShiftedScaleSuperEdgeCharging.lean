/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.ShiftedBallBoundedLoadExclusion

/-!
# Shifted-Scale Bounded-Width Multi-Scale Charging and Historical Bounded-Load Super-Edge Elimination

Connects `isEoptLocalMin_boundedLoad_shiftedBall_exclusion` (`ShiftedBallBoundedLoadExclusion`)
with `weighted_multiscale_harmonic_tour_charging_bound` (`WeightedTourAndResidualTrajectoryReduction`)
and `witness_same_class_close_superEdges_card_le_512` (`WitnessMultiplicityAndReduction`):

* **`shifted_ball_bounded_width_charging_bound`**:
  Whenever every item `w ∈ E_cand` of dyadic class `α w ≥ d + 2` (`c_w w < 256 ^ (α w + 1)`) has
  strictly interior shifted right harmonic endpoint `rightHarmonicEnd m Ref cls (α w - d) (idx w) < m`
  and bounded right-wing integer width `rightHarmonicEnd m Ref cls (α w - d) (idx w) - idx w < W_width`,
  with at most `B_idx` items of any single class sharing the same tour index `idx`, the total cost
  `∑ w ∈ E_cand, c_w w` is bounded unconditionally by
  `(W_width * B_idx * 256 ^ d) * multiScaleChargingConst * ∑ s ∈ Ref, c_ref s` (with zero `E_wrap`).
* **`historical_boundedLoad_witness_superEdges_cost_le`**:
  Across any family of historical `IsEoptLocalMin E_opt` profiles `σ_hist : ι → G.Profile`, every
  active-tree-close super-edge `w ∈ E_cand` of the final equilibrium `σ` (`256 ^ (d + 3) ≤ walkCost (W w)`)
  whose witness `wit w` traversed bounded-load (`≤ L₀`) edges of cost `≥ 256 ^ (α w - 1)` at *any*
  historical state `σ_hist s` (such as backward-caterpillar or portal-entry chain assembly) has zero
  wrap-around and total cost `≤ ((2 * L₀) * 512 * 256 ^ (d + 1) * multiScaleChargingConst) * ∑ s ∈ Ref, c_step s`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section ShiftedScaleSuperEdgeCharging

/-- Multi-scale harmonic tour charging at a shifted dyadic scale `α_sh w = α w - d` whenever every
shifted right harmonic interval has bounded integer width `< W_width` and per-index fiber
multiplicity `≤ B_idx`. -/
theorem shifted_ball_bounded_width_charging_bound
    {E : Type*} [DecidableEq E]
    (m : ℕ) (Ref : Finset ℕ) (c_ref : ℕ → ℝ) (cls : ℕ → ℕ)
    (href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_ref s)
    (E_cand : Finset E) (c_w : E → ℝ) (hc_nn : ∀ w ∈ E_cand, 0 ≤ c_w w)
    (α : E → ℕ) (idx : E → ℕ) (d W_width B_idx : ℕ)
    (hidx_le : ∀ w ∈ E_cand, idx w ≤ m)
    (hdα : ∀ w ∈ E_cand, d + 2 ≤ α w)
    (hc_upper : ∀ w ∈ E_cand, c_w w ≤ (256 : ℝ) ^ (α w + 1))
    (hfiber_le : ∀ (k pos : ℕ),
      (E_cand.filter fun w ↦ α w = k ∧ idx w = pos).card ≤ B_idx)
    (hno_wrap : ∀ w ∈ E_cand, rightHarmonicEnd m Ref cls (α w - d) (idx w) < m)
    (hwidth : ∀ w ∈ E_cand, rightHarmonicEnd m Ref cls (α w - d) (idx w) - idx w < W_width) :
    (∑ w ∈ E_cand, c_w w) ≤
      ((W_width : ℝ) * (B_idx : ℝ) * (256 : ℝ) ^ d) *
        multiScaleChargingConst * ∑ s ∈ Ref, c_ref s := by
  let α_sh : E → ℕ := fun w ↦ α w - d
  let W₀ : ℝ := (W_width : ℝ) * (B_idx : ℝ) * (256 : ℝ) ^ d
  have hW₀_nn : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  refine weighted_multiscale_harmonic_tour_charging_bound m Ref c_ref cls href_cls
    E_cand c_w hc_nn α_sh idx W₀ hW₀_nn hidx_le
    (fun w hw ↦ by dsimp only [α_sh]; have := hdα w hw; omega)
    hno_wrap ?_
  intro w₀ hw₀
  let Ball := E_cand.filter fun w ↦
    α_sh w = α_sh w₀ ∧ idx w₀ ≤ idx w ∧
    idx w ≤ rightHarmonicEnd m Ref cls (α_sh w₀) (idx w₀)
  have hα_eq_of_ball : ∀ w ∈ Ball, α w = α w₀ := by
    intro w hw
    rcases mem_filter.mp hw with ⟨hw_c, hsh_eq, _, _⟩
    have h1 := hdα w hw_c
    have h2 := hdα w₀ hw₀
    dsimp only [α_sh] at hsh_eq
    omega
  have hmaps : ∀ w ∈ Ball, idx w ∈ Ico (idx w₀) (idx w₀ + W_width) := by
    intro w hw
    rcases mem_filter.mp hw with ⟨_, _, hlo, hhi⟩
    have hw_lt := hwidth w₀ hw₀
    exact mem_Ico.mpr ⟨hlo, by dsimp only [α_sh] at hhi; omega⟩
  have hcard_Ball : Ball.card ≤ W_width * B_idx := by
    rw [card_eq_sum_card_fiberwise hmaps]
    calc (∑ pos ∈ Ico (idx w₀) (idx w₀ + W_width), (Ball.filter fun w ↦ idx w = pos).card)
        ≤ ∑ _pos ∈ Ico (idx w₀) (idx w₀ + W_width), B_idx := by
          refine sum_le_sum fun pos _ ↦ ?_
          have hsub : Ball.filter (fun w ↦ idx w = pos) ⊆
              E_cand.filter (fun w ↦ α w = α w₀ ∧ idx w = pos) := by
            intro w hw
            rcases mem_filter.mp hw with ⟨hw_b, hpos⟩
            exact mem_filter.mpr ⟨(mem_filter.mp hw_b).1, hα_eq_of_ball w hw_b, hpos⟩
          exact (card_le_card hsub).trans (hfiber_le (α w₀) pos)
      _ = W_width * B_idx := by
          rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul]
  have hpow_eq : (256 : ℝ) ^ (α w₀ + 1) = (256 : ℝ) ^ d * (256 : ℝ) ^ (α_sh w₀ + 1) := by
    have heq : α w₀ + 1 = d + (α_sh w₀ + 1) := by
      dsimp only [α_sh]; have := hdα w₀ hw₀; omega
    rw [heq, pow_add]
  calc (∑ w ∈ Ball, c_w w)
      ≤ ∑ _w ∈ Ball, (256 : ℝ) ^ (α w₀ + 1) := by
        refine sum_le_sum fun w hw ↦ ?_
        rw [← hα_eq_of_ball w hw]
        exact hc_upper w (mem_filter.mp hw).1
    _ = (Ball.card : ℝ) * (256 : ℝ) ^ (α w₀ + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((W_width * B_idx : ℕ) : ℝ) * ((256 : ℝ) ^ d * (256 : ℝ) ^ (α_sh w₀ + 1)) := by
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Ball) (by positivity)
    _ = W₀ * (256 : ℝ) ^ (α_sh w₀ + 1) := by dsimp only [W₀]; push_cast; ring

section HistoricalWitnessExclusion

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- **Historical Bounded-Load Witness Super-Edge Elimination**:
Across *any* family of historical `IsEoptLocalMin E_opt` profiles `σ_hist : ι → G.Profile`, every
active-tree-close super-edge `w ∈ E_cand` (`256 ^ (d + 3) ≤ walkCost (W w)`) of the final profile
`σ` whose witness `wit w` traversed bounded-load (`≤ L₀`) edges of cost `≥ 256 ^ (α w - 1)` at *any*
historical state `σ_hist s` (`81 * L₀ * (L₀ + 1) < 128 * 256 ^ d`, `2 * L₀ < n`) has zero
wrap-around and total cost across all dyadic scales bounded by
`((2 * L₀) * 512 * 256 ^ (d + 1)) * multiScaleChargingConst * ∑ s ∈ Ref, c_step s`. -/
theorem historical_boundedLoad_witness_superEdges_cost_le
    {ι : Type*}
    (hpos : ∀ e ∈ G.graph.edgeSet, 0 < G.cost e)
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_opt : Set (Sym2 V))
    (σ_hist : ι → G.Profile)
    (hmin_hist : ∀ s : ι, G.IsEoptLocalMin E_opt (σ_hist s))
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
    {L₀ d : ℕ} (hL0_pos : 1 ≤ L₀) (hd_pos : 1 ≤ d)
    (hgain : 81 * (L₀ : ℝ) * ((L₀ : ℝ) + 1) < 128 * (256 : ℝ) ^ d)
    (hn_gt : 2 * L₀ < Fintype.card Player)
    (σ : G.Profile)
    (B : Finset V) (parent : V → V) (W : ∀ u : V, G.graph.Walk u (parent u))
    (hW_path : ∀ u ∈ B, (W u).IsPath)
    (hW_disj : ∀ u₁ ∈ B, ∀ u₂ ∈ B, u₁ ≠ u₂ → Disjoint (W u₁).edges.toFinset (W u₂).edges.toFinset)
    (hW_factor : ∀ u ∈ B, ∀ (p : Player) (hui : u ∈ (σ p).1.support),
      ∃ hpi : parent u ∈ (σ p).1.support,
        (σ p).1.dropUntil u hui = (W u).append ((σ p).1.dropUntil (parent u) hpi))
    (hW_int : ∀ u ∈ B, ∀ v ∈ (W u).support, v = u ∨ v = parent u ∨ v ∉ B)
    (E_cand : Finset V) (hE_sub : E_cand ⊆ B)
    (hE_scale : ∀ w ∈ E_cand, (256 : ℝ) ^ (d + 3) ≤ G.walkCost (W w))
    (wit : V → Player)
    (hwit_close : ∀ w ∈ E_cand, ∃ hw : w ∈ (σ (wit w)).1.support,
      G.walkCost (((σ (wit w)).1).takeUntil w hw) ≤ 2 * G.walkCost (W w))
    (pos_mid : Player → ℕ)
    (hpos_bounds : ∀ p : Player,
      Fintype.card Player ≤ pos_mid p ∧ pos_mid p < 2 * Fintype.card Player ∧
      a (pos_mid p % Fintype.card Player) = p)
    (hhist_low : ∀ w ∈ E_cand,
      let α_w := dyadicClass256 (G.walkCost (W w))
      ∃ (s : ι) (E_low : Finset (Sym2 V)),
        E_low ⊆ G.pathEdgeFinset (σ_hist s (wit w)) ∧
        (∀ e ∈ E_low, G.edgeLoad (σ_hist s) e ≤ L₀) ∧
        (256 : ℝ) ^ (α_w - 1) ≤ ∑ e ∈ E_low, G.cost e) :
    let m := 3 * Fintype.card Player
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    (∑ w ∈ E_cand, G.walkCost (W w)) ≤
      (((2 * L₀ : ℕ) : ℝ) * 512 * (256 : ℝ) ^ (d + 1)) *
        multiScaleChargingConst * ∑ s ∈ Ref, c_step s := by
  intro m Ref
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let α : V → ℕ := fun w ↦ dyadicClass256 (G.walkCost (W w))
  let idx : V → ℕ := fun w ↦ pos_mid (wit w)
  have href_cls : ∀ s ∈ Ref, (256 : ℝ) ^ (cls s) ≤ c_step s := by
    intro s hs
    rcases mem_filter.mp hs with ⟨hr, hps⟩
    exact (dyadicClass256_spec (hc_one s (mem_range.mp hr) hps)).1
  have hpos_inj : ∀ ⦃p₁ p₂ : Player⦄, pos_mid p₁ = pos_mid p₂ → p₁ = p₂ := by
    intro p₁ p₂ heq
    rw [← (hpos_bounds p₁).2.2, ← (hpos_bounds p₂).2.2, heq]
  have hd3_α : ∀ w ∈ E_cand, (d + 1) + 2 ≤ α w := by
    intro w hw
    have hge := hE_scale w hw
    have hone : 1 ≤ G.walkCost (W w) :=
      le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 256)) hge
    have hlt := (dyadicClass256_spec hone).2
    change G.walkCost (W w) < (256 : ℝ) ^ (α w + 1) at hlt
    by_contra hnot
    have hpow_le : (256 : ℝ) ^ (α w + 1) ≤ (256 : ℝ) ^ (d + 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hc_upper : ∀ w ∈ E_cand, G.walkCost (W w) ≤ (256 : ℝ) ^ (α w + 1) := by
    intro w hw
    have hone : 1 ≤ G.walkCost (W w) :=
      le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 256)) (hE_scale w hw)
    exact le_of_lt (dyadicClass256_spec hone).2
  have hfiber_512 : ∀ (k pos : ℕ),
      (E_cand.filter fun w ↦ α w = k ∧ idx w = pos).card ≤ 512 := by
    intro k pos
    let F := E_cand.filter fun w ↦ α w = k ∧ idx w = pos
    change F.card ≤ 512
    by_cases hne : F.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      let p₀ := wit w₀
      have hpos₀ : pos_mid p₀ = pos := (mem_filter.mp hw₀).2.2
      have hwit_eq : ∀ w ∈ F, wit w = p₀ := fun w hw ↦
        hpos_inj ((mem_filter.mp hw).2.2.trans hpos₀.symm)
      have hF_vis : ∀ w ∈ F, w ∈ (σ p₀).1.support := by
        intro w hw
        rw [← hwit_eq w hw]
        exact (hwit_close w (mem_filter.mp hw).1).choose
      refine witness_same_class_close_superEdges_card_le_512 G B parent W hW_path hW_disj hW_int
        σ p₀ k (fun u hu ↦ hW_factor u hu p₀) F ((filter_subset _ _).trans hE_sub) hF_vis ?_ ?_
      · intro w hw
        have hw_c : w ∈ E_cand := (mem_filter.mp hw).1
        have heq_p : wit w = p₀ := hwit_eq w hw
        obtain ⟨hw_sup, hcl⟩ := hwit_close w hw_c
        have htr :
            ∀ (p' : Player), p' = wit w → ∀ (hw' : w ∈ (σ p').1.support),
              G.walkCost (((σ p').1).takeUntil w hw') ≤ 2 * G.walkCost (W w) := by
          rintro _ rfl _; exact hcl
        exact htr p₀ heq_p.symm (hF_vis w hw)
      · intro w hw
        rcases mem_filter.mp hw with ⟨hw_c, hk_eq, _⟩
        have hone : 1 ≤ G.walkCost (W w) :=
          le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 256)) (hE_scale w hw_c)
        have hsp := dyadicClass256_spec hone
        change (256 : ℝ) ^ (α w) ≤ G.walkCost (W w) ∧ G.walkCost (W w) < (256 : ℝ) ^ (α w + 1) at hsp
        rwa [hk_eq] at hsp
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp
  have hexcl : ∀ w ∈ E_cand,
      rightHarmonicEnd m Ref cls (α w - (d + 1)) (idx w) < m ∧
      rightHarmonicEnd m Ref cls (α w - (d + 1)) (idx w) - idx w < 2 * L₀ := by
    intro w hw
    obtain ⟨s, E_low, hsub_s, hload_s, hcls_s⟩ := hhist_low w hw
    have hbds := hpos_bounds (wit w)
    have hsub_a : E_low ⊆ G.pathEdgeFinset (σ_hist s (a (idx w % Fintype.card Player))) := by
      dsimp only [idx]; rwa [hbds.2.2]
    have hdα1 : d + 2 ≤ α w - 1 := by have := hd3_α w hw; omega
    have h1 := G.isEoptLocalMin_boundedLoad_shiftedBall_exclusion hpos hmulticast (hmin_hist s)
      a hinj hsurj Q_left hQl_opt Q_step hQ_opt c_step hc_nn hc_one hQ_cost hQl_end1 hQl_end3
      hL0_pos hd_pos hgain hn_gt hdα1 hbds.1 hbds.2.1 E_low hsub_a hload_s hcls_s
    have h2 :
        (idx w - leftHarmonicStart Ref cls ((α w - 1) - d) (idx w)) +
          (rightHarmonicEnd m Ref cls ((α w - 1) - d) (idx w) - idx w) < 2 * L₀ := h1.2.2
    have h3 : rightHarmonicEnd m Ref cls ((α w - 1) - d) (idx w) < m := h1.2.1
    have hsh_eq : (α w - 1) - d = α w - (d + 1) := by omega
    rw [hsh_eq] at h2 h3
    exact ⟨h3, by omega⟩
  exact shifted_ball_bounded_width_charging_bound m Ref c_step cls href_cls
    E_cand (fun w ↦ G.walkCost (W w)) (fun w _ ↦ G.walkCost_nonneg _)
    α idx (d + 1) (2 * L₀) 512
    (fun w _ ↦ by dsimp only [idx, m]; have := (hpos_bounds (wit w)).2.1; omega)
    hd3_α hc_upper hfiber_512
    (fun w hw ↦ (hexcl w hw).1) (fun w hw ↦ (hexcl w hw).2)

end HistoricalWitnessExclusion

end ShiftedScaleSuperEdgeCharging

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
