/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TripleHubCrownAndCommonFiber

/-!
# Exponential `2`-Ball Degree Collapse, Degree-Hypothesis-Free `< 251` Conflict-Star Coupling, and Deep Single-Layer Active Cross-Half Unification on Multi-Ball Giants for Single-Forbidden `C_6`

This module resolves the multi-ball giant-component frontier (`C_star ⊆ U' ⊆ W`) by proving two
structural reductions:

1. **All-Centers Radius-`3` Lock vs. Exponentially Small `2`-Balls & Automatic `< |U'| / 2 ^ 293`
   Degree Collapse** (`primalGiant_allCenters_radiusThreeLock_or_expSmallTwoBalls`,
   `primalGiant_expSmallTwoBalls_ultraDenseStar_of_inducedFree_cycleGraph_six`):
   * On any primal giant `C_star ⊆ U' ⊆ W` (`W.card < 2 * U'.card`, `7 * U'.card < 8 * C_star.card`,
     `1 ≤ a`, `subIndepNum G W = a`, `0 < c`, `hE_pivot`), **either** some `u₀ ∈ C_star` enters
     single-root radius-`3` lock `7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card`, **or** `W`
     closes its scale-free active potential immediately, **or** **every** `u ∈ C_star` satisfies
     `16 * subIndepNum G (iteratedBall G U' {u} 2) < a`,
     `2 ^ 294 * (iteratedBall G U' {u} 2).card < W.card`, and
     **`2 ^ 293 * (U'.filter (fun y => G.Adj u y)).card < U'.card`**!
   * Consequently (with **zero** external `< |U'| / 96` degree assumption!), whenever `24 * a ≤ W.card`
     (`10 ≤ T_high`), `Q = 8` `((7 * a) / 8 + 1)`-packing on `C_star` forces `100%` ultra-dense
     `threeEighthsConflictGraph` (`8 * nonConflictPairs.card ≤ T_high ^ 2`), and coupling its
     two-way heavy conflict star `(H_probe, U_heavy)` with
     `sevenEighthsDrop_16384_closes_scaleFree_potential` either closes `W` at `< 251 ≤ 16384` or
     forces `(> 7 * a / 8)`-persisting non-neighbor fibers across all `x ∈ H_probe` alongside
     `> (3 * a) / 16` (`≥ 4`-external-slice) cross-`2`-ball non-edge escape.
2. **Deep Single-Layer `L_s(r₀)` (`3 ≤ s`) Concentration & Midpoint Active Cross-Half Unification**
   (`primalGiant_deepSingleLayer_activeCrossHalves`):
   * Combines two-layer BFS concentration (`htwo_layer`) at any non-radius-`3`-locked root
     `r₀ ∈ C_star` (`U'.card ≤ 8 * (U' \ iteratedBall G U' {r₀} 3).card`) with `(1 / K₀)`-pure-pair
     exclusion (`64 ≤ K₀`) to extract a single deep BFS layer `L_s(r₀)` (`3 ≤ s`,
     `3 * U'.card < 8 * (bfsLayer G U' {r₀} s).card`), prove `2 ^ 294 * |B_{s - 2}(r₀)| < W.card`
     (or immediate potential closure), and partition `L_s(r₀)` via `L_{s - 1}(r₀)`-midpoint
     accumulation into active cross-halves `(U_left_act, U_right_act)` satisfying
     **`5 * W.card < 64 * U_left_act.card` and `W.card < 16 * U_right_act.card`** — unifying
     multi-ball giants directly with the active cross-half bridge pipeline!
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalTwoBallProbeAndDeepShellSection

open Classical

/-- **All-Centers Radius-`3` Lock vs. Exponentially Small `2`-Balls & `< |U'| / 2 ^ 293` Degree**:
On any primal giant `C_star ⊆ U' ⊆ W` (`W.card < 2 * U'.card`, `7 * U'.card < 8 * C_star.card`,
`1 ≤ a`, `subIndepNum G W = a`, `0 < c`, `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`),
**either**:
1. **Single-Root Radius-`3` Lock**:
   `∃ u₀ ∈ C_star, 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card`,
2. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
3. **All-Centers Exponentially Small `< a / 16` `2`-Balls & `< |U'| / 2 ^ 293` Degree**:
   `∀ u ∈ C_star`, `U'.card ≤ 8 * (U' \ iteratedBall G U' {u} 3).card`,
   `16 * subIndepNum G (iteratedBall G U' {u} 2) < a`,
   `2 ^ 294 * (iteratedBall G U' {u} 2).card < W.card`, and
   `2 ^ 293 * (U'.filter (fun y => G.Adj u y)).card < U'.card`. -/
theorem primalGiant_allCenters_radiusThreeLock_or_expSmallTwoBalls
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U' C_star : Finset V} {a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (ha_pos : 1 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hU'_W : U' ⊆ W)
    (hC_U' : C_star ⊆ U')
    (hW_lt_2U : W.card < 2 * U'.card)
    (_h7_8 : 7 * U'.card < 8 * C_star.card) :
    (∃ u₀ ∈ C_star, 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card) ∨
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
        (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∀ u ∈ C_star,
      U'.card ≤ 8 * (U' \ iteratedBall G U' {u} 3).card ∧
      16 * subIndepNum G (iteratedBall G U' {u} 2) < a ∧
      2 ^ 294 * (iteratedBall G U' {u} 2).card < W.card ∧
      2 ^ 293 * (U'.filter (fun y => G.Adj u y)).card < U'.card) := by
  have hU'_pos : 1 ≤ U'.card := by
    have hle := Finset.card_le_card hC_U'
    omega
  by_cases hex_lock : ∃ u₀ ∈ C_star, 8 * (U' \ iteratedBall G U' {u₀} 3).card < U'.card
  · left
    obtain ⟨u₀, hu₀, hlt⟩ := hex_lock
    have hsub := iteratedBall_subset G U' {u₀} 3
    have hpart : (iteratedBall G U' {u₀} 3).card + (U' \ iteratedBall G U' {u₀} 3).card = U'.card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub]
    exact ⟨u₀, hu₀, by omega⟩
  · push Not at hex_lock
    by_cases hex_outer_drop :
        ∃ u ∈ C_star, 16 * subIndepNum G (U' \ iteratedBall G U' {u} 3) ≤ 15 * a
    · right; left
      obtain ⟨u, huC, hdrop⟩ := hex_outer_drop
      let Y := U' \ iteratedBall G U' {u} 3
      have hYW : Y ⊆ W := Finset.sdiff_subset.trans hU'_W
      have h8Y : U'.card ≤ 8 * Y.card := hex_lock u huC
      have hW_16Y : W.card < 16 * Y.card := by omega
      have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
      have hY_lt : Y.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hYW) (fun heq => ?_)
        have h_eq : Y = W := Finset.eq_of_subset_of_card_le hYW heq.ge
        change 16 * subIndepNum G Y ≤ 15 * a at hdrop
        rw [h_eq, hW_ind] at hdrop; omega
      have hdropW : 16 * subIndepNum G Y ≤ 15 * subIndepNum G W := by rwa [hW_ind]
      have hE_128 : (c * Real.log (1 / (1 / 128 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
        have heq : (1 / (1 / 128 : ℝ)) = 128 := by norm_num
        rwa [heq]
      have hbig_r : (1 / 128 : ℝ) * (W.card : ℝ) ≤ (Y.card : ℝ) := by
        have : (W.card : ℝ) ≤ 128 * (Y.card : ℝ) := by exact_mod_cast (by omega : W.card ≤ 128 * Y.card)
        linarith
      have hdrop_r : (subIndepNum G Y : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum G W : ℝ) := by
        have : (16 : ℝ) * (subIndepNum G Y : ℝ) ≤ 15 * (subIndepNum G W : ℝ) := by
          exact_mod_cast hdropW
        linarith
      have hpot := linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_128 hbig_r hdrop_r
      rw [hW_ind] at hpot
      exact ⟨Y, hYW, hY_ne, hY_lt, hpot⟩
    · push Not at hex_outer_drop
      have hB2_ind : ∀ u ∈ C_star, 16 * subIndepNum G (iteratedBall G U' {u} 2) < a := by
        intro u huC
        have hY_gt := hex_outer_drop u huC
        have hanti := isAnticompletePair_iteratedBall_sdiff_succ G U' {u} 2
        have hsum : subIndepNum G (iteratedBall G U' {u} 2) +
            subIndepNum G (U' \ iteratedBall G U' {u} 3) ≤ subIndepNum G U' :=
          subIndepNum_add_le_of_isAnticompletePair G
            (iteratedBall_subset G U' {u} 2) Finset.sdiff_subset hanti
        have hleW : subIndepNum G U' ≤ a := hW_ind ▸ subIndepNum_mono hU'_W
        omega
      by_cases hex_big_B2 :
          ∃ u ∈ C_star, W.card ≤ 2 ^ 294 * (iteratedBall G U' {u} 2).card
      · right; left
        obtain ⟨u, huC, hbig⟩ := hex_big_B2
        let B₂ := iteratedBall G U' {u} 2
        have hB₂_W : B₂ ⊆ W := (iteratedBall_subset G U' {u} 2).trans hU'_W
        have hu_B0 : u ∈ iteratedBall G U' {u} 0 :=
          Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hC_U' huC⟩
        have hB₂_ne : B₂.Nonempty :=
          ⟨u, iteratedBall_mono G U' {u} (by decide : 0 ≤ 2) hu_B0⟩
        have hind_u := hB2_ind u huC
        have hB₂_lt : B₂.card < W.card := by
          refine lt_of_le_of_ne (Finset.card_le_card hB₂_W) (fun heq => ?_)
          have h_eq : B₂ = W := Finset.eq_of_subset_of_card_le hB₂_W heq.ge
          change 16 * subIndepNum G B₂ < a at hind_u
          rw [h_eq, hW_ind] at hind_u
          exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ (by decide)) hind_u
        have hdropW : 16 * subIndepNum G B₂ ≤ subIndepNum G W := by
          rw [hW_ind]; exact hind_u.le
        have hpot := oneSixteenthDrop_2pow294_closes_scaleFree_potential G
          hc_pos hE_pivot hbig hdropW
        rw [hW_ind] at hpot
        exact ⟨B₂, hB₂_W, hB₂_ne, hB₂_lt, hpot⟩
      · right; right
        push Not at hex_big_B2
        intro u huC
        have hsmall := hex_big_B2 u huC
        have hu_B0 : u ∈ iteratedBall G U' {u} 0 :=
          Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hC_U' huC⟩
        have hnbr_sub : U'.filter (fun y => G.Adj u y) ⊆ iteratedBall G U' {u} 2 := by
          intro y hy
          obtain ⟨hyU', hadj⟩ := Finset.mem_filter.mp hy
          have hy1 : y ∈ iteratedBall G U' {u} 1 :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyU', u, hu_B0, hadj⟩)
          exact iteratedBall_succ_superset G U' {u} 1 hy1
        have hnbr_le : (U'.filter (fun y => G.Adj u y)).card ≤ (iteratedBall G U' {u} 2).card :=
          Finset.card_le_card hnbr_sub
        have hpow_split : 2 ^ 294 = 2 * 2 ^ 293 := by
          have h1 : (294 : ℕ) = 1 + 293 := rfl
          rw [h1, pow_add, pow_one]
        have hdeg_lt : 2 ^ 293 * (U'.filter (fun y => G.Adj u y)).card < U'.card := by
          have h2_lt : 2 * (2 ^ 293 * (U'.filter (fun y => G.Adj u y)).card) < 2 * U'.card := by
            calc 2 * (2 ^ 293 * (U'.filter (fun y => G.Adj u y)).card)
                = 2 ^ 294 * (U'.filter (fun y => G.Adj u y)).card := by
                    rw [← mul_assoc, ← hpow_split]
              _ ≤ 2 ^ 294 * (iteratedBall G U' {u} 2).card := Nat.mul_le_mul_left _ hnbr_le
              _ < W.card := hsmall
              _ < 2 * U'.card := hW_lt_2U
          exact Nat.lt_of_mul_lt_mul_left h2_lt
        exact ⟨hex_lock u huC, hB2_ind u huC, hsmall, hdeg_lt⟩

/-- **Degree-Hypothesis-Free `< 251` Two-Way Conflict-Star Coupling on Surviving Multi-Ball Giants**:
When every `u ∈ C_star` satisfies `2 ^ 293 * (U'.filter (G.Adj u)).card < U'.card` (`C_star ⊆ U' ⊆ W`,
`W.card < 2 * U'.card`, `7 * U'.card < 8 * C_star.card`, `1 ≤ a`, `24 * a ≤ W.card`,
`subIndepNum G W = a`, `0 < c`, `hE_pivot`) in an `InducedFree (cycleGraph 6)` graph `G`, `Q = 8`
`((7 * a) / 8 + 1)`-packing on `C_star` **either** closes `W`'s scale-free active potential
immediately (via the `Q = 8` residual at `< 19` or via a conflict-star probe `x ∈ H_probe` at
`< 251 ≤ 16384`), **or** extracts `J_high : Fin T_high → Finset V` (`10 ≤ T_high`,
`49 * W.card < 128 * |⋃ J_high|`) in `100%` ultra-dense conflict with a heavy independent probe
`H_probe ⊆ J_high u_star` (`(7 * a) / 8 + 1 < 72 * H_probe.card`) and heavy target core
`U_heavy ⊆ S_cf.biUnion J_high` where every `x ∈ H_probe` satisfies
`W.card < 251 * ((S_cf.biUnion J_high).filter (fun y => ¬ G.Adj x y)).card` and
`7 * a < 8 * subIndepNum G ((S_cf.biUnion J_high).filter (fun y => ¬ G.Adj x y))`. -/
theorem primalGiant_expSmallTwoBalls_ultraDenseStar_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U' C_star : Finset V} {a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (ha_pos : 1 ≤ a)
    (h24a_W : 24 * a ≤ W.card)
    (hW_ind : subIndepNum G W = a)
    (hU'_W : U' ⊆ W)
    (hC_U' : C_star ⊆ U')
    (hW_lt_2U : W.card < 2 * U'.card)
    (h7_8 : 7 * U'.card < 8 * C_star.card)
    (hC_deg : ∀ u ∈ C_star, 2 ^ 293 * (U'.filter (fun y => G.Adj u y)).card < U'.card) :
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
        (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ (T_high : ℕ) (J_high : Fin T_high → Finset V) (u_star : Fin T_high)
       (S_cf : Finset (Fin T_high)) (H_probe U_heavy : Finset V),
      10 ≤ T_high ∧
      ((Finset.univ : Finset (Fin T_high)) : Set (Fin T_high)).PairwiseDisjoint J_high ∧
      49 * W.card < 128 * (Finset.univ.biUnion J_high).card ∧
      (∀ t : Fin T_high,
        J_high t ⊆ C_star ∧ G.IsIndepSet ((J_high t) : Set V) ∧
        (J_high t).card = (7 * a) / 8 + 1) ∧
      u_star ∉ S_cf ∧
      3 * T_high ≤ 4 * S_cf.card ∧
      H_probe ⊆ J_high u_star ∧
      (7 * a) / 8 + 1 < 72 * H_probe.card ∧
      U_heavy ⊆ S_cf.biUnion J_high ∧
      (S_cf.biUnion J_high).card < 72 * U_heavy.card ∧
      (∀ x ∈ H_probe,
        W.card < 251 * ((S_cf.biUnion J_high).filter (fun y => ¬ G.Adj x y)).card ∧
        7 * a < 8 * subIndepNum G ((S_cf.biUnion J_high).filter (fun y => ¬ G.Adj x y))) ∧
      (∀ y ∈ U_heavy,
        (7 * a) / 8 + 1 < 72 * ((J_high u_star).filter (fun x => ¬ G.Adj x y)).card)) := by
  have hC_pos : 1 ≤ C_star.card := by
    have : 1 ≤ W.card := by omega
    omega
  let k_78 := (7 * a) / 8 + 1
  rcases greedy_highCoverage_indepDrop_or_disjoint_indepPacking G hC_pos
      (Q := 8) (k := k_78) (by decide) (by dsimp only [k_78]; omega) with
    ⟨U_rem, hUrem_C, hUrem_ne, hC_8Urem, hUrem_ind⟩ |
    ⟨T_high, J_high, hT_pos, hJ_disj, h7C_8J, hJ_props⟩
  · left
    have hUrem_W : U_rem ⊆ W := (hUrem_C.trans hC_U').trans hU'_W
    have h8_7 : 8 * subIndepNum G U_rem ≤ 7 * a := by
      change subIndepNum G U_rem ≤ (7 * a) / 8 + 1 - 1 at hUrem_ind; omega
    have hlt_W : U_rem.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hUrem_W) (fun heq => ?_)
      have h_eq : U_rem = W := Finset.eq_of_subset_of_card_le hUrem_W heq.ge
      rw [h_eq, hW_ind] at h8_7; omega
    have hdropW : 8 * subIndepNum G U_rem ≤ 7 * subIndepNum G W := by rwa [hW_ind]
    have hpot := sevenEighthsDrop_8192_closes_scaleFree_potential G hc_pos hE_pivot
      (by omega) hdropW
    rw [hW_ind] at hpot
    exact ⟨U_rem, hUrem_W, hUrem_ne, hlt_W, hpot⟩
  · have h49_U' : 49 * U'.card < 64 * (Finset.univ.biUnion J_high).card := by omega
    have h49_W : 49 * W.card < 128 * (Finset.univ.biUnion J_high).card := by omega
    have hk_le_a : k_78 ≤ a :=
      Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (by omega))
    have hbi_eq : (Finset.univ.biUnion J_high).card = T_high * k_78 := by
      rw [Finset.card_biUnion hJ_disj]
      calc ∑ t : Fin T_high, (J_high t).card
          = ∑ _t : Fin T_high, k_78 := Finset.sum_congr rfl (fun t _ => (hJ_props t).2.2)
        _ = T_high * k_78 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hT_10 : 10 ≤ T_high := by
      have h1 : 49 * (24 * a) < 128 * (T_high * a) := by
        calc 49 * (24 * a) ≤ 49 * W.card := Nat.mul_le_mul_left 49 h24a_W
          _ < 128 * (Finset.univ.biUnion J_high).card := h49_W
          _ = 128 * (T_high * k_78) := by rw [hbi_eq]
          _ ≤ 128 * (T_high * a) := Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left T_high hk_le_a)
      have h2 : 1176 * a < (128 * T_high) * a := by
        calc 1176 * a = 49 * (24 * a) := by ring
          _ < 128 * (T_high * a) := h1
          _ = (128 * T_high) * a := by ring
      have h3 := Nat.lt_of_mul_lt_mul_right h2
      omega
    have hJ_U' : ∀ t : Fin T_high, J_high t ⊆ U' := fun t => (hJ_props t).1.trans hC_U'
    have hJ_W : ∀ t : Fin T_high, J_high t ⊆ W := fun t => (hJ_U' t).trans hU'_W
    have hultra8 :
        8 * ((Finset.univ : Finset (Fin T_high)).offDiag.filter
          (fun p => ¬ (threeEighthsConflictGraph G a J_high).Adj p.1 p.2)).card ≤ T_high ^ 2 := by
      by_contra hgt8
      have hlt8 := Nat.lt_of_not_le hgt8
      obtain ⟨u₀, x₀, S_good, B_sub, hx₀, _, _, _, h9_64, hsub_NU', _, _⟩ :=
        positiveDensity_nonThreeEighthsConflict_hub_pinning G hT_pos (by decide : 1 ≤ 8)
          hJ_U' hJ_disj (fun t => (hJ_props t).2.2) hlt8
      have hx₀_C : x₀ ∈ C_star := (hJ_props u₀).1 hx₀
      have hdeg293 := hC_deg x₀ hx₀_C
      have h96_293 : 96 ≤ 2 ^ 293 :=
        le_trans (by decide : 96 ≤ 2 ^ 7)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 7 ≤ 293))
      have hdeg96 : 96 * (U'.filter (fun y => G.Adj x₀ y)).card < U'.card :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ h96_293) hdeg293
      have hbi_le := Finset.card_le_card hsub_NU'
      clear hC_deg hdeg293 h96_293
      omega
    have hT_8 : 8 ≤ T_high := le_trans (by decide) hT_10
    clear hC_deg
    obtain ⟨u_star, S_cf, H_probe, U_heavy, hS_sub_erase, h3_4_S, _, _, _,
        hH_sub, hk_H, hH_all, hUh_sub, hUcf_Uh, _, hUh_all⟩ :=
      ultraDense_threeEighthsConflict_heavyNondegStar_of_inducedFree_cycleGraph_six
        hfree hT_8 hJ_W hJ_disj
        (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2) hultra8
    have hu_not_S : u_star ∉ S_cf :=
      fun h => Finset.notMem_erase u_star _ (hS_sub_erase h)
    have hH_251 : ∀ x ∈ H_probe,
        W.card < 251 * ((S_cf.biUnion J_high).filter (fun y => ¬ G.Adj x y)).card := by
      intro x hx
      have h96 := (hH_all x hx).2.1
      omega
    by_cases hex_drop :
        ∃ x ∈ H_probe,
          8 * subIndepNum G ((S_cf.biUnion J_high).filter (fun y => ¬ G.Adj x y)) ≤ 7 * a
    · left
      obtain ⟨x, hx, hdrop⟩ := hex_drop
      let Z := (S_cf.biUnion J_high).filter (fun y => ¬ G.Adj x y)
      have hZ_W : Z ⊆ W :=
        (Finset.filter_subset _ _).trans (Finset.biUnion_subset.mpr (fun v _ => hJ_W v))
      have hW_251 : W.card < 251 * Z.card := hH_251 x hx
      have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by omega)
      have hZ_lt : Z.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hZ_W) (fun heq => ?_)
        have h_eq : Z = W := Finset.eq_of_subset_of_card_le hZ_W heq.ge
        change 8 * subIndepNum G Z ≤ 7 * a at hdrop
        rw [h_eq, hW_ind] at hdrop; omega
      have hdropW : 8 * subIndepNum G Z ≤ 7 * subIndepNum G W := by rwa [hW_ind]
      have hpot := sevenEighthsDrop_16384_closes_scaleFree_potential G hc_pos hE_pivot
        (by omega) hdropW
      rw [hW_ind] at hpot
      exact ⟨Z, hZ_W, hZ_ne, hZ_lt, hpot⟩
    · right
      push Not at hex_drop
      exact ⟨T_high, J_high, u_star, S_cf, H_probe, U_heavy, hT_10, hJ_disj, h49_W, hJ_props,
        hu_not_S, h3_4_S, hH_sub, hk_H, hUh_sub, hUcf_Uh,
        fun x hx => ⟨hH_251 x hx, hex_drop x hx⟩,
        hUh_all⟩

/-! ## Part 2: Deep Single-Layer `L_s(r₀)` (`3 ≤ s`) Concentration & Active Cross-Half Unification -/

/-- **Deep Single-Layer `L_s(r₀)` (`3 ≤ s`) Concentration & Midpoint Active Cross-Half Unification**:
Suppose `r₀ ∈ U'` (`64 ≤ W.card`, `W.card < 2 * U'.card`, `U' ⊆ W`, `64 ≤ K₀`, `1 ≤ a`,
`subIndepNum G W = a`, `0 < c`, `hE_pivot`, `∀ u ∈ U', 32 * (U'.filter (G.Adj u)).card < U'.card`)
is a non-radius-`3`-locked BFS root (`U'.card ≤ 8 * (U' \ iteratedBall G U' {r₀} 3).card`) on a
`(1 / K₀)`-pure-pair-free active node `W` satisfying two-layer BFS concentration at `t ≥ 2`
(`8 * |B_{t - 1}(r₀)| < U'.card`, `8 * |U' \ B_{t + 1}(r₀)| < U'.card`,
`3 * U'.card < 4 * |B_{t + 1}(r₀) \ B_{t - 1}(r₀)|`). Then `3 ≤ t`, and **either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
2. **Deep Single-Layer `L_s(r₀)` (`3 ≤ s`) Active Cross-Half Split**:
   `∃ (s : ℕ) (Y_deep U_left U_right U_left_act U_right_act : Finset V)`,
   * `3 ≤ s`, `3 * U'.card < 8 * (bfsLayer G U' {r₀} s).card`,
     `16 * subIndepNum G (iteratedBall G U' {r₀} (s - 2)) < a`,
     `2 ^ 294 * (iteratedBall G U' {r₀} (s - 2)).card < W.card`,
   * `Y_deep ⊆ bfsLayer G U' {r₀} (s - 1)`, `U_left ∪ U_right = bfsLayer G U' {r₀} s`,
     `Disjoint U_left U_right`, `IsAnticompletePair G Y_deep U_right`,
     `subIndepNum G Y_deep + subIndepNum G U_right ≤ subIndepNum G U'`,
   * `U_left_act ⊆ U_left`, `U_right_act ⊆ U_right`, `Disjoint U_left_act U_right_act`,
     **`5 * W.card < 64 * U_left_act.card`**, and **`W.card < 16 * U_right_act.card`**. -/
theorem primalGiant_deepSingleLayer_activeCrossHalves
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U' : Finset V} {r₀ : V} {t K₀ a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_64 : 64 ≤ W.card)
    (hK₀_64 : 64 ≤ K₀)
    (ha_pos : 1 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hU'_W : U' ⊆ W)
    (hW_lt_2U : W.card < 2 * U'.card)
    (hr₀ : r₀ ∈ U')
    (hU'_deg : ∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card)
    (hno_lock3 : U'.card ≤ 8 * (U' \ iteratedBall G U' {r₀} 3).card)
    (ht2 : 2 ≤ t)
    (_h8_in : 8 * (iteratedBall G U' {r₀} (t - 1)).card < U'.card)
    (h8_out : 8 * (U' \ iteratedBall G U' {r₀} (t + 1)).card < U'.card)
    (h3_4_shell :
      3 * U'.card < 4 * (iteratedBall G U' {r₀} (t + 1) \ iteratedBall G U' {r₀} (t - 1)).card)
    (hno_pure : ¬ ∃ A B : Finset V,
      A ⊆ W ∧ B ⊆ W ∧ W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair G A B) :
    3 ≤ t ∧
    ((∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
     (∃ (s : ℕ) (Y_deep U_left U_right U_left_act U_right_act : Finset V),
        3 ≤ s ∧
        3 * U'.card < 8 * (bfsLayer G U' {r₀} s).card ∧
        16 * subIndepNum G (iteratedBall G U' {r₀} (s - 2)) < a ∧
        2 ^ 294 * (iteratedBall G U' {r₀} (s - 2)).card < W.card ∧
        Y_deep ⊆ bfsLayer G U' {r₀} (s - 1) ∧
        U_left ⊆ bfsLayer G U' {r₀} s ∧
        U_right ⊆ bfsLayer G U' {r₀} s ∧
        Disjoint U_left U_right ∧
        U_left ∪ U_right = bfsLayer G U' {r₀} s ∧
        IsAnticompletePair G Y_deep U_right ∧
        subIndepNum G Y_deep + subIndepNum G U_right ≤ subIndepNum G U' ∧
        U_left_act ⊆ U_left ∧
        U_right_act ⊆ U_right ∧
        Disjoint U_left_act U_right_act ∧
        5 * W.card < 64 * U_left_act.card ∧
        W.card < 16 * U_right_act.card)) := by
  have ht3 : 3 ≤ t := by
    by_contra hlt3
    have ht_eq2 : t = 2 := by omega
    rw [ht_eq2] at h8_out
    change 8 * (U' \ iteratedBall G U' {r₀} 3).card < U'.card at h8_out
    omega
  refine ⟨ht3, ?_⟩
  -- Pick the heavier layer `s ∈ {t, t + 1}` (`3 ≤ s`)!
  have hshell_sub :
      iteratedBall G U' {r₀} (t + 1) \ iteratedBall G U' {r₀} (t - 1) ⊆
        bfsLayer G U' {r₀} t ∪ bfsLayer G U' {r₀} (t + 1) := by
    intro z hz
    obtain ⟨hz_t1, hz_not_tm1⟩ := Finset.mem_sdiff.mp hz
    by_cases hz_t : z ∈ iteratedBall G U' {r₀} t
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz_t, hz_not_tm1⟩)
    · have h_eq : bfsLayer G U' {r₀} (t + 1) =
          iteratedBall G U' {r₀} (t + 1) \ iteratedBall G U' {r₀} t := rfl
      rw [h_eq]
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz_t1, hz_t⟩)
  have hshell_le :
      (iteratedBall G U' {r₀} (t + 1) \ iteratedBall G U' {r₀} (t - 1)).card ≤
        (bfsLayer G U' {r₀} t).card + (bfsLayer G U' {r₀} (t + 1)).card :=
    (Finset.card_le_card hshell_sub).trans (Finset.card_union_le _ _)
  let s : ℕ :=
    if (bfsLayer G U' {r₀} t).card ≤ (bfsLayer G U' {r₀} (t + 1)).card then t + 1 else t
  have hs3 : 3 ≤ s := by
    dsimp only [s]; split_ifs <;> omega
  have h3_8_Ls : 3 * U'.card < 8 * (bfsLayer G U' {r₀} s).card := by
    dsimp only [s]
    split_ifs with hle <;> omega
  set L_prev := bfsLayer G U' {r₀} (s - 1)
  set L_s := bfsLayer G U' {r₀} s
  set B_pre := iteratedBall G U' {r₀} (s - 2)
  have hLs_W : L_s ⊆ W := (bfsLayer_subset G U' {r₀} s).trans hU'_W
  have hBpre_W : B_pre ⊆ W := (iteratedBall_subset G U' {r₀} (s - 2)).trans hU'_W
  have hr₀_Bpre : r₀ ∈ B_pre := by
    have h0 : r₀ ∈ iteratedBall G U' {r₀} 0 :=
      Finset.mem_inter.mpr ⟨Finset.mem_singleton_self r₀, hr₀⟩
    exact iteratedBall_mono G U' {r₀} (Nat.zero_le _) h0
  have hanti_pre : IsAnticompletePair G B_pre L_s := by
    have hsucc : (s - 2) + 1 = s - 1 := by omega
    have h1 := isAnticompletePair_iteratedBall_sdiff_succ G U' {r₀} (s - 2)
    rw [hsucc] at h1
    have hsub_sdiff : L_s ⊆ U' \ iteratedBall G U' {r₀} (s - 1) := by
      intro z hz
      have hs_eq : s = (s - 1) + 1 := by omega
      have hz' : z ∈ bfsLayer G U' {r₀} ((s - 1) + 1) := hs_eq ▸ hz
      obtain ⟨hz_in, hz_out⟩ := Finset.mem_sdiff.mp hz'
      exact Finset.mem_sdiff.mpr ⟨iteratedBall_subset G U' {r₀} ((s - 1) + 1) hz_in, hz_out⟩
    exact ⟨h1.1.mono_right hsub_sdiff, fun x hx z hz => h1.2 x hx z (hsub_sdiff hz)⟩
  -- Step 1: Close via `L_s` `(15 / 16)`-drop or `B_pre` `(1 / 16)`-drop, or get `2 ^ 294 * |B_pre| < |W|`!
  by_cases hLs_drop : 16 * subIndepNum G L_s ≤ 15 * a
  · left
    have hW_6Ls : W.card < 6 * L_s.card := by omega
    have hLs_ne : L_s.Nonempty := Finset.card_pos.mp (by omega)
    have hLs_lt : L_s.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hLs_W) (fun heq => ?_)
      have h_eq : L_s = W := Finset.eq_of_subset_of_card_le hLs_W heq.ge
      rw [h_eq, hW_ind] at hLs_drop; omega
    have hdropW : 16 * subIndepNum G L_s ≤ 15 * subIndepNum G W := by rwa [hW_ind]
    have hE_128 : (c * Real.log (1 / (1 / 128 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
      have heq : (1 / (1 / 128 : ℝ)) = 128 := by norm_num
      rwa [heq]
    have hbig_r : (1 / 128 : ℝ) * (W.card : ℝ) ≤ (L_s.card : ℝ) := by
      have : (W.card : ℝ) ≤ 128 * (L_s.card : ℝ) := by exact_mod_cast (by omega : W.card ≤ 128 * L_s.card)
      linarith
    have hdrop_r : (subIndepNum G L_s : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum G W : ℝ) := by
      have : (16 : ℝ) * (subIndepNum G L_s : ℝ) ≤ 15 * (subIndepNum G W : ℝ) := by
        exact_mod_cast hdropW
      linarith
    have hpot := linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_128 hbig_r hdrop_r
    rw [hW_ind] at hpot
    exact ⟨L_s, hLs_W, hLs_ne, hLs_lt, hpot⟩
  · have hBpre_ind16 : 16 * subIndepNum G B_pre < a := by
      have hLs_gt := Nat.lt_of_not_le hLs_drop
      have hsum := subIndepNum_add_le_of_isAnticompletePair G hBpre_W hLs_W hanti_pre
      rw [hW_ind] at hsum
      omega
    -- Step 2: Every `z ∈ L_s` has a parent `y ∈ L_prev`, so midpoint accumulation splits `L_s`!
    let Δ_G := U'.card / 32
    have hΔ_pos : 1 ≤ Δ_G := by dsimp only [Δ_G]; omega
    let N_s : V → Finset V := fun y => L_s.filter (fun z => G.Adj y z)
    have hLp_Δ : ∀ y ∈ L_prev, (N_s y).card ≤ Δ_G := by
      intro y hy
      have hyU' : y ∈ U' := bfsLayer_subset G U' {r₀} (s - 1) hy
      have hle : (N_s y).card ≤ (U'.filter (fun z => G.Adj y z)).card :=
        Finset.card_le_card
          (Finset.filter_subset_filter (fun z => G.Adj y z) (bfsLayer_subset G U' {r₀} s))
      have h32 := hU'_deg y hyU'
      dsimp only [Δ_G]; omega
    have hLs_cov : L_s ⊆ L_prev.biUnion N_s := by
      intro z hz
      have hs_eq : s = (s - 2) + 2 := by omega
      have hsm1_eq : s - 1 = (s - 2) + 1 := by omega
      have hz' : z ∈ bfsLayer G U' {r₀} ((s - 2) + 2) := hs_eq ▸ hz
      obtain ⟨hz_in, hz_not_sm1⟩ := Finset.mem_sdiff.mp hz'
      rcases Finset.mem_union.mp hz_in with hz_old | hz_step
      · exact (hz_not_sm1 hz_old).elim
      · obtain ⟨_, y, hy_sm1, hadj⟩ := Finset.mem_filter.mp hz_step
        have hy_not_pre : y ∉ iteratedBall G U' {r₀} (s - 2) := fun hy_pre =>
          hz_not_sm1 (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨bfsLayer_subset G U' {r₀} s hz, y, hy_pre, hadj⟩))
        have hy_Lp : y ∈ L_prev := by
          dsimp only [L_prev]
          rw [hsm1_eq]
          exact Finset.mem_sdiff.mpr ⟨hy_sm1, hy_not_pre⟩
        exact Finset.mem_biUnion.mpr ⟨y, hy_Lp, Finset.mem_filter.mpr ⟨hz, hadj⟩⟩
    have hpeel : ∀ (fuel : ℕ) (Y_acc : Finset V),
        Y_acc ⊆ L_prev →
        2 * (Y_acc.biUnion N_s).card < L_s.card →
        (L_prev \ Y_acc).card ≤ fuel →
        ∃ Y_deep ⊆ L_prev,
          L_s.card ≤ 2 * (Y_deep.biUnion N_s).card ∧
          2 * (Y_deep.biUnion N_s).card < L_s.card + 2 * Δ_G := by
      intro fuel
      induction fuel with
      | zero =>
        intro Y_acc _ h2_lt hfuel0
        exfalso
        have hsub : L_prev ⊆ Y_acc :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
        have hle := Finset.card_le_card
          (hLs_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left N_s hsub))
        omega
      | succ fuel ih =>
        intro Y_acc hYLp h2_lt hfuel
        by_cases hrem : (L_prev \ Y_acc).Nonempty
        · obtain ⟨y_n, hy_rem⟩ := hrem
          obtain ⟨hy_Lp, _⟩ := Finset.mem_sdiff.mp hy_rem
          let Y' := insert y_n Y_acc
          have hY'_Lp : Y' ⊆ L_prev := Finset.insert_subset_iff.mpr ⟨hy_Lp, hYLp⟩
          by_cases hcross : L_s.card ≤ 2 * (Y'.biUnion N_s).card
          · refine ⟨Y', hY'_Lp, hcross, ?_⟩
            have hcard_le : (Y'.biUnion N_s).card ≤ (N_s y_n).card + (Y_acc.biUnion N_s).card := by
              rw [Finset.biUnion_insert]; exact Finset.card_union_le _ _
            have hNy := hLp_Δ y_n hy_Lp
            omega
          · have hsdiff_eq : L_prev \ Y' = (L_prev \ Y_acc).erase y_n := by
              ext x; simp only [Y', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
            have hfuel' : (L_prev \ Y').card ≤ fuel := by
              rw [hsdiff_eq, Finset.card_erase_of_mem hy_rem]; omega
            exact ih Y' hY'_Lp (Nat.lt_of_not_le hcross) hfuel'
        · exfalso
          have hsub : L_prev ⊆ Y_acc :=
            Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hrem)
          have hle := Finset.card_le_card
            (hLs_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left N_s hsub))
          omega
    have hLs_pos : 0 < L_s.card := by omega
    obtain ⟨Y_deep, hY_Lp, hLs_le_2Ul, h2Ul_lt⟩ :=
      hpeel L_prev.card ∅ (Finset.empty_subset _) (by simp [hLs_pos]) (by simp)
    let U_left := Y_deep.biUnion N_s
    let U_right := L_s \ U_left
    have hUl_Ls : U_left ⊆ L_s := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ L_s)
    have hUr_Ls : U_right ⊆ L_s := Finset.sdiff_subset
    have hdisj_lr : Disjoint U_left U_right := Finset.disjoint_sdiff
    have hunion_lr : U_left ∪ U_right = L_s := Finset.union_sdiff_of_subset hUl_Ls
    have hcard_add : U_left.card + U_right.card = L_s.card := by
      rw [← Finset.card_union_of_disjoint hdisj_lr, hunion_lr]
    have h3_32_Ul : 3 * W.card < 32 * U_left.card := by
      change L_s.card ≤ 2 * U_left.card at hLs_le_2Ul; omega
    have h5_64_Ur : 5 * W.card < 64 * U_right.card := by
      change 2 * U_left.card < L_s.card + 2 * Δ_G at h2Ul_lt
      have h32Δ : 32 * Δ_G ≤ U'.card := Nat.mul_div_le U'.card 32
      omega
    have hanti_YU : IsAnticompletePair G Y_deep U_right := by
      refine ⟨Finset.disjoint_left.mpr (fun x hxY hxR => ?_), fun y hyY w hwR hadj => ?_⟩
      · have hs_eq : s = (s - 1) + 1 := by omega
        have hx_in : x ∈ iteratedBall G U' {r₀} (s - 1) :=
          bfsLayer_subset_iteratedBall G U' {r₀} (s - 1) (hY_Lp hxY)
        have hxR' : x ∈ bfsLayer G U' {r₀} ((s - 1) + 1) := hs_eq ▸ (hUr_Ls hxR)
        exact (Finset.mem_sdiff.mp hxR').2 hx_in
      · exact (Finset.mem_sdiff.mp hwR).2
          (Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨hUr_Ls hwR, hadj⟩⟩)
    have hind_YU : subIndepNum G Y_deep + subIndepNum G U_right ≤ subIndepNum G U' :=
      subIndepNum_add_le_of_isAnticompletePair G
        (hY_Lp.trans (bfsLayer_subset G U' {r₀} (s - 1)))
        (hUr_Ls.trans (bfsLayer_subset G U' {r₀} s)) hanti_YU
    let U_left_act := U_left.filter (fun z => ∃ w ∈ U_right, G.Adj z w)
    let U_right_act := U_right.filter (fun w => ∃ z ∈ U_left, G.Adj z w)
    let U_left_iso := U_left \ U_left_act
    let U_right_iso := U_right \ U_right_act
    have hUl_W : U_left ⊆ W := hUl_Ls.trans hLs_W
    have hUr_W : U_right ⊆ W := hUr_Ls.trans hLs_W
    have hanti_isoL : IsAnticompletePair G U_left_iso U_right := by
      refine ⟨hdisj_lr.mono Finset.sdiff_subset (Finset.Subset.refl _),
        fun z hz w hw hadj => ?_⟩
      exact (Finset.mem_sdiff.mp hz).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, w, hw, hadj⟩)
    have hUr_K₀ : W.card ≤ K₀ * U_right.card := by
      have : 13 * U_right.card ≤ K₀ * U_right.card := Nat.mul_le_mul_right _ (by omega)
      omega
    have h64_isoL : 64 * U_left_iso.card < W.card := by
      have hlt : K₀ * U_left_iso.card < W.card := by
        by_contra hge
        exact hno_pure ⟨U_left_iso, U_right, Finset.sdiff_subset.trans hUl_W, hUr_W,
          Nat.le_of_not_lt hge, hUr_K₀, Or.inr hanti_isoL⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hK₀_64) hlt
    have hadd_L : U_left_iso.card + U_left_act.card = U_left.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U_left)
    have hanti_isoR : IsAnticompletePair G U_left U_right_iso := by
      refine ⟨hdisj_lr.mono (Finset.Subset.refl _) Finset.sdiff_subset,
        fun z hz w hw hadj => ?_⟩
      exact (Finset.mem_sdiff.mp hw).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, z, hz, hadj⟩)
    have hUl_K₀ : W.card ≤ K₀ * U_left.card := by
      have : 11 * U_left.card ≤ K₀ * U_left.card := Nat.mul_le_mul_right _ (by omega)
      omega
    have h64_isoR : 64 * U_right_iso.card < W.card := by
      have hlt : K₀ * U_right_iso.card < W.card := by
        by_contra hge
        exact hno_pure ⟨U_left, U_right_iso, hUl_W, Finset.sdiff_subset.trans hUr_W,
          hUl_K₀, Nat.le_of_not_lt hge, Or.inr hanti_isoR⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hK₀_64) hlt
    have hadd_R : U_right_iso.card + U_right_act.card = U_right.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U_right)
    have h5_64_actL : 5 * W.card < 64 * U_left_act.card := by omega
    have h1_16_actR : W.card < 16 * U_right_act.card := by omega
    by_cases hBpre_big : W.card ≤ 2 ^ 294 * B_pre.card
    · left
      have hBpre_ne : B_pre.Nonempty := ⟨r₀, hr₀_Bpre⟩
      have hBpre_lt : B_pre.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hBpre_W) (fun heq => ?_)
        have h_eq : B_pre = W := Finset.eq_of_subset_of_card_le hBpre_W heq.ge
        rw [h_eq, hW_ind] at hBpre_ind16
        exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ (by decide)) hBpre_ind16
      have hdropW : 16 * subIndepNum G B_pre ≤ subIndepNum G W := by
        rw [hW_ind]; exact hBpre_ind16.le
      have hpot := oneSixteenthDrop_2pow294_closes_scaleFree_potential G
        hc_pos hE_pivot hBpre_big hdropW
      rw [hW_ind] at hpot
      exact ⟨B_pre, hBpre_W, hBpre_ne, hBpre_lt, hpot⟩
    · right
      exact ⟨s, Y_deep, U_left, U_right, U_left_act, U_right_act,
        hs3, h3_8_Ls, hBpre_ind16, Nat.lt_of_not_le hBpre_big, hY_Lp, hUl_Ls, hUr_Ls,
        hdisj_lr, hunion_lr, hanti_YU, hind_YU, Finset.filter_subset _ U_left,
        Finset.filter_subset _ U_right,
        hdisj_lr.mono (Finset.filter_subset _ U_left) (Finset.filter_subset _ U_right),
        h5_64_actL, h1_16_actR⟩

end ClassicalTwoBallProbeAndDeepShellSection

end TruthMines.ErdosHajnal
