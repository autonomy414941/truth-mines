/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6CrossHalfPackingAndAnchoredBridge

/-!
# Wide Scale-Free Drop-Threshold Ladder (`16384` to `2 ^ 294`), Exponential `2`-Ball Center Explosion on `C_star`, Wide Cross-Bridge `(3 / 4)`-Probe Forcing, and Two-Step `P_good` `+2` Hub Pinning for Single-Forbidden `C_6`

This module sharpens the scale-free potential closure envelope under the **unchanged** exponent
threshold `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E` and applies it directly to Walls 2 and 3:

1. **Wide Scale-Free Drop-Threshold Ladder Under Unchanged `hE_pivot`**
   (`sevenEighthsDrop_16384_closes_scaleFree_potential`,
   `threeQuarterDrop_2pow28_closes_scaleFree_potential`,
   `halfDrop_2pow70_closes_scaleFree_potential`,
   `oneSixteenthDrop_2pow294_closes_scaleFree_potential`):
   * Exploits the exact rational power bounds `7 / 8 ≤ (15 / 16) ^ 2`, `3 / 4 ≤ (15 / 16) ^ 4`,
     `1 / 2 ≤ (15 / 16) ^ 10`, and `1 / 16 ≤ (15 / 16) ^ 42` to widen active-node closure under
     unchanged `hE_pivot` to:
     - `W.card ≤ 16384 * Z.card` (`2 ^ 14`, `2×` wider than `8192`) for `8 * α(Z) ≤ 7 * α(W)`,
     - `W.card ≤ 2 ^ 28 * Z.card` (`268,435,456`, `32,768×` wider) for `4 * α(Z) ≤ 3 * α(W)`,
     - `W.card ≤ 2 ^ 70 * Z.card` for `2 * α(Z) ≤ α(W)`, and
     - `W.card ≤ 2 ^ 294 * Z.card` for `16 * α(Z) ≤ α(W)`.
2. **Exponential `2`-Ball Center Explosion (`P_dom.card > 7 * 2 ^ 290`) on Multi-Ball `C_star` &
   Exponential `1`-Ball Collapse (`2 ^ 294 * |B_1({u₀})| < |W|`) on Single-Layer `L_2(u₀)`**
   (`multiBall_giant_closes_or_exponentialTwoBallCenters`,
   `singleLayerTwo_closes_or_exponentialSmallBallOne`):
   * Because every disjointified `2`-ball slice `Z j` on `C_star` satisfies
     `16 * subIndepNum G (Z j) < subIndepNum G W`, either a single slice `Z j` closes `W`
     immediately (`W.card ≤ 2 ^ 294 * (Z j).card`), or `C_star` contains **`7 * 2 ^ 290 < P_dom.card`
     (`> 2 ^ 292`)** pairwise-disjoint `1`-balls (automatically forcing `7 * 2 ^ 290 < subIndepNum G W`).
   * On single-layer `L_2(u₀)`, either `B_1({u₀})` closes `W` immediately or
     `2 ^ 294 * (iteratedBall G U' {u₀} 1).card < W.card`.
3. **Wide `D_q = 6000000` Cross-Bridge `(3 / 4)`-Probe Forcing & Two-Step `P_good` `+2` Hub Pinning**
   (`primal_crossBridge_wideDrop_or_threeQuarterIndepProbe_of_inducedFree_cycleGraph_six`,
   `coGood_twoStep_hubPinning_closes_or_twoPlusClique_of_inducedFree_cycleGraph_six`,
   `twoStep_coGoodHub16_witness`):
   * Combines `threeQuarterDrop_2pow28_closes_scaleFree_potential` with Module 38's cross-half
     grid at `D_q = 6000000` (`32768 * 6000000 / 735 < 2 ^ 28`): either `W` closes via `(3 / 4)`-drop
     on `F_L(z_R)`, or `F_L(z_R)` retains `3 * a < 4 * subIndepNum G F_L` (`1 + ω(F_L) ≤ ω(W)`),
     or `> 99.99998%` of cross-half block pairs fail `((7 * a) / 16 + 1)` complete pairs
     (`5999999 * |⋃ J_L| * |⋃ J_R| ≤ 216000000 * bipNonedges`).
   * Combines `Q = 16` high-coverage packing with `sevenEighthsDrop_16384_closes_scaleFree_potential`
     (`268435456 / 18225 < 14729 ≤ 16384`) to execute a **two-step common-neighborhood hub jump**
     on `P_good` (`51200 * D_star ≤ W.card`), closing all `(7 / 8)`-drops across both steps under
     unchanged `hE_pivot` or extracting `x₁, x₂ ∈ P_good` (`G.Adj x₁ x₂`) with
     `W.card < 14729 * N₂.card`, `7 * a < 8 * subIndepNum G N₂`, and
     **`2 + subCliqueNum G N₂ ≤ subCliqueNum G P_good`**.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Wide Scale-Free Drop-Threshold Ladder Under Unchanged `hE_pivot` -/

section ClassicalWideDropAndExplosionSection

open Classical

private theorem power_mulIndepDrop_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Z : Finset V} {p : ℕ} {ρ c E : ℝ}
    (hc_pos : 0 < c) (hp_pos : 1 ≤ p)
    (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hpow_cmp : ρ ≤ (15 / 16 : ℝ) ^ p)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_scale : (W.card : ℝ) ≤ ((128 : ℝ) ^ p) * (Z.card : ℝ))
    (hdrop_r : (subIndepNum G Z : ℝ) ≤ ρ * (subIndepNum G W : ℝ)) :
    (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
      (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
  have hlog15_neg : Real.log (15 / 16 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_cmp : (p : ℝ) * (- Real.log (15 / 16 : ℝ)) ≤ - Real.log ρ := by
    have h1 := Real.log_le_log hρ_pos hpow_cmp
    rw [Real.log_pow] at h1
    linarith
  let η : ℝ := 1 / ((128 : ℝ) ^ p)
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    have h1 : (1 : ℝ) ≤ (128 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    exact div_le_one_of_le₀ h1 (by positivity)
  have hlog_inv : Real.log (1 / η) = (p : ℝ) * Real.log 128 := by
    dsimp only [η]
    rw [one_div_one_div, Real.log_pow]
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hE_ρ : (c * Real.log (1 / η)) / (- Real.log ρ) ≤ E := by
    refine le_trans ?_ hE_pivot
    rw [hlog_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    calc (c * ((p : ℝ) * Real.log 128)) * (- Real.log (15 / 16 : ℝ))
        = (c * Real.log 128) * ((p : ℝ) * (- Real.log (15 / 16 : ℝ))) := by ring
      _ ≤ (c * Real.log 128) * (- Real.log ρ) := by
          refine mul_le_mul_of_nonneg_left hlog_cmp ?_
          exact mul_nonneg hc_pos.le (Real.log_pos (by norm_num)).le
  have hbig_r : η * (W.card : ℝ) ≤ (Z.card : ℝ) := by
    dsimp only [η]
    have hpos128 : (0 : ℝ) < (128 : ℝ) ^ p := by positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hpos128]
    linarith
  exact linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos
    hη_pos hη_le1 hρ_pos hρ_lt1 hE_ρ hbig_r hdrop_r

/-- **`1 / 16384`-Linear `(7 / 8)`-Drop Potential Closure Under Unchanged `hE_pivot`**:
Since `7 / 8 = 224 / 256 ≤ 225 / 256 = (15 / 16) ^ 2` and `128 ^ 2 = 16384`, every subset `Z`
with `W.card ≤ 16384 * Z.card` and `8 * subIndepNum G Z ≤ 7 * subIndepNum G W` closes active-node
potential under unchanged `hE_pivot` (`2×` wider than `8192`). -/
theorem sevenEighthsDrop_16384_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Z : Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_16384 : W.card ≤ 16384 * Z.card)
    (hdrop_78 : 8 * subIndepNum G Z ≤ 7 * subIndepNum G W) :
    (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
      (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hW_r : (W.card : ℝ) ≤ ((128 : ℝ) ^ (2 : ℕ)) * (Z.card : ℝ) := by
    have h1 : (W.card : ℝ) ≤ 16384 * (Z.card : ℝ) := by exact_mod_cast hW_16384
    linarith
  have hdrop_r : (subIndepNum G Z : ℝ) ≤ (7 / 8 : ℝ) * (subIndepNum G W : ℝ) := by
    have h1 : (8 : ℝ) * (subIndepNum G Z : ℝ) ≤ 7 * (subIndepNum G W : ℝ) := by
      exact_mod_cast hdrop_78
    linarith
  exact power_mulIndepDrop_closes_scaleFree_potential G hc_pos (p := 2) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hE_pivot hW_r hdrop_r

/-- **`1 / 2 ^ 28`-Linear `(3 / 4)`-Drop Potential Closure Under Unchanged `hE_pivot`**:
Since `3 / 4 = 49152 / 65536 ≤ 50625 / 65536 = (15 / 16) ^ 4` and `128 ^ 4 = 2 ^ 28 = 268435456`,
every subset `Z` with `W.card ≤ 2 ^ 28 * Z.card` and `4 * subIndepNum G Z ≤ 3 * subIndepNum G W`
closes active-node potential under unchanged `hE_pivot`. -/
theorem threeQuarterDrop_2pow28_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Z : Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_28 : W.card ≤ 2 ^ 28 * Z.card)
    (hdrop_34 : 4 * subIndepNum G Z ≤ 3 * subIndepNum G W) :
    (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
      (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hW_r : (W.card : ℝ) ≤ ((128 : ℝ) ^ (4 : ℕ)) * (Z.card : ℝ) := by
    have h1 : (W.card : ℝ) ≤ ((2 ^ 28 : ℕ) : ℝ) * (Z.card : ℝ) := by exact_mod_cast hW_28
    push_cast at h1
    linarith
  have hdrop_r : (subIndepNum G Z : ℝ) ≤ (3 / 4 : ℝ) * (subIndepNum G W : ℝ) := by
    have h1 : (4 : ℝ) * (subIndepNum G Z : ℝ) ≤ 3 * (subIndepNum G W : ℝ) := by
      exact_mod_cast hdrop_34
    linarith
  exact power_mulIndepDrop_closes_scaleFree_potential G hc_pos (p := 4) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hE_pivot hW_r hdrop_r

/-- **`1 / 2 ^ 70`-Linear `(1 / 2)`-Drop Potential Closure Under Unchanged `hE_pivot`**:
Since `1 / 2 ≤ (15 / 16) ^ 10` (`2 ^ 39 ≤ 15 ^ 10`) and `128 ^ 10 = 2 ^ 70`, every subset `Z`
with `W.card ≤ 2 ^ 70 * Z.card` and `2 * subIndepNum G Z ≤ subIndepNum G W` closes active-node
potential under unchanged `hE_pivot`. -/
theorem halfDrop_2pow70_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Z : Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_70 : W.card ≤ 2 ^ 70 * Z.card)
    (hdrop_12 : 2 * subIndepNum G Z ≤ subIndepNum G W) :
    (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
      (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hW_r : (W.card : ℝ) ≤ ((128 : ℝ) ^ (10 : ℕ)) * (Z.card : ℝ) := by
    have h1 : (W.card : ℝ) ≤ ((2 ^ 70 : ℕ) : ℝ) * (Z.card : ℝ) := by exact_mod_cast hW_70
    push_cast at h1
    linarith
  have hdrop_r : (subIndepNum G Z : ℝ) ≤ (1 / 2 : ℝ) * (subIndepNum G W : ℝ) := by
    have h1 : (2 : ℝ) * (subIndepNum G Z : ℝ) ≤ (subIndepNum G W : ℝ) := by
      exact_mod_cast hdrop_12
    linarith
  exact power_mulIndepDrop_closes_scaleFree_potential G hc_pos (p := 10) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hE_pivot hW_r hdrop_r

/-- **`1 / 2 ^ 294`-Linear `(1 / 16)`-Drop Potential Closure Under Unchanged `hE_pivot`**:
Since `1 / 16 ≤ (15 / 16) ^ 42` (`16 ^ 41 ≤ 15 ^ 42`) and `128 ^ 42 = 2 ^ 294`, every subset `Z`
with `W.card ≤ 2 ^ 294 * Z.card` and `16 * subIndepNum G Z ≤ subIndepNum G W` closes active-node
potential under unchanged `hE_pivot`. -/
theorem oneSixteenthDrop_2pow294_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Z : Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_294 : W.card ≤ 2 ^ 294 * Z.card)
    (hdrop_16 : 16 * subIndepNum G Z ≤ subIndepNum G W) :
    (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
      (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hW_r : (W.card : ℝ) ≤ ((128 : ℝ) ^ (42 : ℕ)) * (Z.card : ℝ) := by
    have hpow : ((2 : ℝ) ^ (294 : ℕ)) = (128 : ℝ) ^ (42 : ℕ) := by
      have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
      rw [h128, ← pow_mul]
    have h1 : (W.card : ℝ) ≤ ((2 ^ 294 : ℕ) : ℝ) * (Z.card : ℝ) := by exact_mod_cast hW_294
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow] at h1
    exact h1
  have hdrop_r : (subIndepNum G Z : ℝ) ≤ (1 / 16 : ℝ) * (subIndepNum G W : ℝ) := by
    have h1 : (16 : ℝ) * (subIndepNum G Z : ℝ) ≤ (subIndepNum G W : ℝ) := by
      exact_mod_cast hdrop_16
    linarith
  exact power_mulIndepDrop_closes_scaleFree_potential G hc_pos (p := 42) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hE_pivot hW_r hdrop_r

/-! ## Part 2: Exponential `2`-Ball Center Explosion (`> 7 * 2 ^ 290`) & `1`-Ball Collapse -/

/-- **Multi-Ball Giant `C_star` Single-Slice Closure vs. Exponential `2`-Ball Center Explosion**:
Whenever `C_star ⊆ W` (`7 * W.card < 16 * C_star.card`) is covered by `M_s` slices
`Z : Fin M_s → Finset V` (`C_star ⊆ Finset.univ.biUnion Z`, `∀ j, Z j ⊆ W ∧ 16 * subIndepNum G (Z j) < subIndepNum G W`),
**either** a single `2`-ball slice `Z j` closes `W`'s scale-free active potential immediately under
unchanged `hE_pivot` (`W.card ≤ 2 ^ 294 * (Z j).card`), **or** **`7 * 2 ^ 290 < M_s`** (so when
`M_s = P_dom.card` for an independent `2`-packing `P_dom ⊆ W`, both `7 * 2 ^ 290 < P_dom.card`
and `7 * 2 ^ 290 < subIndepNum G W` hold automatically!). -/
theorem multiBall_giant_closes_or_exponentialTwoBallCenters
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W C_star : Finset V} {M_s : ℕ} {Z : Fin M_s → Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (h7W_16C : 7 * W.card < 16 * C_star.card)
    (hcov : C_star ⊆ Finset.univ.biUnion Z)
    (hZ_W : ∀ j : Fin M_s, Z j ⊆ W)
    (hZ_ind16 : ∀ j : Fin M_s, 16 * subIndepNum G (Z j) < subIndepNum G W) :
    (∃ j : Fin M_s, (Z j).Nonempty ∧ (Z j).card < W.card ∧ W.card ≤ 2 ^ 294 * (Z j).card ∧
      16 * subIndepNum G (Z j) < subIndepNum G W ∧
      (W.card : ℝ) ^ c * (subIndepNum G (Z j) : ℝ) ^ E ≤
        ((Z j).card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) ∨
    (7 * 2 ^ 290 < M_s ∧ ∀ j : Fin M_s, 2 ^ 294 * (Z j).card < W.card) := by
  have hC_pos : 1 ≤ C_star.card := by omega
  by_cases hex_big : ∃ j : Fin M_s, W.card ≤ 2 ^ 294 * (Z j).card
  · left
    obtain ⟨j, hj_big⟩ := hex_big
    have hW_pos : 1 ≤ W.card := by
      obtain ⟨x, hxC⟩ := Finset.card_pos.mp hC_pos
      obtain ⟨j₀, _, hxj₀⟩ := Finset.mem_biUnion.mp (hcov hxC)
      exact Finset.card_pos.mpr ⟨x, hZ_W j₀ hxj₀⟩
    have hj_ne : (Z j).Nonempty := by
      refine Finset.card_pos.mp (Nat.pos_of_ne_zero (fun hz0 => ?_))
      have hW0 : W.card ≤ 0 :=
        hj_big.trans (le_of_eq ((congrArg (2 ^ 294 * ·) hz0).trans (Nat.mul_zero _)))
      exact Nat.not_le_of_gt hW_pos hW0
    have hj_ind := hZ_ind16 j
    have hj_lt_W : (Z j).card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card (hZ_W j)) (fun heq => ?_)
      have h_eq : Z j = W := Finset.eq_of_subset_of_card_le (hZ_W j) heq.ge
      rw [h_eq] at hj_ind
      exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ (by decide)) hj_ind
    exact ⟨j, hj_ne, hj_lt_W, hj_big, hj_ind,
      oneSixteenthDrop_2pow294_closes_scaleFree_potential G hc_pos hE_pivot hj_big hj_ind.le⟩
  · right
    push Not at hex_big
    have hC_le_sum : C_star.card ≤ ∑ j : Fin M_s, (Z j).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h294_C : 2 ^ 294 * C_star.card ≤ M_s * W.card := by
      calc 2 ^ 294 * C_star.card
          ≤ 2 ^ 294 * ∑ j : Fin M_s, (Z j).card := Nat.mul_le_mul_left _ hC_le_sum
        _ = ∑ j : Fin M_s, 2 ^ 294 * (Z j).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _j : Fin M_s, W.card := Finset.sum_le_sum (fun j _ => (hex_big j).le)
        _ = M_s * W.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hW_pos : 1 ≤ W.card := by
      obtain ⟨x, hxC⟩ := Finset.card_pos.mp hC_pos
      obtain ⟨j₀, _, hxj₀⟩ := Finset.mem_biUnion.mp (hcov hxC)
      exact Finset.card_pos.mpr ⟨x, hZ_W j₀ hxj₀⟩
    have h294 : 2 ^ 290 * 16 = 2 ^ 294 := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16, ← pow_add]
    have hstrict : (7 * 2 ^ 290) * (16 * W.card) < M_s * (16 * W.card) := by
      calc (7 * 2 ^ 290) * (16 * W.card)
          = (2 ^ 290 * 16) * (7 * W.card) := by ring
        _ = 2 ^ 294 * (7 * W.card) := by rw [h294]
        _ < 2 ^ 294 * (16 * C_star.card) :=
            Nat.mul_lt_mul_of_pos_left h7W_16C (Nat.two_pow_pos 294)
        _ = 16 * (2 ^ 294 * C_star.card) := by ring
        _ ≤ 16 * (M_s * W.card) := Nat.mul_le_mul_left 16 h294_C
        _ = M_s * (16 * W.card) := by ring
    exact ⟨Nat.lt_of_mul_lt_mul_right hstrict, hex_big⟩

/-- **Single-Layer `L_2(u₀)` Exponential `1`-Ball Collapse (`2 ^ 294 * |B_1({u₀})| < |W|`)**:
On any primal single-layer node `U' ⊆ W` (`u₀ ∈ U'`,
`16 * subIndepNum G (iteratedBall G U' {u₀} 1) < subIndepNum G W`), **either**
`B_1 := iteratedBall G U' {u₀} 1` closes `W`'s scale-free active potential immediately under
unchanged `hE_pivot` (`W.card ≤ 2 ^ 294 * B_1.card`), **or** `2 ^ 294 * B_1.card < W.card` (and
every `Y_left ⊆ bfsLayer G U' {u₀} 1` satisfies `2 ^ 294 * Y_left.card < W.card`). -/
theorem singleLayerTwo_closes_or_exponentialSmallBallOne
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U' : Finset V} {u₀ : V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hU'_W : U' ⊆ W)
    (hu₀ : u₀ ∈ U')
    (hB1_ind16 : 16 * subIndepNum G (iteratedBall G U' {u₀} 1) < subIndepNum G W) :
    let B_1 := iteratedBall G U' {u₀} 1
    (B_1 ⊆ W ∧ B_1.Nonempty ∧ B_1.card < W.card ∧ W.card ≤ 2 ^ 294 * B_1.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G B_1 : ℝ) ^ E ≤
        (B_1.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) ∨
    (2 ^ 294 * B_1.card < W.card ∧
      ∀ Y_left ⊆ bfsLayer G U' {u₀} 1, 2 ^ 294 * Y_left.card < W.card) := by
  let B_1 := iteratedBall G U' {u₀} 1
  have hB1_W : B_1 ⊆ W := (iteratedBall_subset G U' {u₀} 1).trans hU'_W
  have hB1_ne : B_1.Nonempty :=
    ⟨u₀, iteratedBall_succ_superset G U' {u₀} 0
      (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u₀, hu₀⟩)⟩
  by_cases hbig : W.card ≤ 2 ^ 294 * B_1.card
  · left
    have hlt_W : B_1.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hB1_W) (fun heq => ?_)
      have h_eq : B_1 = W := Finset.eq_of_subset_of_card_le hB1_W heq.ge
      change 16 * subIndepNum G B_1 < subIndepNum G W at hB1_ind16
      rw [h_eq] at hB1_ind16
      exact Nat.not_lt_of_ge (Nat.le_mul_of_pos_left _ (by decide)) hB1_ind16
    exact ⟨hB1_W, hB1_ne, hlt_W, hbig,
      oneSixteenthDrop_2pow294_closes_scaleFree_potential G hc_pos hE_pivot hbig hB1_ind16.le⟩
  · right
    have hsmall : 2 ^ 294 * B_1.card < W.card := Nat.lt_of_not_le hbig
    refine ⟨hsmall, fun Y_left hYL1 => ?_⟩
    have hY_B1 : Y_left ⊆ B_1 := hYL1.trans Finset.sdiff_subset
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card hY_B1)) hsmall

/-! ## Part 3: Wide `D_q = 6000000` Cross-Bridge `(3 / 4)`-Probe Forcing & Two-Step `P_good` `+2` Hub Pinning -/

/-- **Wide `D_q = 6000000` Primal Cross-Bridge `(3 / 4)`-Drop Closure vs. `(> 3 a / 4)`-Independent
Bridge Fiber vs. `> 99.99998%` Non-Complete-Pair Grid**:
On primal active cross-halves `U_left_act, U_right_act ⊆ W` (`Disjoint U_left_act U_right_act`,
`5 * W.card < 32 * U_left_act.card`, `9 * W.card < 64 * U_right_act.card`, `1 ≤ W.card`, `1 ≤ a`,
`subIndepNum G W = a`, `0 < c`, `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`) in an
`InducedFree (cycleGraph 6)` graph `G`, combining `activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure`,
`bipartite_crossHalf_hubPinning_or_quadraticNonEdges_of_inducedFree_cycleGraph_six` at
`D_q = 6000000`, and `threeQuarterDrop_2pow28_closes_scaleFree_potential`
(`32768 * 6000000 / 735 < 267493878 ≤ 2 ^ 28`) proves **either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`,
2. **`(> 3 a / 4)`-Persisting Cross-Bridge Fiber `F_L(z_R)` (`1 + ω(F_L) ≤ ω(W)`)**:
   `∃ z_R ∈ U_right_act`, setting `F_L := U_left_act.filter (fun z => G.Adj z_R z)`,
   `W.card < 2 ^ 28 * F_L.card`, **`3 * a < 4 * subIndepNum G F_L`**, and
   `1 + subCliqueNum G F_L ≤ subCliqueNum G W`, **or**
3. **Near-Total Cross-Half Complete-Pair Failure (`> 1 / 37` Cross-Half Non-Edge Density)**:
   `∃ (T_L T_R : ℕ) (J_L : Fin T_L → Finset V) (J_R : Fin T_R → Finset V)` (`1 ≤ T_L, T_R`)
   pairwise-disjoint `((15 * a) / 16 + 1)`-packings covering `3 * U_left_act.card < 4 * |⋃ J_L|`
   and `3 * U_right_act.card < 4 * |⋃ J_R|` with
   `5999999 * |⋃ J_L| * |⋃ J_R| ≤ 216000000 * bipNonedges G (⋃ J_L) (⋃ J_R)`. -/
theorem primal_crossBridge_wideDrop_or_threeQuarterIndepProbe_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_left_act U_right_act : Finset V} {a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_pos : 1 ≤ W.card)
    (ha_pos : 1 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hUl_W : U_left_act ⊆ W)
    (hUr_W : U_right_act ⊆ W)
    (hdisj_LR : Disjoint U_left_act U_right_act)
    (h5_32 : 5 * W.card < 32 * U_left_act.card)
    (h9_64 : 9 * W.card < 64 * U_right_act.card) :
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ z_R ∈ U_right_act,
      let F_L := U_left_act.filter (fun z => G.Adj z_R z)
      W.card < 2 ^ 28 * F_L.card ∧
      3 * a < 4 * subIndepNum G F_L ∧
      1 + subCliqueNum G F_L ≤ subCliqueNum G W) ∨
    (∃ (T_L T_R : ℕ) (J_L : Fin T_L → Finset V) (J_R : Fin T_R → Finset V),
      1 ≤ T_L ∧ 1 ≤ T_R ∧
      ((Finset.univ : Finset (Fin T_L)) : Set (Fin T_L)).PairwiseDisjoint J_L ∧
      ((Finset.univ : Finset (Fin T_R)) : Set (Fin T_R)).PairwiseDisjoint J_R ∧
      3 * U_left_act.card < 4 * (Finset.univ.biUnion J_L).card ∧
      3 * U_right_act.card < 4 * (Finset.univ.biUnion J_R).card ∧
      (∀ u : Fin T_L,
        J_L u ⊆ U_left_act ∧ G.IsIndepSet ((J_L u) : Set V) ∧
        (J_L u).card = (15 * a) / 16 + 1) ∧
      (∀ v : Fin T_R,
        J_R v ⊆ U_right_act ∧ G.IsIndepSet ((J_R v) : Set V) ∧
        (J_R v).card = (15 * a) / 16 + 1) ∧
      5999999 * (Finset.univ.biUnion J_L).card * (Finset.univ.biUnion J_R).card ≤
        216000000 * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R)) := by
  rcases activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure G
      hc_pos hE_pivot hW_pos ha_pos hW_ind hUl_W (by omega) with
    ⟨U_rem, hUrem_Ul, hUrem_ne, hlt_W, _, _, hpot⟩ |
    ⟨T_L, J_L, hTL_pos, hJL_disj, h3_4_L, _, hJL_props⟩
  · exact Or.inl ⟨U_rem, hUrem_Ul.trans hUl_W, hUrem_ne, hlt_W, hpot⟩
  · rcases activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure G
        hc_pos hE_pivot hW_pos ha_pos hW_ind hUr_W (by omega) with
      ⟨U_rem, hUrem_Ur, hUrem_ne, hlt_W, _, _, hpot⟩ |
      ⟨T_R, J_R, hTR_pos, hJR_disj, h3_4_R, _, hJR_props⟩
    · exact Or.inl ⟨U_rem, hUrem_Ur.trans hUr_W, hUrem_ne, hlt_W, hpot⟩
    · rcases bipartite_crossHalf_hubPinning_or_quadraticNonEdges_of_inducedFree_cycleGraph_six
          hfree hTL_pos hTR_pos (D_q := 6000000) (by decide)
          hUl_W hUr_W hdisj_LR
          (fun u => (hJL_props u).1) (fun v => (hJR_props v).1)
          hJL_disj hJR_disj
          (fun u => (hJL_props u).2.1) (fun v => (hJR_props v).2.1)
          (fun u => (hJL_props u).2.2) (fun v => (hJR_props v).2.2) with
        ⟨v₀, z_R, hzR, h49_256, hclq_FL⟩ | hnon_quad
      · let F_L := U_left_act.filter (fun z => G.Adj z_R z)
        have h15W_128L : 15 * W.card < 128 * (Finset.univ.biUnion J_L).card := by omega
        have hW_28_FL : W.card < 2 ^ 28 * F_L.card := by
          have h735 : 735 * W.card < 256 * 6000000 * 128 * F_L.card := by
            calc 735 * W.card
                = 49 * (15 * W.card) := by ring
              _ < 49 * (128 * (Finset.univ.biUnion J_L).card) :=
                  Nat.mul_lt_mul_of_pos_left h15W_128L (by decide)
              _ = 128 * (49 * (Finset.univ.biUnion J_L).card) := by ring
              _ < 128 * (256 * 6000000 * F_L.card) :=
                  Nat.mul_lt_mul_of_pos_left h49_256 (by decide)
              _ = 256 * 6000000 * 128 * F_L.card := by ring
          omega
        by_cases hdrop34 : 4 * subIndepNum G F_L ≤ 3 * a
        · left
          have hFL_W : F_L ⊆ W := (Finset.filter_subset _ U_left_act).trans hUl_W
          have hFL_lt_W : F_L.card < W.card := by
            refine lt_of_le_of_ne (Finset.card_le_card hFL_W) (fun heq => ?_)
            have h_eq : F_L = W := Finset.eq_of_subset_of_card_le hFL_W heq.ge
            rw [h_eq, hW_ind] at hdrop34; omega
          have hdropW : 4 * subIndepNum G F_L ≤ 3 * subIndepNum G W := by rwa [hW_ind]
          have hpot := threeQuarterDrop_2pow28_closes_scaleFree_potential G hc_pos hE_pivot
            hW_28_FL.le hdropW
          rw [hW_ind] at hpot
          exact ⟨F_L, hFL_W, Finset.card_pos.mp (by omega), hFL_lt_W, hpot⟩
        · right; left
          exact ⟨z_R, (hJR_props v₀).1 hzR, hW_28_FL, Nat.lt_of_not_le hdrop34, hclq_FL⟩
      · right; right
        have hnon_eq :
            5999999 * (Finset.univ.biUnion J_L).card * (Finset.univ.biUnion J_R).card ≤
              216000000 * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R) := by
          simpa using hnon_quad
        exact ⟨T_L, T_R, J_L, J_R, hTL_pos, hTR_pos, hJL_disj, hJR_disj,
          h3_4_L, h3_4_R, hJL_props, hJR_props, hnon_eq⟩

/-- **Two-Step `P_good` Common-Neighborhood `+2` Clique-Jump Hub Theorem (`51200 * D_star ≤ W.card`)**:
Combines `Q = 16` high-coverage `((7 * a) / 8 + 1)`-packing with
`sevenEighthsDrop_16384_closes_scaleFree_potential` (`268435456 / 18225 < 14729 ≤ 16384`) on
`P_good ⊆ W` (`51200 * D_star ≤ W.card`, `1 ≤ D_star`, `8 ≤ a`, `subIndepNum G W = a`,
`W.card < 4 * P_good.card`, `∀ u ∈ P_good, nondeg_{P_good}(u) ≤ 4 * D_star`) in an
`InducedFree (cycleGraph 6)` graph `G`: **either** `W` closes its scale-free active potential
immediately via `(7 / 8)`-drop under unchanged `hE_pivot` (`W.card < 14729 * Z.card ≤ 16384 * Z.card`),
**or** `P_good` pins an adjacent hub pair `x₁, x₂ ∈ P_good` (`G.Adj x₁ x₂`) whose common
`P_good`-neighborhood `N₂ := P_good.filter (fun w => G.Adj x₁ w ∧ G.Adj x₂ w)` satisfies
**`18225 * W.card < 268435456 * N₂.card`** (`W.card < 14729 * N₂.card`),
**`2 + subCliqueNum G N₂ ≤ subCliqueNum G P_good`**, `7 * a < 8 * subIndepNum G N₂`, and
hereditary `≤ 4 * D_star` non-degree. -/
theorem coGood_twoStep_hubPinning_closes_or_twoPlusClique_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W P_good : Finset V} {D_star a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hD_pos : 1 ≤ D_star)
    (h51200 : 51200 * D_star ≤ W.card)
    (ha_ge8 : 8 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hPg_W : P_good ⊆ W)
    (hW_lt_4Pg : W.card < 4 * P_good.card)
    (hPg_4D : ∀ u ∈ P_good, (P_good.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star) :
    (∃ Z ⊆ P_good, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 14729 * Z.card ∧
      8 * subIndepNum G Z ≤ 7 * a ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ x₁ ∈ P_good, ∃ x₂ ∈ P_good,
      G.Adj x₁ x₂ ∧
      let N₂ := P_good.filter (fun w => G.Adj x₁ w ∧ G.Adj x₂ w)
      18225 * W.card < 268435456 * N₂.card ∧
      W.card < 14729 * N₂.card ∧
      2 + subCliqueNum G N₂ ≤ subCliqueNum G P_good ∧
      7 * a < 8 * subIndepNum G N₂ ∧
      (∀ u ∈ N₂, (N₂.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star)) := by
  have hclose16384 : ∀ {Z : Finset V}, Z ⊆ P_good → W.card < 14729 * Z.card →
      8 * subIndepNum G Z ≤ 7 * a →
      ∃ Z' ⊆ P_good, Z'.Nonempty ∧ Z'.card < W.card ∧ W.card < 14729 * Z'.card ∧
        8 * subIndepNum G Z' ≤ 7 * a ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z' : ℝ) ^ E ≤ (Z'.card : ℝ) ^ c * (a : ℝ) ^ E := by
    intro Z hZPg hW_Z h8_7
    have hZW : Z ⊆ W := hZPg.trans hPg_W
    have hlt_W : Z.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hZW) (fun heq => ?_)
      have h_eq : Z = W := Finset.eq_of_subset_of_card_le hZW heq.ge
      rw [h_eq, hW_ind] at h8_7; omega
    have hdropW : 8 * subIndepNum G Z ≤ 7 * subIndepNum G W := by rwa [hW_ind]
    have hpot := sevenEighthsDrop_16384_closes_scaleFree_potential G hc_pos hE_pivot
      (by omega) hdropW
    rw [hW_ind] at hpot
    exact ⟨Z, hZPg, Finset.card_pos.mp (by omega), hlt_W, hW_Z, h8_7, hpot⟩
  have hcoSparse_of_192 : ∀ {U_J : Finset V}, U_J ⊆ P_good → 192 * D_star ≤ U_J.card →
      48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) ≤ U_J.card ^ 2 := by
    intro U_J hUJ_Pg h192
    have hsum : ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card ≤
        U_J.card * (4 * D_star) := by
      calc ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
          ≤ ∑ _u ∈ U_J, (4 * D_star) :=
            Finset.sum_le_sum (fun u hu =>
              (Finset.card_le_card (Finset.filter_subset_filter _ hUJ_Pg)).trans
                (hPg_4D u (hUJ_Pg hu)))
        _ = U_J.card * (4 * D_star) := by rw [Finset.sum_const, smul_eq_mul]
    calc 48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)
        ≤ 48 * (U_J.card * (4 * D_star)) := Nat.mul_le_mul_left 48 hsum
      _ = U_J.card * (192 * D_star) := by ring
      _ ≤ U_J.card * U_J.card := Nat.mul_le_mul_left _ h192
      _ = U_J.card ^ 2 := (sq _).symm
  let k_78 := (7 * a) / 8 + 1
  have hPg_pos : 1 ≤ P_good.card := by omega
  -- Step 1: `Q = 16` packing on `P_good` -> hub `x₁ ∈ P_good` with `135 * W.card < 32768 * N₁.card`.
  rcases greedy_highCoverage_indepDrop_or_disjoint_indepPacking G hPg_pos
      (Q := 16) (k := k_78) (by decide) (by dsimp only [k_78]; omega) with
    ⟨U_rem₁, hU1_Pg, _, hPg_16U1, hU1_ind⟩ |
    ⟨T₁, J₁, hT₁_pos, hJ₁_disj, h15Pg_16J₁, hJ₁_props⟩
  · have h8_7 : 8 * subIndepNum G U_rem₁ ≤ 7 * a := by
      change subIndepNum G U_rem₁ ≤ (7 * a) / 8 + 1 - 1 at hU1_ind; omega
    exact Or.inl (hclose16384 hU1_Pg (by omega) h8_7)
  · have hUJ₁_Pg : Finset.univ.biUnion J₁ ⊆ P_good :=
      Finset.biUnion_subset.mpr (fun t _ => (hJ₁_props t).1)
    have hco1 := hcoSparse_of_192 hUJ₁_Pg (by omega)
    obtain ⟨u₁, x₁, S₁, B₁, hx₁, _, _, h9_512_1, hsub_N1, _, _⟩ :=
      coSparse_sevenEighthsPacking_forces_hubPinning hfree hT₁_pos (by omega)
        (fun t => (hJ₁_props t).1) hJ₁_disj (fun t => (hJ₁_props t).2.1)
        (fun t => (hJ₁_props t).2.2) hco1
    let N₁ := P_good.filter (fun w => G.Adj x₁ w)
    have hx₁_Pg : x₁ ∈ P_good := (hJ₁_props u₁).1 hx₁
    have hN₁_Pg : N₁ ⊆ P_good := Finset.filter_subset _ P_good
    have hN₁_ge : (S₁.biUnion B₁).card ≤ N₁.card := Finset.card_le_card hsub_N1
    have h135_W : 135 * W.card < 32768 * N₁.card := by omega
    by_cases hdrop1 : 8 * subIndepNum G N₁ ≤ 7 * a
    · exact Or.inl (hclose16384 hN₁_Pg (by omega) hdrop1)
    · -- Step 2: `Q = 16` packing on `N₁` -> hub `x₂ ∈ N₁` with `18225 * W.card < 268435456 * N₂.card`.
      have hN₁_pos : 1 ≤ N₁.card := by omega
      rcases greedy_highCoverage_indepDrop_or_disjoint_indepPacking G hN₁_pos
          (Q := 16) (k := k_78) (by decide) (by dsimp only [k_78]; omega) with
        ⟨U_rem₂, hU2_N1, _, hN1_16U2, hU2_ind⟩ |
        ⟨T₂, J₂, hT₂_pos, hJ₂_disj, h15N1_16J₂, hJ₂_props⟩
      · have h8_7 : 8 * subIndepNum G U_rem₂ ≤ 7 * a := by
          change subIndepNum G U_rem₂ ≤ (7 * a) / 8 + 1 - 1 at hU2_ind; omega
        exact Or.inl (hclose16384 (hU2_N1.trans hN₁_Pg) (by omega) h8_7)
      · have hUJ₂_Pg : Finset.univ.biUnion J₂ ⊆ P_good :=
          (Finset.biUnion_subset.mpr (fun t _ => (hJ₂_props t).1)).trans hN₁_Pg
        have hco2 := hcoSparse_of_192 hUJ₂_Pg (by omega)
        obtain ⟨u₂, x₂, S₂, B₂, hx₂, _, _, h9_512_2, hsub_N2, _, _⟩ :=
          coSparse_sevenEighthsPacking_forces_hubPinning hfree hT₂_pos (by omega)
            (fun t => (hJ₂_props t).1) hJ₂_disj (fun t => (hJ₂_props t).2.1)
            (fun t => (hJ₂_props t).2.2) hco2
        let N₂ := P_good.filter (fun w => G.Adj x₁ w ∧ G.Adj x₂ w)
        have hx₂_N1 : x₂ ∈ N₁ := (hJ₂_props u₂).1 hx₂
        have hx₂_Pg : x₂ ∈ P_good := (Finset.mem_filter.mp hx₂_N1).1
        have hadj_12 : G.Adj x₁ x₂ := (Finset.mem_filter.mp hx₂_N1).2
        have hN2_eq : N₁.filter (fun w => G.Adj x₂ w) = N₂ := by
          ext w
          simp only [N₁, N₂, Finset.mem_filter]
          tauto
        have hN₂_Pg : N₂ ⊆ P_good := Finset.filter_subset _ P_good
        have hN₂_ge : (S₂.biUnion B₂).card ≤ N₂.card := by
          rw [← hN2_eq]; exact Finset.card_le_card hsub_N2
        have h18225_W : 18225 * W.card < 268435456 * N₂.card := by omega
        have h14729_W : W.card < 14729 * N₂.card := by omega
        by_cases hdrop2 : 8 * subIndepNum G N₂ ≤ 7 * a
        · exact Or.inl (hclose16384 hN₂_Pg h14729_W hdrop2)
        · right
          have hclq2 : 2 + subCliqueNum G N₂ ≤ subCliqueNum G P_good := by
            obtain ⟨C, hC_N₂, hC_clq, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G N₂
            have hx₂_not_C : x₂ ∉ C :=
              fun h => G.loopless.irrefl x₂ (Finset.mem_filter.mp (hC_N₂ h)).2.2
            have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h => G.loopless.irrefl x₁ (h ▸ hadj_12)
            have hx₁_not_C : x₁ ∉ C :=
              fun h => G.loopless.irrefl x₁ (Finset.mem_filter.mp (hC_N₂ h)).2.1
            have hx₁_not_ins : x₁ ∉ insert x₂ C := by
              simp only [Finset.mem_insert, not_or]
              exact ⟨hx₁_ne_x₂, hx₁_not_C⟩
            have hins2_Pg : insert x₁ (insert x₂ C) ⊆ P_good :=
              Finset.insert_subset_iff.mpr ⟨hx₁_Pg,
                Finset.insert_subset_iff.mpr ⟨hx₂_Pg, hC_N₂.trans hN₂_Pg⟩⟩
            have hins2_clq : G.IsClique ((insert x₁ (insert x₂ C) : Finset V) : Set V) := by
              intro y₁ hy₁ y₂ hy₂ hne
              rcases Finset.mem_insert.mp hy₁ with rfl | hy₁' <;>
                rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
              · exact (hne rfl).elim
              · rcases Finset.mem_insert.mp hy₂' with rfl | hy₂C
                · exact hadj_12
                · exact (Finset.mem_filter.mp (hC_N₂ hy₂C)).2.1
              · rcases Finset.mem_insert.mp hy₁' with rfl | hy₁C
                · exact hadj_12.symm
                · exact (Finset.mem_filter.mp (hC_N₂ hy₁C)).2.1.symm
              · rcases Finset.mem_insert.mp hy₁' with rfl | hy₁C <;>
                  rcases Finset.mem_insert.mp hy₂' with rfl | hy₂C
                · exact (hne rfl).elim
                · exact (Finset.mem_filter.mp (hC_N₂ hy₂C)).2.2
                · exact (Finset.mem_filter.mp (hC_N₂ hy₁C)).2.2.symm
                · exact hC_clq hy₁C hy₂C hne
            have hle := card_le_subCliqueNum_of_subset hins2_Pg hins2_clq
            rw [Finset.card_insert_of_notMem hx₁_not_ins,
              Finset.card_insert_of_notMem hx₂_not_C, hC_card] at hle
            omega
          refine ⟨x₁, hx₁_Pg, x₂, hx₂_Pg, hadj_12, h18225_W, h14729_W,
            hclq2, Nat.lt_of_not_le hdrop2, fun u hu => ?_⟩
          exact (Finset.card_le_card (Finset.filter_subset_filter _ hN₂_Pg)).trans
            (hPg_4D u (hN₂_Pg hu))

end ClassicalWideDropAndExplosionSection

/-! ## Part 4: Concrete `Fin 16` (`K_{4, 4, 4, 4}`) Two-Step Common-Neighborhood `+2` Hub Witness -/

private def tetrapartite16Graph : SimpleGraph (Fin 16) where
  Adj u v := u.1 / 4 ≠ v.1 / 4
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance instDecidableTetrapartite16Adj : DecidableRel tetrapartite16Graph.Adj :=
  fun u v => by
    change Decidable (u.1 / 4 ≠ v.1 / 4)
    infer_instance

/-- **Concrete `Fin 16` (`K_{4, 4, 4, 4}`) Two-Step Common-Neighborhood `+2` Clique-Jump Witness**:
Certifies an `InducedFree (cycleGraph 6)` complete `4`-partite graph `K_{4, 4, 4, 4}` on `Fin 16`
(`subIndepNum G univ = 4`, `subCliqueNum G univ = 4`) where an adjacent hub pair `(x₁, x₂) = (0, 4)`
has common neighborhood `N₂ = {8, ..., 15}` (`|N₂| = 8`, `subIndepNum G N₂ = 4`) attaining exact
equality `2 + subCliqueNum G N₂ = 2 + 2 = 4 = subCliqueNum G univ`. -/
theorem twoStep_coGoodHub16_witness :
    ∃ (G : SimpleGraph (Fin 16)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      G.Adj 0 4 ∧
      let N₂ := (Finset.univ : Finset (Fin 16)).filter (fun w => G.Adj 0 w ∧ G.Adj 4 w)
      N₂.card = 8 ∧
      subIndepNum G N₂ = 4 ∧
      2 + subCliqueNum G N₂ = subCliqueNum G Finset.univ ∧
      subCliqueNum G Finset.univ = 4 := by
  have hfree : InducedFree (cycleGraph 6) tetrapartite16Graph := by
    refine ⟨fun emb => ?_⟩
    have hn03 : (emb 0).1 / 4 = (emb 3).1 / 4 := by
      by_contra hne
      exact (by decide : ¬ (cycleGraph 6).Adj 0 3) (emb.map_rel_iff.mp hne)
    have hn35 : (emb 3).1 / 4 = (emb 5).1 / 4 := by
      by_contra hne
      exact (by decide : ¬ (cycleGraph 6).Adj 3 5) (emb.map_rel_iff.mp hne)
    have hadj05 : tetrapartite16Graph.Adj (emb 0) (emb 5) :=
      emb.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 5)
    exact hadj05 (hn03.trans hn35)
  let N₂ := (Finset.univ : Finset (Fin 16)).filter
    (fun w => tetrapartite16Graph.Adj 0 w ∧ tetrapartite16Graph.Adj 4 w)
  have hN₂_card : N₂.card = 8 := by decide
  have hind_N₂ : subIndepNum tetrapartite16Graph N₂ = 4 := by
    apply le_antisymm
    · obtain ⟨I, hI_N₂, hI_ind, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum tetrapartite16Graph N₂
      rw [← hI_card]
      by_cases hne : I.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hsub : I ⊆ Finset.univ.filter (fun u : Fin 16 => u.1 / 4 = x₀.1 / 4) := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
          by_cases hux : u = x₀
          · subst hux; rfl
          · by_contra hdiv
            exact hI_ind hu hx₀ hux hdiv
        have hpart4_all :
            ∀ x : Fin 16, (Finset.univ.filter (fun u : Fin 16 => u.1 / 4 = x.1 / 4)).card ≤ 4 := by
          decide
        exact (Finset.card_le_card hsub).trans (hpart4_all x₀)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; decide
    · let I8 : Finset (Fin 16) := Finset.univ.filter (fun u : Fin 16 => u.1 / 4 = 2)
      have hind : tetrapartite16Graph.IsIndepSet (I8 : Set (Fin 16)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hsub : I8 ⊆ N₂ := by decide
      have hle := card_le_subIndepNum_of_subset hsub hind
      have hc : I8.card = 4 := by decide
      omega
  have hclq_N₂ : subCliqueNum tetrapartite16Graph N₂ = 2 := by
    apply le_antisymm
    · obtain ⟨C, hC_N₂, hC_clq, hC_card⟩ :=
        exists_isClique_card_eq_subCliqueNum tetrapartite16Graph N₂
      rw [← hC_card]
      let bit2 : Fin 16 → Fin 2 := fun u => ⟨if u.1 / 4 = 2 then 0 else 1, by split_ifs <;> decide⟩
      have hN₂_div : ∀ x : Fin 16, x ∈ N₂ → x.1 / 4 = 2 ∨ x.1 / 4 = 3 := by decide
      have hinj : Set.InjOn bit2 (C : Set (Fin 16)) := by
        intro x hx y hy hbit
        have hxN : x.1 / 4 = 2 ∨ x.1 / 4 = 3 := hN₂_div x (hC_N₂ hx)
        have hyN : y.1 / 4 = 2 ∨ y.1 / 4 = 3 := hN₂_div y (hC_N₂ hy)
        have hsame : x.1 / 4 = y.1 / 4 := by
          have hv := congrArg Fin.val hbit
          dsimp only [bit2] at hv
          rcases hxN with hx2 | hx3 <;> rcases hyN with hy2 | hy3 <;> simp_all
        by_contra hne
        exact hC_clq hx hy hne hsame
      calc C.card = (C.image bit2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 := by simp
    · let C2 : Finset (Fin 16) := Finset.univ.filter (fun u : Fin 16 => u.1 = 8 ∨ u.1 = 12)
      have hclq : tetrapartite16Graph.IsClique (C2 : Set (Fin 16)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hsub : C2 ⊆ N₂ := by decide
      have hle := card_le_subCliqueNum_of_subset hsub hclq
      have hc : C2.card = 2 := by decide
      omega
  have hclq_univ : subCliqueNum tetrapartite16Graph Finset.univ = 4 := by
    apply le_antisymm
    · obtain ⟨C, _, hC_clq, hC_card⟩ :=
        exists_isClique_card_eq_subCliqueNum tetrapartite16Graph Finset.univ
      rw [← hC_card]
      let div4 : Fin 16 → Fin 4 := fun u => ⟨u.1 / 4, by omega⟩
      have hinj : Set.InjOn div4 (C : Set (Fin 16)) := by
        intro x hx y hy hdiv
        by_contra hne
        exact hC_clq hx hy hne (congrArg Fin.val hdiv)
      calc C.card = (C.image div4).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 4 := by simp
    · let C4 : Finset (Fin 16) :=
        Finset.univ.filter (fun u : Fin 16 => u.1 = 0 ∨ u.1 = 4 ∨ u.1 = 8 ∨ u.1 = 12)
      have hclq : tetrapartite16Graph.IsClique (C4 : Set (Fin 16)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hle := card_le_subCliqueNum_of_subset (Finset.subset_univ C4) hclq
      have hc : C4.card = 4 := by decide
      omega
  have hsum : 2 + subCliqueNum tetrapartite16Graph N₂ =
      subCliqueNum tetrapartite16Graph Finset.univ := by
    rw [hclq_N₂, hclq_univ]
  exact ⟨tetrapartite16Graph, instDecidableTetrapartite16Adj, hfree, by decide,
    hN₂_card, hind_N₂, hsum, hclq_univ⟩

end TruthMines.ErdosHajnal
