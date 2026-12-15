/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6SingleLayerAndScaleFreePacking

/-!
# Co-Degenerate `P_star` Turán Polynomial-Sliver Lock, Single-Layer `L_2` Fiber-Edge `C_5` / Anticomplete-Blockade Structure, and Persistence Closure for Single-Forbidden `C_6`

This module sharpens both regimes of `C6SingleLayerAndScaleFreePacking.lean`:

1. **Co-Degenerate `P_star` Turán Scale-Free Complete Blockade & Active-Node Polynomial-Sliver Lock**
   (`scaleFree_completeBlockade_of_coDegenerate_indepPacking_of_inducedFree_cycleGraph_six`,
   `activeNode_coDegenerate_turanBlockade_or_sliver_of_inducedFree_cycleGraph_six`):
   * Applies Turán multi-block aggregation directly on the `D_star`-co-degenerate half-core
     `P_star ⊆ W` (`E_non(P_star) ≤ 2 * D_star * P_star.card`, bypassing any high non-edge density
     inside `W \ P_star`), closing `(W.card : ℝ) ^ c ≤ ∑_{s : Fin r} |D'_s|^c` whenever
     `32 * r ^ 3 * (2 * D_star * P_star.card - T * k * (k - 1)) ≤ T ^ 2 * (k ^ 2 + 1)`.
   * Proves `2 * r ≤ T` **automatically** on every active node `W` (`2097152 ≤ M₁ ≤ W.card`,
     `0 < c ≤ 1 / 512`, `2 * c ≤ E`) at `r := max 2 ⌈4^c (|W| / k)^c⌉`, pinning every surviving
     active node across **both** regimes into the polynomial sliver
     `W.card < 1024 * r ^ 3 * D_star` and
     `(W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c) < 128000 * (D_star : ℝ)`.
2. **Superadditive Blockade Sums, Primal `L_2(u₀)` Fiber-Edge `C_5` vs. `5`-Hole-Free Anticomplete
    Fibers & Common-Neighbor `C_6` Exclusion, and Dual `L_2^{Gᶜ}(r_star)` Clique Step**
   (`subIndepNum_sum_le_of_isAnticompleteBlockade`, `subCliqueNum_sum_le_of_isCompleteBlockade`,
   `bfs_layerTwo_cover_and_indepStep`, `bfs_layerTwo_privateEdge_hasInducedC5`,
   `bfs_layerTwo_fiveHoleFree_isAnticompleteBlockade_privateFibers`,
   `bfs_layerTwo_nonedge_commonNbr_subset_union_of_inducedFree_cycleGraph_six`,
   `coBfs_layerTwo_subset_neighbors_and_cliqueStep`):
   * Proves `∑_i α(B_i) ≤ α(U)` for `IsAnticompleteBlockade` and `∑_i ω(B_i) ≤ ω(U)` for
     `IsCompleteBlockade`.
   * Proves that inside `bfsLayer G U' {u₀} 2`, every edge between private `L_2`-fibers of
     non-adjacent `y₁, y₂ ∈ L_1(u₀)` creates an induced `C_5` `(u₀, y₁, z₁, z₂, y₂)` in
     `B_2({u₀})`, so when `B_2({u₀})` is `5`-hole-free, private `L_2`-fibers of any independent
     probe `I : Fin k → V` in `L_1(u₀)` form an **exact `k`-block anticomplete blockade** with
     `(∑_i α(Priv_i)) + 1 ≤ α(U')`; unconditionally in `InducedFree (cycleGraph 6) G`, common
     `L_2`-neighbors of non-adjacent private vertices `z₁ ≁ z₂` lie inside `N(y₁) ∪ N(y₂)`.
   * Proves `bfsLayer Gᶜ U_co {r_star} 2 ⊆ N_G(r_star) ∩ U_co`, forcing
     `1 + subCliqueNum G (bfsLayer Gᶜ U_co {r_star} 2) ≤ subCliqueNum G U_co`.
3. **Master Turán-Sliver & Single-Layer Persistence Closure + `Fin 33` `5`-Hole-Free Shell Witness**
   (`hasErdosHajnalProperty_cycleGraph_six_of_turanSliver_and_singleLayerFibers_closure`,
   `fiveHoleFree_layerTwo_anticompleteFibers_witness`):
   * Removes the redundant `7 < subCliqueNum H W` bypass from Regime I (`512 * D_star ≤ W.card`),
     closes `(15 / 16)`-independence drops directly on both `bfsLayer Hᶜ U_co {r_star} 2` and
     `bfsLayer H U' {u₀} 2`, and certifies `5`-hole-free single-layer `L_2` concentration
     (`|L_2(0)| = 29 / 33`) with `3`-block anticomplete private fibers on `Fin 33`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Co-Degenerate `P_star` Turán Scale-Free Complete Blockade & Polynomial-Sliver Lock -/

section ClassicalCoDegenerateTuranSection

open Classical

/-- **Scale-Free `r`-Block Complete Blockade on `D_star`-Co-Degenerate Half-Core `P_star ⊆ W`**:
Applies `global_cograph_completeBlockade_of_rebuilt_indepPacking_of_inducedFree_cycleGraph_six`
directly on `P_star ⊆ W` (`∑ u ∈ P_star, nondeg_{P_star}(u) ≤ 2 * D_star * P_star.card`), so high
non-edge density inside `W \ P_star` never obstructs Turán aggregation across `J : Fin T → Finset V`
(`J t ⊆ P_star`). Whenever `32 * r ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1)`
and `(4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤ (r : ℝ) * (k : ℝ) ^ c`, extracts an `r`-block complete blockade
`D' : Fin r → Finset V` inside `P_star ⊆ W` satisfying
`(W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c`. -/
theorem scaleFree_completeBlockade_of_coDegenerate_indepPacking_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W P_star : Finset V} {D_star T k r : ℕ}
    (hPW : P_star ⊆ W)
    (hr : 2 ≤ r) (h2r_le_T : 2 * r ≤ T) (hk : 1 ≤ k)
    {c : ℝ} (hc_pos : 0 < c)
    (hEnon_P :
      (∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ≤
        2 * D_star * P_star.card)
    (J : Fin T → Finset V)
    (hJP : ∀ t : Fin T, J t ⊆ P_star)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hind : ∀ t : Fin T, G.IsIndepSet ((J t) : Set V))
    (hcard : ∀ t : Fin T, (J t).card = k)
    (hEnon_sparse :
      32 * r ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1))
    (hr_scale : (4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤ (r : ℝ) * (k : ℝ) ^ c) :
    ∃ D' : Fin r → Finset V,
      2 ≤ r ∧
      (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
      IsCompleteBlockade G D' ∧
      (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c) := by
  have hEnon_P_sparse :
      32 * r ^ 3 *
        ((∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) -
          T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1) :=
    (Nat.mul_le_mul_left (32 * r ^ 3) (Nat.sub_le_sub_right hEnon_P _)).trans hEnon_sparse
  obtain ⟨D', hD'_props, hD'_comp, _, _, _⟩ :=
    global_cograph_completeBlockade_of_rebuilt_indepPacking_of_inducedFree_cycleGraph_six
      hfree hr h2r_le_T hk J hJP hdisj hind hcard hEnon_P_sparse
  refine ⟨D', hr, fun s => ⟨((hD'_props s).1).trans hPW, (hD'_props s).2.1⟩, hD'_comp, ?_⟩
  have hpt : ∀ s : Fin r, (k : ℝ) ^ c ≤ (4 : ℝ) ^ c * ((D' s).card : ℝ) ^ c := by
    intro s
    have hnat : (k : ℝ) ≤ 4 * ((D' s).card : ℝ) := by
      have : k ≤ 4 * (D' s).card := le_trans (by omega : k ≤ k + 2) (hD'_props s).2.2.2
      exact_mod_cast this
    calc (k : ℝ) ^ c ≤ (4 * ((D' s).card : ℝ)) ^ c :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hnat hc_pos.le
      _ = (4 : ℝ) ^ c * ((D' s).card : ℝ) ^ c :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have h4c_pos : (0 : ℝ) < (4 : ℝ) ^ c := by positivity
  have hmul4 : (4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤
      (4 : ℝ) ^ c * Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c) := by
    calc (4 : ℝ) ^ c * (W.card : ℝ) ^ c
        ≤ (r : ℝ) * (k : ℝ) ^ c := hr_scale
      _ = Finset.univ.sum (fun _s : Fin r => (k : ℝ) ^ c) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Finset.univ.sum (fun s : Fin r => (4 : ℝ) ^ c * ((D' s).card : ℝ) ^ c) :=
          Finset.sum_le_sum (fun s _ => hpt s)
      _ = (4 : ℝ) ^ c * Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c) := by
          rw [← Finset.mul_sum]
  exact le_of_mul_le_mul_left hmul4 h4c_pos

/-- **Automatic Active-Node Co-Degenerate Turán Scale-Free Closure vs. Polynomial-Sliver Lock**:
On any active node `W` (`2097152 ≤ M₁`, `16 ≤ a`, `subIndepNum G W ≤ a`, `0 < c ≤ 1 / 4`,
`2 * c ≤ E`, `(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c`) with quarter-core `k`-independent
packing `J : Fin T → Finset V` inside `P_star ⊆ W` (`1 ≤ k ≤ a`, `W.card < 4 * |⋃ J_t|`,
`E_non(P_star) ≤ 2 * D_star * P_star.card`), setting
`r := max 2 (Nat.ceil ((4 : ℝ) ^ c * ((W.card : ℝ) / (k : ℝ)) ^ c))` verifies `2 * r ≤ T`
**automatically**, proving **either**:
1. **Scale-Free `r`-Block Complete Blockade Closing `(W.card : ℝ) ^ c`**, **or**
2. **Turán Polynomial-Sliver Lower Bound on `D_star`**:
   `2 * r ≤ T`, `T ^ 2 * (k ^ 2 + 1) < 32 * r ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1)))`,
   `W.card < 1024 * r ^ 3 * D_star`, **and**
   `(W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c) < 128000 * (D_star : ℝ)`. -/
theorem activeNode_coDegenerate_turanBlockade_or_sliver_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W P_star : Finset V} {M₁ a k D_star T : ℕ} {c E : ℝ}
    (hM₁ : 2097152 ≤ M₁) (ha_pos : 1 ≤ a) (hk_pos : 1 ≤ k) (hk_le_a : k ≤ a)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (h2c_le_E : 2 * c ≤ E)
    (hW_act : (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c)
    (hPW : P_star ⊆ W)
    (hEnon_P :
      (∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ≤
        2 * D_star * P_star.card)
    (J : Fin T → Finset V)
    (hdisj : ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J)
    (hW_cov : W.card < 4 * (Finset.univ.biUnion J).card)
    (hJ_props : ∀ t : Fin T, J t ⊆ P_star ∧ G.IsIndepSet ((J t) : Set V) ∧ (J t).card = k) :
    let r := max 2 (Nat.ceil ((4 : ℝ) ^ c * ((W.card : ℝ) / (k : ℝ)) ^ c))
    (∃ D' : Fin r → Finset V,
      2 ≤ r ∧
      (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
      IsCompleteBlockade G D' ∧
      (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
    (2 * r ≤ T ∧
     T ^ 2 * (k ^ 2 + 1) < 32 * r ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1))) ∧
     W.card < 1024 * r ^ 3 * D_star ∧
     (W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c) < 128000 * (D_star : ℝ)) := by
  intro r
  have ha_ge1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
  have ha_rpow_le : (a : ℝ) ^ (2 * c) ≤ (a : ℝ) ^ E :=
    Real.rpow_le_rpow_of_exponent_le ha_ge1_r h2c_le_E
  have hprod_rpow : ((M₁ * a ^ 2 : ℕ) : ℝ) ^ c < (W.card : ℝ) ^ c := by
    have hcast : ((M₁ * a ^ 2 : ℕ) : ℝ) ^ c = (M₁ : ℝ) ^ c * (a : ℝ) ^ (2 * c) := by
      push_cast
      rw [Real.mul_rpow (Nat.cast_nonneg M₁) (by positivity),
        ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg a)]
      ring_nf
    rw [hcast]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha_rpow_le (by positivity)) hW_act
  have hMa2_lt_W : M₁ * a ^ 2 < W.card := by
    have hlt_r : ((M₁ * a ^ 2 : ℕ) : ℝ) < (W.card : ℝ) :=
      (Real.rpow_lt_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc_pos).mp hprod_rpow
    exact_mod_cast hlt_r
  have hk_le_a2 : k ≤ a ^ 2 := hk_le_a.trans (Nat.le_self_pow (by decide) a)
  have h2097k_lt_W : 2097152 * k < W.card :=
    lt_of_le_of_lt (Nat.mul_le_mul hM₁ hk_le_a2) hMa2_lt_W
  have hW_pos : 1 ≤ W.card := by omega
  have hbiJ_card : (Finset.univ.biUnion J).card = T * k := by
    rw [Finset.card_biUnion hdisj]
    simp [fun t => (hJ_props t).2.2]
  have hW_lt_4Tk : W.card < 4 * (T * k) := by rwa [hbiJ_card] at hW_cov
  have hT_big : 524288 < T := by
    have : 2097152 * k < (4 * T) * k := by linarith
    have hk_lt := Nat.lt_of_mul_lt_mul_right this
    omega
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  let x : ℝ := (W.card : ℝ) / (k : ℝ)
  have hx_ge : (2097152 : ℝ) ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hk_pos_r]
    exact_mod_cast h2097k_lt_W.le
  have hx_lt_4T : x < 4 * (T : ℝ) := by
    dsimp only [x]
    rw [div_lt_iff₀ hk_pos_r]
    have : (W.card : ℝ) < (4 * (T * k) : ℕ) := by exact_mod_cast hW_lt_4Tk
    push_cast at this
    linarith
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith
  have h4c_le4 : (4 : ℝ) ^ c ≤ 4 := by
    calc (4 : ℝ) ^ c ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := Real.rpow_one 4
  -- Bound `x ^ c ≤ x ^ (1 / 2)` and `64 * x ^ (1 / 2) ≤ x` since `64 ^ 2 = 4096 ≤ x`!
  have h64_x12 : 64 * x ^ (1 / 2 : ℝ) ≤ x := by
    have h64_le : (64 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h4096 : ((64 : ℝ) ^ (2 : ℕ)) ≤ x := by norm_num; linarith
      calc (64 : ℝ) = (64 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 64).symm
        _ = (64 : ℝ) ^ (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by norm_num
        _ = ((64 : ℝ) ^ ((2 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_mul (by norm_num) _ _
        _ = ((64 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h4096 (by positivity)
    have hx_split : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    calc 64 * x ^ (1 / 2 : ℝ)
        ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h64_le (by positivity)
      _ = x := hx_split
  have hxc_le_x12 : x ^ c ≤ x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have h2r_le_T : 2 * r ≤ T := by
    have hceil_r : (Nat.ceil ((4 : ℝ) ^ c * x ^ c) : ℝ) ≤ (T : ℝ) / 2 := by
      have h1 : (4 : ℝ) ^ c * x ^ c ≤ 4 * x ^ (1 / 2 : ℝ) :=
        mul_le_mul h4c_le4 hxc_le_x12 (by positivity) (by norm_num)
      have h2 : 4 * x ^ (1 / 2 : ℝ) + 1 ≤ (T : ℝ) / 2 := by
        have hT_r : (524288 : ℝ) < (T : ℝ) := by exact_mod_cast hT_big
        linarith
      have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (4 : ℝ) ^ c * x ^ c)).le
      linarith
    have hceil_nat : 2 * Nat.ceil ((4 : ℝ) ^ c * x ^ c) ≤ T := by
      have : (2 : ℝ) * (Nat.ceil ((4 : ℝ) ^ c * x ^ c) : ℝ) ≤ (T : ℝ) := by linarith
      exact_mod_cast this
    dsimp only [r, x] at *
    omega
  have hr_ge2 : 2 ≤ r := le_max_left 2 _
  have hr_scale : (4 : ℝ) ^ c * (W.card : ℝ) ^ c ≤ (r : ℝ) * (k : ℝ) ^ c := by
    have hle_r : (4 : ℝ) ^ c * x ^ c ≤ (r : ℝ) := by
      calc (4 : ℝ) ^ c * x ^ c
          ≤ (Nat.ceil ((4 : ℝ) ^ c * x ^ c) : ℝ) := Nat.le_ceil _
        _ ≤ (r : ℝ) := by exact_mod_cast le_max_right 2 _
    have hkc_pos : (0 : ℝ) < (k : ℝ) ^ c := Real.rpow_pos_of_pos hk_pos_r c
    have hx_pow : x ^ c = (W.card : ℝ) ^ c / (k : ℝ) ^ c :=
      Real.div_rpow (Nat.cast_nonneg W.card) hk_pos_r.le c
    rw [hx_pow] at hle_r
    have hmul := mul_le_mul_of_nonneg_right hle_r hkc_pos.le
    have hsimp : (4 : ℝ) ^ c * ((W.card : ℝ) ^ c / (k : ℝ) ^ c) * (k : ℝ) ^ c =
        (4 : ℝ) ^ c * (W.card : ℝ) ^ c := by
      field_simp [hkc_pos.ne']
    rwa [hsimp] at hmul
  by_cases hEnon_sparse :
      32 * r ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1))) ≤ T ^ 2 * (k ^ 2 + 1)
  · left
    exact scaleFree_completeBlockade_of_coDegenerate_indepPacking_of_inducedFree_cycleGraph_six
      hfree hPW hr_ge2 h2r_le_T hk_pos hc_pos hEnon_P J
      (fun t => (hJ_props t).1) hdisj (fun t => (hJ_props t).2.1) (fun t => (hJ_props t).2.2)
      hEnon_sparse hr_scale
  · right
    push Not at hEnon_sparse
    have hP_le_W : P_star.card ≤ W.card := Finset.card_le_card hPW
    have h64_gt : T ^ 2 * (k ^ 2 + 1) < 64 * r ^ 3 * D_star * W.card := by
      calc T ^ 2 * (k ^ 2 + 1)
          < 32 * r ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1))) := hEnon_sparse
        _ ≤ 32 * r ^ 3 * (2 * D_star * P_star.card) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ 32 * r ^ 3 * (2 * D_star * W.card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP_le_W)
        _ = 64 * r ^ 3 * D_star * W.card := by ring
    have hW_lt_1024 : W.card < 1024 * r ^ 3 * D_star := by
      have hsq : W.card * W.card < (1024 * r ^ 3 * D_star) * W.card := by
        calc W.card * W.card = W.card ^ 2 := (sq W.card).symm
          _ < (4 * (T * k)) ^ 2 := Nat.pow_lt_pow_left hW_lt_4Tk (by decide)
          _ = 16 * (T ^ 2 * k ^ 2) := by ring
          _ ≤ 16 * (T ^ 2 * (k ^ 2 + 1)) :=
              Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (T ^ 2) (by omega))
          _ < 16 * (64 * r ^ 3 * D_star * W.card) :=
              Nat.mul_lt_mul_of_pos_left h64_gt (by decide)
          _ = (1024 * r ^ 3 * D_star) * W.card := by ring
      exact Nat.lt_of_mul_lt_mul_right hsq
    have hr_le_5xc : (r : ℝ) ≤ 5 * x ^ c := by
      have hxc_ge1 : (1 : ℝ) ≤ x ^ c := Real.one_le_rpow hx_ge1 hc_pos.le
      have h1 : (4 : ℝ) ^ c * x ^ c + 1 ≤ 5 * x ^ c := by
        have : (4 : ℝ) ^ c * x ^ c ≤ 4 * x ^ c :=
          mul_le_mul_of_nonneg_right h4c_le4 (by positivity)
        linarith
      have hceil_le : (Nat.ceil ((4 : ℝ) ^ c * x ^ c) : ℝ) ≤ 5 * x ^ c := by
        have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (4 : ℝ) ^ c * x ^ c)).le
        linarith
      have hmax_r : (r : ℝ) = max (2 : ℝ) (Nat.ceil ((4 : ℝ) ^ c * x ^ c) : ℝ) := by
        dsimp only [r, x]; exact_mod_cast rfl
      rw [hmax_r]
      exact max_le (by linarith) hceil_le
    have hsliver_r : (W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c) < 128000 * (D_star : ℝ) := by
      have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_pos
      have hW_lt_r : (W.card : ℝ) < 1024 * (r : ℝ) ^ (3 : ℕ) * (D_star : ℝ) := by
        exact_mod_cast hW_lt_1024
      have hr3_le : (r : ℝ) ^ (3 : ℕ) ≤ 125 * (x ^ c) ^ (3 : ℕ) := by
        calc (r : ℝ) ^ (3 : ℕ) ≤ (5 * x ^ c) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_5xc 3
          _ = 125 * (x ^ c) ^ (3 : ℕ) := by ring
      have hxc3_eq : (x ^ c) ^ (3 : ℕ) = (W.card : ℝ) ^ (3 * c) / (k : ℝ) ^ (3 * c) := by
        rw [← Real.rpow_natCast (x ^ c) 3, ← Real.rpow_mul (by positivity)]
        have h3 : c * ((3 : ℕ) : ℝ) = 3 * c := by push_cast; ring
        rw [h3]
        exact Real.div_rpow hW_pos_r.le hk_pos_r.le (3 * c)
      have hW_lt_128k : (W.card : ℝ) <
          128000 * ((W.card : ℝ) ^ (3 * c) / (k : ℝ) ^ (3 * c)) * (D_star : ℝ) := by
        calc (W.card : ℝ) < 1024 * (r : ℝ) ^ (3 : ℕ) * (D_star : ℝ) := hW_lt_r
          _ ≤ 1024 * (125 * (x ^ c) ^ (3 : ℕ)) * (D_star : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr3_le (by norm_num)) (Nat.cast_nonneg D_star)
          _ = 128000 * ((W.card : ℝ) ^ (3 * c) / (k : ℝ) ^ (3 * c)) * (D_star : ℝ) := by
              rw [hxc3_eq]; ring
      have hk3c_pos : (0 : ℝ) < (k : ℝ) ^ (3 * c) := Real.rpow_pos_of_pos hk_pos_r (3 * c)
      have hW3c_pos : (0 : ℝ) < (W.card : ℝ) ^ (3 * c) := Real.rpow_pos_of_pos hW_pos_r (3 * c)
      have hW_split : (W.card : ℝ) ^ (1 - 3 * c) * (W.card : ℝ) ^ (3 * c) = (W.card : ℝ) := by
        rw [← Real.rpow_add hW_pos_r, sub_add_cancel, Real.rpow_one]
      have hmul_k := mul_lt_mul_of_pos_right hW_lt_128k hk3c_pos
      have hrhs_eq : 128000 * ((W.card : ℝ) ^ (3 * c) / (k : ℝ) ^ (3 * c)) *
          (D_star : ℝ) * (k : ℝ) ^ (3 * c) =
          (128000 * (D_star : ℝ)) * (W.card : ℝ) ^ (3 * c) := by
        field_simp [hk3c_pos.ne']
      have hmul_k2 : ((W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c)) * (W.card : ℝ) ^ (3 * c) <
          (128000 * (D_star : ℝ)) * (W.card : ℝ) ^ (3 * c) := by
        calc ((W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c)) * (W.card : ℝ) ^ (3 * c)
            = ((W.card : ℝ) ^ (1 - 3 * c) * (W.card : ℝ) ^ (3 * c)) * (k : ℝ) ^ (3 * c) := by ring
          _ = (W.card : ℝ) * (k : ℝ) ^ (3 * c) := by rw [hW_split]
          _ < 128000 * ((W.card : ℝ) ^ (3 * c) / (k : ℝ) ^ (3 * c)) *
                (D_star : ℝ) * (k : ℝ) ^ (3 * c) := hmul_k
          _ = (128000 * (D_star : ℝ)) * (W.card : ℝ) ^ (3 * c) := hrhs_eq
      exact lt_of_mul_lt_mul_right hmul_k2 hW3c_pos.le
    exact ⟨h2r_le_T, hEnon_sparse, hW_lt_1024, hsliver_r⟩

end ClassicalCoDegenerateTuranSection

/-! ## Part 2: Superadditive Blockade Sums, Primal `L_2` Fiber-Edge `C_5` / Anticomplete Blockades, and Dual `L_2^{Gᶜ}` Clique Step -/

section ClassicalLayerTwoFiberStructureSection

open Classical

/-- **Superadditive Independence Bound Across Any `k`-Block Anticomplete Blockade**:
Whenever `B : Fin k → Finset V` satisfies `∀ i, B i ⊆ U` and `IsAnticompleteBlockade G B`,
`(∑ i : Fin k, subIndepNum G (B i)) ≤ subIndepNum G U`. -/
theorem subIndepNum_sum_le_of_isAnticompleteBlockade
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} :
    ∀ {U : Finset V} {B : Fin k → Finset V},
      (∀ i : Fin k, B i ⊆ U) →
      IsAnticompleteBlockade G B →
      (∑ i : Fin k, subIndepNum G (B i)) ≤ subIndepNum G U := by
  induction k with
  | zero =>
    intro U B _ _
    simp
  | succ k ih =>
    intro U B hBU hanti
    let B_tail : Fin k → Finset V := fun i => B i.succ
    let U_tail : Finset V := Finset.univ.biUnion B_tail
    have hUtail_U : U_tail ⊆ U :=
      Finset.biUnion_subset.mpr (fun i _ => hBU i.succ)
    have hpair : IsAnticompletePair G (B 0) U_tail := by
      refine ⟨Finset.disjoint_left.mpr (fun x hx0 hxt => ?_), fun x hx0 y hyt => ?_⟩
      · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxt
        exact Finset.disjoint_left.mp (hanti 0 i.succ (Fin.succ_ne_zero i).symm).1 hx0 hxi
      · obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hyt
        exact (hanti 0 i.succ (Fin.succ_ne_zero i).symm).2 x hx0 y hyi
    have hadd : subIndepNum G (B 0) + subIndepNum G U_tail ≤ subIndepNum G U :=
      subIndepNum_add_le_of_isAnticompletePair G (hBU 0) hUtail_U hpair
    have htail_sub : ∀ i : Fin k, B_tail i ⊆ U_tail :=
      fun i => Finset.subset_biUnion_of_mem B_tail (Finset.mem_univ i)
    have htail_anti : IsAnticompleteBlockade G B_tail :=
      fun i j hij => hanti i.succ j.succ (fun h => hij (Fin.succ_injective k h))
    have hsum_tail := ih htail_sub htail_anti
    rw [Fin.sum_univ_succ]
    exact (Nat.add_le_add_left hsum_tail _).trans hadd

/-- **Superadditive Clique Bound Across Any `k`-Block Complete Blockade**:
Whenever `B : Fin k → Finset V` satisfies `∀ i, B i ⊆ U` and `IsCompleteBlockade G B`,
`(∑ i : Fin k, subCliqueNum G (B i)) ≤ subCliqueNum G U`. -/
theorem subCliqueNum_sum_le_of_isCompleteBlockade
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} {U : Finset V} {B : Fin k → Finset V}
    (hBU : ∀ i : Fin k, B i ⊆ U)
    (hcomp : IsCompleteBlockade G B) :
    (∑ i : Fin k, subCliqueNum G (B i)) ≤ subCliqueNum G U := by
  have hanti_co : IsAnticompleteBlockade Gᶜ B :=
    fun i j hij => (isAnticompletePair_compl_iff G (B i) (B j)).mpr (hcomp i j hij)
  have h := subIndepNum_sum_le_of_isAnticompleteBlockade Gᶜ hBU hanti_co
  simpa only [subIndepNum_compl] using h

/-- **Primal `L_2(u₀)` Root-Anticompleteness, `+1` Independence Step, and `L_1`-Neighborhood Cover**:
For any `u₀ ∈ U'`, `{u₀}` and `bfsLayer G U' {u₀} 2` form an anticomplete pair in `U'`, forcing
`subIndepNum G (bfsLayer G U' {u₀} 2) + 1 ≤ subIndepNum G U'`, and every `z ∈ bfsLayer G U' {u₀} 2`
has at least one neighbor `y ∈ bfsLayer G U' {u₀} 1`. -/
theorem bfs_layerTwo_cover_and_indepStep
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U' : Finset V} {u₀ : V} (hu₀ : u₀ ∈ U') :
    IsAnticompletePair G ({u₀} : Finset V) (bfsLayer G U' {u₀} 2) ∧
    subIndepNum G (bfsLayer G U' {u₀} 2) + 1 ≤ subIndepNum G U' ∧
    bfsLayer G U' {u₀} 2 ⊆
      (bfsLayer G U' {u₀} 1).biUnion
        (fun y => (bfsLayer G U' {u₀} 2).filter (fun z => G.Adj y z)) := by
  have hu₀_B0 : u₀ ∈ iteratedBall G U' {u₀} 0 :=
    (mem_iteratedBall_zero_singleton_iff G hu₀).mpr rfl
  have hu₀_B1 : u₀ ∈ iteratedBall G U' {u₀} 1 :=
    iteratedBall_mono G U' {u₀} (by decide : 0 ≤ 1) hu₀_B0
  have hanti : IsAnticompletePair G ({u₀} : Finset V) (bfsLayer G U' {u₀} 2) := by
    refine ⟨Finset.disjoint_singleton_left.mpr (fun hmem => (Finset.mem_sdiff.mp hmem).2 hu₀_B1),
      fun x hx z hz => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    intro hadj
    have hzU : z ∈ U' := bfsLayer_subset G U' {u₀} 2 hz
    exact (Finset.mem_sdiff.mp hz).2
      ((mem_iteratedBall_one_singleton_iff G hu₀).mpr ⟨hzU, Or.inr hadj⟩)
  have hind : subIndepNum G (bfsLayer G U' {u₀} 2) + 1 ≤ subIndepNum G U' := by
    have h1 := subIndepNum_add_le_of_isAnticompletePair G
      (Finset.singleton_subset_iff.mpr hu₀) (bfsLayer_subset G U' {u₀} 2) hanti
    have hr1 : 1 ≤ subIndepNum G ({u₀} : Finset V) :=
      one_le_subIndepNum (Finset.singleton_nonempty u₀)
    omega
  refine ⟨hanti, hind, ?_⟩
  intro z hz
  obtain ⟨hzB2, hz_notB1⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨_, rfl | hadj0 | ⟨y, hyU, h0y, hyz⟩⟩ := (mem_iteratedBall_two_singleton_iff G hu₀).mp hzB2
  · exact (hz_notB1 hu₀_B1).elim
  · exact (hz_notB1 ((mem_iteratedBall_one_singleton_iff G hu₀).mpr
      ⟨bfsLayer_subset G U' {u₀} 2 hz, Or.inr hadj0⟩)).elim
  · have hy_ne : y ≠ u₀ := fun h => G.loopless.irrefl u₀ (h ▸ h0y)
    have hy_notB0 : y ∉ iteratedBall G U' {u₀} 0 :=
      fun h => hy_ne ((mem_iteratedBall_zero_singleton_iff G hu₀).mp h)
    have hy_L1 : y ∈ bfsLayer G U' {u₀} 1 :=
      Finset.mem_sdiff.mpr
        ⟨(mem_iteratedBall_one_singleton_iff G hu₀).mpr ⟨hyU, Or.inr h0y⟩, hy_notB0⟩
    exact Finset.mem_biUnion.mpr ⟨y, hy_L1, Finset.mem_filter.mpr ⟨hz, hyz⟩⟩

/-- **Primal `L_2` Cross-Private Fiber Edge Forces an Exact Induced `C_5` in `B_2({u₀})`**:
Whenever `y₁, y₂ ∈ bfsLayer G U' {u₀} 1` are non-adjacent (`¬ G.Adj y₁ y₂`) and
`z₁, z₂ ∈ bfsLayer G U' {u₀} 2` satisfy `G.Adj y₁ z₁`, `¬ G.Adj y₂ z₁`, `¬ G.Adj y₁ z₂`,
`G.Adj y₂ z₂`, and `G.Adj z₁ z₂`, the `5`-tuple `(u₀, y₁, z₁, z₂, y₂)` forms an **induced `C_5`
inside `iteratedBall G U' {u₀} 2`**. -/
theorem bfs_layerTwo_privateEdge_hasInducedC5
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U' : Finset V} {u₀ y₁ y₂ z₁ z₂ : V}
    (hu₀ : u₀ ∈ U')
    (hy₁ : y₁ ∈ bfsLayer G U' {u₀} 1) (hy₂ : y₂ ∈ bfsLayer G U' {u₀} 1)
    (hnot_y12 : ¬ G.Adj y₁ y₂)
    (hz₁ : z₁ ∈ bfsLayer G U' {u₀} 2) (hz₂ : z₂ ∈ bfsLayer G U' {u₀} 2)
    (hy₁z₁ : G.Adj y₁ z₁) (hy₂z₁ : ¬ G.Adj y₂ z₁)
    (hy₁z₂ : ¬ G.Adj y₁ z₂) (hy₂z₂ : G.Adj y₂ z₂)
    (hz₁z₂ : G.Adj z₁ z₂) :
    HasInducedC5 G (iteratedBall G U' {u₀} 2) := by
  have hu₀_B2 : u₀ ∈ iteratedBall G U' {u₀} 2 :=
    iteratedBall_mono G U' {u₀} (by decide : 0 ≤ 2)
      ((mem_iteratedBall_zero_singleton_iff G hu₀).mpr rfl)
  have hy₁_B2 : y₁ ∈ iteratedBall G U' {u₀} 2 :=
    iteratedBall_mono G U' {u₀} (by decide : 1 ≤ 2) (bfsLayer_subset_iteratedBall G U' {u₀} 1 hy₁)
  have hy₂_B2 : y₂ ∈ iteratedBall G U' {u₀} 2 :=
    iteratedBall_mono G U' {u₀} (by decide : 1 ≤ 2) (bfsLayer_subset_iteratedBall G U' {u₀} 1 hy₂)
  have hz₁_B2 : z₁ ∈ iteratedBall G U' {u₀} 2 := bfsLayer_subset_iteratedBall G U' {u₀} 2 hz₁
  have hz₂_B2 : z₂ ∈ iteratedBall G U' {u₀} 2 := bfsLayer_subset_iteratedBall G U' {u₀} 2 hz₂
  have hu₀_y₁ : G.Adj u₀ y₁ := by
    obtain ⟨hy₁_B1, hy₁_not0⟩ := Finset.mem_sdiff.mp hy₁
    obtain ⟨_, rfl | hadj⟩ := (mem_iteratedBall_one_singleton_iff G hu₀).mp hy₁_B1
    · exact (hy₁_not0 ((mem_iteratedBall_zero_singleton_iff G hu₀).mpr rfl)).elim
    · exact hadj
  have hu₀_y₂ : G.Adj u₀ y₂ := by
    obtain ⟨hy₂_B1, hy₂_not0⟩ := Finset.mem_sdiff.mp hy₂
    obtain ⟨_, rfl | hadj⟩ := (mem_iteratedBall_one_singleton_iff G hu₀).mp hy₂_B1
    · exact (hy₂_not0 ((mem_iteratedBall_zero_singleton_iff G hu₀).mpr rfl)).elim
    · exact hadj
  obtain ⟨hanti0, _, _⟩ := bfs_layerTwo_cover_and_indepStep G hu₀
  have hnot_0z₁ : ¬ G.Adj u₀ z₁ := hanti0.2 u₀ (Finset.mem_singleton_self u₀) z₁ hz₁
  have hnot_0z₂ : ¬ G.Adj u₀ z₂ := hanti0.2 u₀ (Finset.mem_singleton_self u₀) z₂ hz₂
  exact ⟨u₀, hu₀_B2, y₁, hy₁_B2, z₁, hz₁_B2, z₂, hz₂_B2, y₂, hy₂_B2,
    hu₀_y₁, hy₁z₁, hz₁z₂, hy₂z₂.symm, hu₀_y₂.symm,
    hnot_0z₁, hnot_0z₂, hy₁z₂, hnot_y12, fun h => hy₂z₁ h.symm⟩

/-- **`5`-Hole-Free `2`-Ball Forces Pairwise-Anticomplete Private `L_2`-Fibers & Additive `α`-Sum**:
Whenever `¬ HasInducedC5 G (iteratedBall G U' {u₀} 2)` (`u₀ ∈ U'`), for **every** pairwise
non-adjacent probe `I : Fin k → V` inside `bfsLayer G U' {u₀} 1`, the private `L_2`-fibers
`Priv i := (bfsLayer G U' {u₀} 2).filter (fun z => G.Adj (I i) z ∧ ∀ j : Fin k, j ≠ i → ¬ G.Adj (I j) z)`
form an **exact `k`-block anticomplete blockade** `IsAnticompleteBlockade G Priv` satisfying
`(∑ i : Fin k, subIndepNum G (Priv i)) + 1 ≤ subIndepNum G U'`. -/
theorem bfs_layerTwo_fiveHoleFree_isAnticompleteBlockade_privateFibers
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U' : Finset V} {u₀ : V} (hu₀ : u₀ ∈ U')
    (hno_c5 : ¬ HasInducedC5 G (iteratedBall G U' {u₀} 2))
    {k : ℕ} (I : Fin k → V)
    (hI_L1 : ∀ i : Fin k, I i ∈ bfsLayer G U' {u₀} 1)
    (hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j)) :
    let Priv : Fin k → Finset V := fun i =>
      (bfsLayer G U' {u₀} 2).filter
        (fun z => G.Adj (I i) z ∧ ∀ j : Fin k, j ≠ i → ¬ G.Adj (I j) z)
    IsAnticompleteBlockade G Priv ∧
    (∑ i : Fin k, subIndepNum G (Priv i)) + 1 ≤ subIndepNum G U' := by
  intro Priv
  have hanti : IsAnticompleteBlockade G Priv := by
    intro i₁ i₂ hne
    refine ⟨Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_), fun z₁ hz1 z₂ hz2 hadj => ?_⟩
    · exact ((Finset.mem_filter.mp hz2).2.2 i₁ hne) (Finset.mem_filter.mp hz1).2.1
    · obtain ⟨hz1_L2, hi1_z1, hpriv1⟩ := Finset.mem_filter.mp hz1
      obtain ⟨hz2_L2, hi2_z2, hpriv2⟩ := Finset.mem_filter.mp hz2
      exact hno_c5 (bfs_layerTwo_privateEdge_hasInducedC5 G hu₀
        (hI_L1 i₁) (hI_L1 i₂) (hI_ind i₁ i₂ hne) hz1_L2 hz2_L2
        hi1_z1 (hpriv1 i₂ hne.symm) (hpriv2 i₁ hne) hi2_z2 hadj)
  obtain ⟨_, hind_L2, _⟩ := bfs_layerTwo_cover_and_indepStep G hu₀
  have hsum_L2 : (∑ i : Fin k, subIndepNum G (Priv i)) ≤ subIndepNum G (bfsLayer G U' {u₀} 2) :=
    subIndepNum_sum_le_of_isAnticompleteBlockade G (fun _ => Finset.filter_subset _ _) hanti
  exact ⟨hanti, (Nat.add_le_add_right hsum_L2 1).trans hind_L2⟩

/-- **Unconditional Primal `L_2` Common-Neighbor Inclusion Across Non-Adjacent Private Vertices**:
In any `InducedFree (cycleGraph 6)` graph `G` (even when `B_2({u₀})` contains induced `C_5`'s), for
any non-adjacent `y₁, y₂ ∈ bfsLayer G U' {u₀} 1` (`¬ G.Adj y₁ y₂`) and any non-adjacent
`z₁, z₂ ∈ bfsLayer G U' {u₀} 2` (`¬ G.Adj z₁ z₂`) with `G.Adj y₁ z₁`, `¬ G.Adj y₂ z₁`,
`¬ G.Adj y₁ z₂`, and `G.Adj y₂ z₂`, **every** common `L_2`-neighbor `w ∈ bfsLayer G U' {u₀} 2` of
`z₁` and `z₂` satisfies `G.Adj y₁ w ∨ G.Adj y₂ w` (otherwise `(u₀, y₁, z₁, w, z₂, y₂)` is an
induced `C_6`). -/
theorem bfs_layerTwo_nonedge_commonNbr_subset_union_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U' : Finset V} {u₀ y₁ y₂ z₁ z₂ w : V}
    (hu₀ : u₀ ∈ U')
    (hy₁ : y₁ ∈ bfsLayer G U' {u₀} 1) (hy₂ : y₂ ∈ bfsLayer G U' {u₀} 1)
    (hnot_y12 : ¬ G.Adj y₁ y₂)
    (hz₁ : z₁ ∈ bfsLayer G U' {u₀} 2) (hz₂ : z₂ ∈ bfsLayer G U' {u₀} 2)
    (hw : w ∈ bfsLayer G U' {u₀} 2)
    (hy₁z₁ : G.Adj y₁ z₁) (hy₂z₁ : ¬ G.Adj y₂ z₁)
    (hy₁z₂ : ¬ G.Adj y₁ z₂) (hy₂z₂ : G.Adj y₂ z₂)
    (hnot_z12 : ¬ G.Adj z₁ z₂)
    (hz₁w : G.Adj z₁ w) (hz₂w : G.Adj z₂ w) :
    G.Adj y₁ w ∨ G.Adj y₂ w := by
  by_contra hneither
  push Not at hneither
  obtain ⟨hnot_y₁w, hnot_y₂w⟩ := hneither
  have hu₀_y₁ : G.Adj u₀ y₁ := by
    obtain ⟨hy₁_B1, hy₁_not0⟩ := Finset.mem_sdiff.mp hy₁
    obtain ⟨_, rfl | hadj⟩ := (mem_iteratedBall_one_singleton_iff G hu₀).mp hy₁_B1
    · exact (hy₁_not0 ((mem_iteratedBall_zero_singleton_iff G hu₀).mpr rfl)).elim
    · exact hadj
  have hu₀_y₂ : G.Adj u₀ y₂ := by
    obtain ⟨hy₂_B1, hy₂_not0⟩ := Finset.mem_sdiff.mp hy₂
    obtain ⟨_, rfl | hadj⟩ := (mem_iteratedBall_one_singleton_iff G hu₀).mp hy₂_B1
    · exact (hy₂_not0 ((mem_iteratedBall_zero_singleton_iff G hu₀).mpr rfl)).elim
    · exact hadj
  obtain ⟨hanti0, _, _⟩ := bfs_layerTwo_cover_and_indepStep G hu₀
  have hnot_0z₁ : ¬ G.Adj u₀ z₁ := hanti0.2 u₀ (Finset.mem_singleton_self u₀) z₁ hz₁
  have hnot_0z₂ : ¬ G.Adj u₀ z₂ := hanti0.2 u₀ (Finset.mem_singleton_self u₀) z₂ hz₂
  have hnot_0w : ¬ G.Adj u₀ w := hanti0.2 u₀ (Finset.mem_singleton_self u₀) w hw
  -- `(u₀, y₁, z₁, w, z₂, y₂)` is an induced `C_6` in `G`!
  exact not_inducedCycleSix_of_inducedFree_cycleGraph_six hfree
    hu₀_y₁ hy₁z₁ hz₁w hz₂w.symm hy₂z₂.symm hu₀_y₂.symm
    hnot_0z₁ hnot_0w hnot_0z₂ hnot_y₁w hy₁z₂ hnot_y12
    hnot_z12 (fun h => hy₂z₁ h.symm) (fun h => hnot_y₂w h.symm)

/-- **Dual Co-BFS `L_2^{Gᶜ}(r_star)` Pivot-Adjacency, `+1` Clique Step, and Non-Edge Trace Cover**:
Around any `r_star ∈ U_co`, **every** vertex `z ∈ bfsLayer Gᶜ U_co {r_star} 2` is **`G`-adjacent to
`r_star`** (`bfsLayer Gᶜ U_co {r_star} 2 ⊆ U_co.filter (fun w => G.Adj r_star w)`), forcing
`1 + subCliqueNum G (bfsLayer Gᶜ U_co {r_star} 2) ≤ subCliqueNum G U_co`, and every
`z ∈ bfsLayer Gᶜ U_co {r_star} 2` belongs to the `G`-non-neighborhood of some
`y ∈ bfsLayer Gᶜ U_co {r_star} 1` (`r_star ≠ y ∧ ¬ G.Adj r_star y`). -/
theorem coBfs_layerTwo_subset_neighbors_and_cliqueStep
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U_co : Finset V} {r_star : V} (hr : r_star ∈ U_co) :
    bfsLayer Gᶜ U_co {r_star} 2 ⊆ U_co.filter (fun w => G.Adj r_star w) ∧
    1 + subCliqueNum G (bfsLayer Gᶜ U_co {r_star} 2) ≤ subCliqueNum G U_co ∧
    (∀ y ∈ bfsLayer Gᶜ U_co {r_star} 1, r_star ≠ y ∧ ¬ G.Adj r_star y) ∧
    bfsLayer Gᶜ U_co {r_star} 2 ⊆
      (bfsLayer Gᶜ U_co {r_star} 1).biUnion
        (fun y => (bfsLayer Gᶜ U_co {r_star} 2).filter (fun z => y ≠ z ∧ ¬ G.Adj y z)) := by
  have hsub_nbr : bfsLayer Gᶜ U_co {r_star} 2 ⊆ U_co.filter (fun w => G.Adj r_star w) := by
    intro z hz
    have hzU : z ∈ U_co := bfsLayer_subset Gᶜ U_co {r_star} 2 hz
    obtain ⟨_, hz_notB1⟩ := Finset.mem_sdiff.mp hz
    have hne : r_star ≠ z := by
      intro heq
      subst heq
      exact hz_notB1 (iteratedBall_mono Gᶜ U_co {r_star} (by decide : 0 ≤ 1)
        ((mem_iteratedBall_zero_singleton_iff Gᶜ hr).mpr rfl))
    have hadj : G.Adj r_star z := by
      by_contra hnot
      exact hz_notB1 ((mem_iteratedBall_one_singleton_iff Gᶜ hr).mpr ⟨hzU, Or.inr ⟨hne, hnot⟩⟩)
    exact Finset.mem_filter.mpr ⟨hzU, hadj⟩
  have hcl_step : 1 + subCliqueNum G (bfsLayer Gᶜ U_co {r_star} 2) ≤ subCliqueNum G U_co := by
    have hmono : subCliqueNum G (bfsLayer Gᶜ U_co {r_star} 2) ≤
        subCliqueNum G (U_co.filter (fun w => G.Adj r_star w)) := subCliqueNum_mono hsub_nbr
    have hpiv := subCliqueNum_neighbors_add_one_le G hr
    omega
  have hL1_nonedge : ∀ y ∈ bfsLayer Gᶜ U_co {r_star} 1, r_star ≠ y ∧ ¬ G.Adj r_star y := by
    intro y hy
    obtain ⟨hy_B1, hy_not0⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨_, rfl | hadj_co⟩ := (mem_iteratedBall_one_singleton_iff Gᶜ hr).mp hy_B1
    · exact (hy_not0 ((mem_iteratedBall_zero_singleton_iff Gᶜ hr).mpr rfl)).elim
    · exact ⟨hadj_co.1, hadj_co.2⟩
  obtain ⟨_, _, hcov_co⟩ := bfs_layerTwo_cover_and_indepStep Gᶜ hr
  refine ⟨hsub_nbr, hcl_step, hL1_nonedge, ?_⟩
  intro z hz
  obtain ⟨y, hyL1, hz_f⟩ := Finset.mem_biUnion.mp (hcov_co hz)
  obtain ⟨_, hadj_co⟩ := Finset.mem_filter.mp hz_f
  exact Finset.mem_biUnion.mpr ⟨y, hyL1, Finset.mem_filter.mpr ⟨hz, hadj_co.1, hadj_co.2⟩⟩

end ClassicalLayerTwoFiberStructureSection

/-! ## Part 3: Master Turán-Sliver & Single-Layer Persistence Closure and `Fin 33` `5`-Hole-Free Witness -/

section ClassicalTuranSliverMasterSection

open Classical

/-- **Master Turán-Sliver & Single-Layer `L_2` Persistence Closure for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Upgrades `hasErdosHajnalProperty_cycleGraph_six_of_singleLayerTwo_and_multiSlice_closure` across
every surviving active node `W` (`32 ≤ K₀`, `(4 * 2 ^ 256) ^ 2 ≤ M₁`, `0 < c ≤ 1 / 512`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`, `(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`):
* **Universal Active-Node Turán Sliver**: every surviving active node `W` satisfies `256 ≤ a`,
  `2 * r_T ≤ T` (`r_T := max 2 ⌈4^c (|W| / k)^c⌉`),
  `T ^ 2 * (k ^ 2 + 1) < 32 * r_T ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1)))`,
  `W.card < 1024 * r_T ^ 3 * D_star`, and
  `(W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c) < 128000 * (D_star : ℝ)`.
* **Regime I (`512 * D_star ≤ W.card`)**: eliminates the redundant `7 < subCliqueNum H W` bypass
  completely and closes `(15 / 16)`-independence drops on `bfsLayer Hᶜ U_co {r_star} 2`, leaving
  **only** (a) the `> |W| / 32` `B_1^{Hᶜ}({r_star})`-complete outer split `Out₂` or (b) single-co-layer
  concentration `3 * U_co.card < 4 * (bfsLayer Hᶜ U_co {r_star} 2).card` with
  `1 + subCliqueNum H (bfsLayer Hᶜ U_co {r_star} 2) ≤ subCliqueNum H W` **and**
  `15 * a < 16 * subIndepNum H (bfsLayer Hᶜ U_co {r_star} 2)`.
* **Regime II (`W.card < 512 * D_star`)**: supplies the `> |W| / 4096` anchored multi-slice
  rebuilding/chain-drop packing on `S_star` together with `(15 / 16)`-persistent single-layer
  `bfsLayer H U' {u₀} 2` (`subIndepNum H (bfsLayer H U' {u₀} 2) + 1 ≤ a` and
  `15 * a < 16 * subIndepNum H (bfsLayer H U' {u₀} 2)`), outer split, cross-`2`-ball rebuilding, or
  `> 1 / 128` dense pivot. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_turanSliver_and_singleLayerFibers_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 32 ≤ K₀)
    (hM₁ : (4 * 2 ^ 256) ^ 2 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 512)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hclose :
      let δ : ℝ := min (1 / 4) (c / (2 * E))
      ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        InducedFree (cycleGraph 6) H →
        (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B) →
        HasInducedP4 H (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) H →
        ∀ W : Finset (Fin m), M₁ ≤ W.card →
          let a := subIndepNum H W
          256 ≤ a →
          (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c →
          (¬ ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
            W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B) →
          let k := Nat.floor ((15 / 16 : ℝ) * (a : ℝ)) + 1
          let r_T := max 2 (Nat.ceil ((4 : ℝ) ^ c * ((W.card : ℝ) / (k : ℝ)) ^ c))
          ∀ (D_star T : ℕ) (P_star S_star : Finset (Fin m)) (J : Fin T → Finset (Fin m)),
            1 ≤ D_star → 2 * r_T ≤ T →
            P_star ⊆ W → W.card ≤ 2 * P_star.card →
            W.card ≤ 2 * (D_star + 1) * subCliqueNum H W →
            (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card)) ≤
              2 * D_star * P_star.card →
            T ^ 2 * (k ^ 2 + 1) <
              32 * r_T ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1))) →
            W.card < 1024 * r_T ^ 3 * D_star →
            (W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c) < 128000 * (D_star : ℝ) →
            S_star ⊆ W → W.card < 2 * S_star.card →
            (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card) →
            ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
            W.card < 4 * (Finset.univ.biUnion J).card →
            (∀ t : Fin T, J t ⊆ P_star ∧ H.IsIndepSet ((J t) : Set (Fin m)) ∧ (J t).card = k) →
            (Finset.univ.offDiag.sum (fun p => bipNonedges H (J p.1) (J p.2))) +
              T * (k * (k - 1)) ≤ 2 * D_star * P_star.card →
            (∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₁ →
              (hardConflictGraph H k J).Adj u₁ u₂ →
              (hardConflictGraph H k J).Adj u₂ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₃ →
              (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃) →
            (∀ u : Fin 6 → Fin T, Function.Injective u →
              ¬ ((∀ i j : Fin 6, (cycleGraph 6).Adj i j →
                    ¬ (modConflictGraph H k J).Adj (u i) (u j)) ∧
                 (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
                    (hardConflictGraph H k J).Adj (u i) (u j)))) →
            ((512 * D_star ≤ W.card ∧
              ∃ (U_co C_co P_clq : Finset (Fin m)) (r_star : Fin m),
                C_co ⊆ U_co ∧ U_co ⊆ P_star ∧
                W.card < 4 * U_co.card ∧ 7 * U_co.card < 8 * C_co.card ∧
                (∀ u ∈ U_co,
                  32 * (U_co.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card < U_co.card) ∧
                IsCompletePair H C_co (U_co \ C_co) ∧
                P_clq ⊆ C_co ∧ r_star ∈ P_clq ∧
                1 ≤ P_clq.card ∧ P_clq.card ≤ subCliqueNum H W ∧
                H.IsClique (P_clq : Set (Fin m)) ∧
                ((P_clq : Set (Fin m)).PairwiseDisjoint
                  (fun u => iteratedBall Hᶜ U_co {u} 1)) ∧
                C_co ⊆ P_clq.biUnion (fun u => iteratedBall Hᶜ U_co {u} 2) ∧
                C_co.card ≤ subCliqueNum H W * (iteratedBall Hᶜ U_co {r_star} 2).card ∧
                ((W.card < 32 * (U_co \ iteratedBall Hᶜ U_co {r_star} 2).card ∧
                  IsCompletePair H (iteratedBall Hᶜ U_co {r_star} 1)
                    (U_co \ iteratedBall Hᶜ U_co {r_star} 2) ∧
                  subCliqueNum H (iteratedBall Hᶜ U_co {r_star} 1) +
                    subCliqueNum H (U_co \ iteratedBall Hᶜ U_co {r_star} 2) ≤ subCliqueNum H W ∧
                  1 + subCliqueNum H (U_co \ iteratedBall Hᶜ U_co {r_star} 2) ≤
                    subCliqueNum H W ∧
                  15 * a < 16 * subIndepNum H (U_co \ iteratedBall Hᶜ U_co {r_star} 2)) ∨
                 (8 * (iteratedBall Hᶜ U_co {r_star} 1).card < U_co.card ∧
                  8 * (U_co \ iteratedBall Hᶜ U_co {r_star} 2).card < U_co.card ∧
                  3 * U_co.card < 4 * (bfsLayer Hᶜ U_co {r_star} 2).card ∧
                  1 + subCliqueNum H (bfsLayer Hᶜ U_co {r_star} 2) ≤ subCliqueNum H W ∧
                  15 * a < 16 * subIndepNum H (bfsLayer Hᶜ U_co {r_star} 2)))) ∨
             (W.card < 512 * D_star ∧
              4096 * a ^ 2 < D_star ∧
              ((∃ (M_h : ℕ) (Z_h : Fin M_h → Finset (Fin m)) (p_h q_h : Fin M_h → Fin m)
                  (T_h : ℕ) (J_h : Fin T_h → Finset (Fin m)),
                  1 ≤ M_h ∧ 1 ≤ T_h ∧
                  ((Finset.univ : Finset (Fin M_h)) : Set (Fin M_h)).PairwiseDisjoint Z_h ∧
                  W.card < 4096 * (Finset.univ.biUnion Z_h).card ∧
                  (∀ j : Fin M_h,
                    Z_h j ⊆ S_star ∧ (Z_h j).Nonempty ∧
                    p_h j ∈ S_star ∧ q_h j ∈ S_star ∧ p_h j ≠ q_h j ∧
                    ¬ H.Adj (p_h j) (q_h j) ∧
                    (∀ z ∈ Z_h j, z ≠ p_h j ∧ z ≠ q_h j ∧
                      H.Adj (p_h j) z ∧ ¬ H.Adj (q_h j) z) ∧
                    2 * subIndepNum H (Z_h j) ≤ a) ∧
                  ((Finset.univ : Finset (Fin T_h)) : Set (Fin T_h)).PairwiseDisjoint J_h ∧
                  W.card < 16384 * (Finset.univ.biUnion J_h).card ∧
                  ∀ t : Fin T_h,
                    J_h t ⊆ Finset.univ.biUnion Z_h ∧
                    H.IsIndepSet ((J_h t) : Set (Fin m)) ∧
                    (J_h t).card = (3 * a) / 4 + 1 ∧
                    ∀ j : Fin M_h, ((3 * a) / 4 + 1) - (a / 2) ≤ (J_h t \ Z_h j).card) ∨
               (∃ (M_c : ℕ) (Z_c : Fin M_c → Finset (Fin m)) (p_c q_c : Fin M_c → Fin m),
                  1 ≤ M_c ∧
                  ((Finset.univ : Finset (Fin M_c)) : Set (Fin M_c)).PairwiseDisjoint Z_c ∧
                  W.card < 4096 * (Finset.univ.biUnion Z_c).card ∧
                  ∀ j : Fin M_c,
                    Z_c j ⊆ S_star ∧ (Z_c j).Nonempty ∧
                    p_c j ∈ S_star ∧ q_c j ∈ S_star ∧ p_c j ≠ q_c j ∧
                    ¬ H.Adj (p_c j) (q_c j) ∧
                    (∀ z ∈ Z_c j, z ≠ p_c j ∧ z ≠ q_c j ∧
                      H.Adj (p_c j) z ∧ ¬ H.Adj (q_c j) z) ∧
                    subIndepNum H (Z_c j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) ∧
              ((128 * (∑ u ∈ W, (W.filter (fun w => H.Adj u w)).card) ≤ W.card ^ 2 ∧
                ∃ (U' C_star P_dom : Finset (Fin m)) (r_star : Fin m),
                  C_star ⊆ U' ∧ U' ⊆ W ∧
                  W.card < 2 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
                  (∀ u ∈ U', 32 * (U'.filter (fun w => H.Adj u w)).card < U'.card) ∧
                  IsAnticompletePair H C_star (U' \ C_star) ∧
                  P_dom ⊆ C_star ∧ r_star ∈ P_dom ∧
                  1 ≤ P_dom.card ∧ P_dom.card ≤ a ∧
                  H.IsIndepSet (P_dom : Set (Fin m)) ∧
                  ((P_dom : Set (Fin m)).PairwiseDisjoint (fun u => iteratedBall H U' {u} 1)) ∧
                  C_star ⊆ P_dom.biUnion (fun u => iteratedBall H U' {u} 2) ∧
                  C_star.card ≤ a * (iteratedBall H U' {r_star} 2).card ∧
                  ((∃ u₀ ∈ P_dom, 7 * U'.card < 8 * (iteratedBall H U' {u₀} 3).card ∧
                      ((W.card < 16 * (U' \ iteratedBall H U' {u₀} 2).card ∧
                        IsAnticompletePair H (iteratedBall H U' {u₀} 1)
                          (U' \ iteratedBall H U' {u₀} 2) ∧
                        16 * subIndepNum H (iteratedBall H U' {u₀} 1) < a ∧
                        15 * a < 16 * subIndepNum H (U' \ iteratedBall H U' {u₀} 2)) ∨
                       (8 * (iteratedBall H U' {u₀} 1).card < U'.card ∧
                        8 * (U' \ iteratedBall H U' {u₀} 2).card < U'.card ∧
                        3 * U'.card < 4 * (bfsLayer H U' {u₀} 2).card ∧
                        subIndepNum H (bfsLayer H U' {u₀} 2) + 1 ≤ a ∧
                        15 * a < 16 * subIndepNum H (bfsLayer H U' {u₀} 2)))) ∨
                   (∃ (Z : Fin P_dom.card → Finset (Fin m)) (T_new : ℕ)
                      (J_new : Fin T_new → Finset (Fin m)),
                      ((Finset.univ : Finset (Fin P_dom.card)) :
                        Set (Fin P_dom.card)).PairwiseDisjoint Z ∧
                      Finset.univ.biUnion Z = C_star ∧
                      (∀ j : Fin P_dom.card, ∃ u ∈ P_dom, Z j ⊆ iteratedBall H U' {u} 2) ∧
                      (∀ j : Fin P_dom.card, 16 * subIndepNum H (Z j) < a) ∧
                      1 ≤ T_new ∧
                      ((Finset.univ : Finset (Fin T_new)) :
                        Set (Fin T_new)).PairwiseDisjoint J_new ∧
                      7 * W.card < 64 * (Finset.univ.biUnion J_new).card ∧
                      ∀ t : Fin T_new,
                        J_new t ⊆ C_star ∧ H.IsIndepSet ((J_new t) : Set (Fin m)) ∧
                        (J_new t).card = a / 2 + 1 ∧
                        ∀ j : Fin P_dom.card,
                          (a / 2 + 1) - ((a - 1) / 16) ≤ (J_new t \ Z j).card))) ∨
               (W.card ^ 2 < 128 * (∑ u ∈ W, (W.filter (fun w => H.Adj u w)).card) ∧
                ∃ x₀ ∈ W,
                  W.card < 128 * (W.filter (fun w => H.Adj x₀ w)).card ∧
                  1 + subCliqueNum H (W.filter (fun w => H.Adj x₀ w)) ≤ subCliqueNum H W ∧
                  15 * a < 16 * subIndepNum H (W.filter (fun w => H.Adj x₀ w)))))) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (a : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  have hM₁_2M : 2097152 ≤ M₁ := by
    have h10 : 2 ^ 10 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 10 ≤ 256)
    have hsq : (4 * 2 ^ 10) ^ 2 ≤ (4 * 2 ^ 256) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 h10) 2
    exact le_trans (by decide : 2097152 ≤ (4 * 2 ^ 10) ^ 2) (hsq.trans hM₁)
  have hM₁_8 : 8 ≤ M₁ := le_trans (by decide : 8 ≤ 2097152) hM₁_2M
  have hc_le3 : c ≤ 1 / 3 := by linarith
  have hc_le4 : c ≤ 1 / 4 := by linarith
  have hc_le_256 : c ≤ 1 / (2 * ((256 : ℕ) : ℝ)) := hc_le.trans (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog15_neg : Real.log (15 / 16 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hE_drop : (c * Real.log 4) / (- Real.log (15 / 16)) ≤ E := by
    have hlog4 : Real.log 4 ≤ Real.log 128 := Real.log_le_log (by norm_num) (by norm_num)
    calc (c * Real.log 4) / (- Real.log (15 / 16))
        ≤ (c * Real.log 128) / (- Real.log (15 / 16)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog4 hc_pos.le) (neg_pos.mpr hlog15_neg).le
      _ ≤ E := hE_pivot
  have hclose_drop128 : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
      {W Y : Finset (Fin m)},
      Y ⊆ W → Y.Nonempty → W.card ≤ 128 * Y.card →
      16 * subIndepNum H Y ≤ 15 * subIndepNum H W →
      1 ≤ subIndepNum H W →
      ∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E := by
    intro m H _ W Y hYW hY_ne hW128 hdrop16 ha_pos
    have hY_lt_W : Y.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hYW) (fun heq => ?_)
      have h_eq : Y = W := Finset.eq_of_subset_of_card_le hYW heq.ge
      rw [h_eq] at hdrop16; omega
    have hE_128 : (c * Real.log (1 / (1 / 128 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
      have heq : (1 / (1 / 128 : ℝ)) = 128 := by norm_num
      rwa [heq]
    have hbig_r : (1 / 128 : ℝ) * (W.card : ℝ) ≤ (Y.card : ℝ) := by
      have : (W.card : ℝ) ≤ 128 * (Y.card : ℝ) := by exact_mod_cast hW128
      linarith
    have hdrop_r : (subIndepNum H Y : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum H W : ℝ) := by
      have : (16 : ℝ) * (subIndepNum H Y : ℝ) ≤ 15 * (subIndepNum H W : ℝ) := by
        exact_mod_cast hdrop16
      linarith
    exact ⟨Y, hYW, hY_ne, hY_lt_W,
      linearSlice_mulIndepDrop_closes_scaleFree_potential H hc_pos
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_128 hbig_r hdrop_r⟩
  refine hasErdosHajnalProperty_cycleGraph_six_of_decoupled_twoLevel_closure
    (K := K) (K₀ := K₀) (M₁ := M₁) hK (by omega) hM₁_8 hc_pos hc_le3 hKc_le2 hE_drop hE_pure ?_
  intro _δ _c_c4 m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind3 hW_act hloc_pure k D_star T P_star S_star J
    hD_pos _hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 _hnonHard
  let a := subIndepNum H W
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have hW_big : (4 * 2 ^ 256) ^ 2 ≤ W.card := hM₁.trans hW_M₁
  have hW_8192 : 8192 ≤ W.card := le_trans (by decide : 8192 ≤ 2097152) (hM₁_2M.trans hW_M₁)
  have hW64 : 64 ≤ W.card := by omega
  by_cases ha_small : a < 256
  · left
    have hW_le256 : subIndepNum H W ≤ 256 := ha_small.le
    exact (boundedIndep_closes_activeClique_rpow H (by decide : 1 ≤ 256) hc_pos hc_le_256
      (Finset.Subset.refl W) (by omega) hW_big hW_le256).2
  · have ha_big : 256 ≤ a := not_lt.mp ha_small
    have ha_ge4 : 4 ≤ a := by omega
    have h2c_le_E : 2 * c ≤ E := by
      have h4_le_K₀ : (4 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ K₀)
      have hlog4 : 2 * Real.log 2 ≤ Real.log (K₀ : ℝ) := by
        have heq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        have h1 : Real.log 4 = 2 * Real.log 2 := by rw [heq, Real.log_pow]; norm_num
        rw [← h1]; exact Real.log_le_log (by norm_num) h4_le_K₀
      calc 2 * c = (c * (2 * Real.log 2)) / Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 hc_pos.le) hlog2_pos.le
        _ ≤ E := hE_pure
    have hk_pos : 1 ≤ k := by dsimp only [k]; omega
    have hk_le_a : k ≤ a := by
      have hfl_lt : Nat.floor ((15 / 16 : ℝ) * (a : ℝ)) < a := by
        have ha_r : (256 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_big
        have hle : (Nat.floor ((15 / 16 : ℝ) * (a : ℝ)) : ℝ) ≤ (15 / 16 : ℝ) * (a : ℝ) :=
          Nat.floor_le (by positivity)
        have hlt_r : (Nat.floor ((15 / 16 : ℝ) * (a : ℝ)) : ℝ) < (a : ℝ) := by linarith
        exact_mod_cast hlt_r
      change Nat.floor ((15 / 16 : ℝ) * (a : ℝ)) + 1 ≤ a
      omega
    -- Step 1: Universal Turán co-degenerate blockade or polynomial sliver!
    let r_T := max 2 (Nat.ceil ((4 : ℝ) ^ c * ((W.card : ℝ) / (k : ℝ)) ^ c))
    rcases activeNode_coDegenerate_turanBlockade_or_sliver_of_inducedFree_cycleGraph_six
        hfree hM₁_2M ha_pos hk_pos hk_le_a hc_pos hc_le4 h2c_le_E hW_act hPW hEnon_P
        J hdisj hW_cov hJ_props with
      ⟨D', hr_ge2, hD'_W, hD'_blk, hD'_rpow⟩ |
      ⟨h2r_T, hT2_sliver, hW_1024_r3, hsliver_rpow⟩
    · exact Or.inr (Or.inl ⟨r_T, D', hr_ge2, hD'_W, hD'_blk, hD'_rpow⟩)
    · by_cases h512 : 512 * D_star ≤ W.card
      · -- Regime I (`512 * D_star ≤ W.card`): direct co-BFS collapse without `7 < ω` bypass!
        rcases coSparse_completePair_or_dualBfs_cliqueDomination H hW64 hPW hP_half hEnon_P h512 with
          ⟨A, B, hAP, hBP, hA32, hB32, hcomp32⟩ |
          ⟨U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_codeg, hC_comp,
            _, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl⟩
        · exfalso
          exact hloc_pure ⟨A, B, hAP.trans hPW, hBP.trans hPW,
            hA32.trans (Nat.mul_le_mul_right A.card hK₀),
            hB32.trans (Nat.mul_le_mul_right B.card hK₀),
            Or.inl hcomp32⟩
        · have hr_U : r_star ∈ U_co := hC_U (hP_C hr_P)
          have hU_W : U_co ⊆ W := hU_P.trans hPW
          have h8B1_co : 8 * (iteratedBall Hᶜ U_co {r_star} 1).card < U_co.card :=
            card_coBallOne_mul_eight_lt_of_coBoundedDeg H hr_U (by omega) (hU_codeg r_star hr_U)
          rcases coBfs_coRadiusThree_collapses_to_singleCoLayerTwo_or_outerCompleteSplit
              H (by omega) hU_W hW_lt_4U hr_U h8B1_co with
            ⟨Y, hYW, hY_ne, hW32Y, hY_drop16⟩ | hsplit_co | ⟨h8out_co, h3_4_L2co⟩
          · right; right
            exact hclose_drop128 H hYW hY_ne (by omega) hY_drop16 ha_pos
          · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
              W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
              hD_pos h2r_T hPW hP_half hW_cl hEnon_P hT2_sliver hW_1024_r3 hsliver_rpow
              hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
              (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_codeg,
                hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl,
                Or.inl hsplit_co⟩)
          · let L2_co := bfsLayer Hᶜ U_co {r_star} 2
            have hL2co_W : L2_co ⊆ W := (bfsLayer_subset Hᶜ U_co {r_star} 2).trans hU_W
            have hW6_L2co : W.card < 6 * L2_co.card := by change 3 * U_co.card < 4 * L2_co.card at h3_4_L2co; omega
            by_cases hL2co_drop : 16 * subIndepNum H L2_co ≤ 15 * a
            · right; right
              exact hclose_drop128 H hL2co_W (Finset.card_pos.mp (by omega))
                (by omega) hL2co_drop ha_pos
            · push Not at hL2co_drop
              obtain ⟨_, hcl_L2co_U, _, _⟩ := coBfs_layerTwo_subset_neighbors_and_cliqueStep H hr_U
              have hcl_L2co_W : 1 + subCliqueNum H L2_co ≤ subCliqueNum H W :=
                hcl_L2co_U.trans (subCliqueNum_mono hU_W)
              exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                hD_pos h2r_T hPW hP_half hW_cl hEnon_P hT2_sliver hW_1024_r3 hsliver_rpow
                hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_codeg,
                  hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl,
                  Or.inr ⟨h8B1_co, h8out_co, h3_4_L2co, hcl_L2co_W, hL2co_drop⟩⟩)
      · -- Regime II (`W.card < 512 * D_star`): multi-slice packing + persistent single-layer `L_2`!
        push Not at h512
        obtain ⟨h4096_D, h8a_3D, h64a2S_9D2⟩ :=
          activeNode_constDensity512_peeling_thresholds hc_pos h2c_le_E ha_pos hM₁_2M hW_act hSW h512
        rcases constDensity_multiSlice_packing_or_scaleFree_closure_of_inducedFree_cycleGraph_six
            hfree ha_pos rfl hc_pos hc_le hW_big hSW hS_half hS_min
            h8a_3D.le h64a2S_9D2.le h512 with
          hclq | hblk | ⟨_, M_s, Z_s, p_s, q_s, _, hZs_disj, hZs_props, _, hW_2048⟩
        · exact Or.inl hclq
        · exact Or.inr (Or.inl hblk)
        · rcases multiSlice_threeQuarterDrop_or_crossSlice_rebuilding H
              hW_8192 ha_ge4 rfl hSW hZs_disj hZs_props hW_2048 with
            ⟨U'', hU''_S, hU''_ne, hU''_lt_W, hW_8192_U'', h4_drop⟩ | hmulti
          · right; right
            exact ⟨U'', hU''_S.trans hSW, hU''_ne, hU''_lt_W,
              threeQuarterDrop_8192_closes_scaleFree_potential H hc_pos hE_pivot
                hW_8192_U''.le h4_drop⟩
          · by_cases hsp_W : 128 * (∑ u ∈ W, (W.filter (fun w => H.Adj u w)).card) ≤ W.card ^ 2
            · rcases direct_sparseGraph_anticompletePair_or_radiusThreeLock_or_rebuilding H
                  hW64 ha_pos hsp_W with
                ⟨A, B, hAW, hBW, hA16, hB16, hanti16⟩ |
                ⟨Y, hYW, hY_ne, hW16Y, hY_drop16⟩ |
                ⟨U'', hU''_W, hU''_ne, h7W_32, hU''_drop2⟩ |
                ⟨U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8, hU'_deg, hC_anti,
                  hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a,
                  hrad3_or_reb⟩
              · exfalso
                exact hloc_pure ⟨A, B, hAW, hBW,
                  hA16.trans (Nat.mul_le_mul_right A.card (by omega : 16 ≤ K₀)),
                  hB16.trans (Nat.mul_le_mul_right B.card (by omega : 16 ≤ K₀)),
                  Or.inr hanti16⟩
              · right; right
                exact hclose_drop128 H hYW hY_ne (by omega) hY_drop16 ha_pos
              · right; right
                exact hclose_drop128 H hU''_W hU''_ne (by omega) (by omega) ha_pos
              · rcases hrad3_or_reb with ⟨u₀, hu₀P, h7_8_B3, _⟩ | hreb
                · have hu₀U : u₀ ∈ U' := hC_U' (hP_C hu₀P)
                  have h8B1 : 8 * (iteratedBall H U' {u₀} 1).card < U'.card :=
                    card_ballOne_mul_eight_lt_of_boundedDeg H hu₀U (by omega) (hU'_deg u₀ hu₀U)
                  rcases bfs_radiusThree_collapses_to_singleLayerTwo_or_outerDrop
                      H (by omega) hU'_W hW_lt_2U h8B1 with
                    ⟨Y, hYW, hY_ne, hW16Y, hY_drop16⟩ | hsplit_pr | ⟨h8out_pr, h3_4_L2⟩
                  · right; right
                    exact hclose_drop128 H hYW hY_ne (by omega) hY_drop16 ha_pos
                  · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                      W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                      hD_pos h2r_T hPW hP_half hW_cl hEnon_P hT2_sliver hW_1024_r3 hsliver_rpow
                      hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                      (Or.inr ⟨h512, h4096_D, hmulti,
                        Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                          hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                          hC_cov2, hC_le_a, Or.inl ⟨u₀, hu₀P, h7_8_B3, Or.inl hsplit_pr⟩⟩⟩)
                  · let L2_pr := bfsLayer H U' {u₀} 2
                    have hL2pr_W : L2_pr ⊆ W := (bfsLayer_subset H U' {u₀} 2).trans hU'_W
                    have hW3_L2pr : W.card < 3 * L2_pr.card := by
                      change 3 * U'.card < 4 * L2_pr.card at h3_4_L2; omega
                    by_cases hL2pr_drop : 16 * subIndepNum H L2_pr ≤ 15 * a
                    · right; right
                      exact hclose_drop128 H hL2pr_W (Finset.card_pos.mp (by omega))
                        (by omega) hL2pr_drop ha_pos
                    · push Not at hL2pr_drop
                      obtain ⟨_, hind_L2pr_U, _⟩ := bfs_layerTwo_cover_and_indepStep H hu₀U
                      have hind_L2pr_W : subIndepNum H L2_pr + 1 ≤ a :=
                        hind_L2pr_U.trans (subIndepNum_mono hU'_W)
                      exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                        W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                        hD_pos h2r_T hPW hP_half hW_cl hEnon_P hT2_sliver hW_1024_r3 hsliver_rpow
                        hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                        (Or.inr ⟨h512, h4096_D, hmulti,
                          Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                            hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                            hC_cov2, hC_le_a,
                            Or.inl ⟨u₀, hu₀P, h7_8_B3,
                              Or.inr ⟨h8B1, h8out_pr, h3_4_L2, hind_L2pr_W, hL2pr_drop⟩⟩⟩⟩)
                · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                    W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                    hD_pos h2r_T hPW hP_half hW_cl hEnon_P hT2_sliver hW_1024_r3 hsliver_rpow
                    hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                    (Or.inr ⟨h512, h4096_D, hmulti,
                      Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                        hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                        hC_cov2, hC_le_a, Or.inr hreb⟩⟩)
            · push Not at hsp_W
              obtain ⟨x₀, hx₀W, hdeg128, hcl_step⟩ := exists_highDeg_pivot_of_dense_orderedEdges H hsp_W
              set N₀ := W.filter (fun w => H.Adj x₀ w)
              have hN₀_W : N₀ ⊆ W := Finset.filter_subset _ W
              have hN₀_ne : N₀.Nonempty := Finset.card_pos.mp (by omega)
              by_cases hdrop16 : 16 * subIndepNum H N₀ ≤ 15 * a
              · right; right
                exact hclose_drop128 H hN₀_W hN₀_ne hdeg128.le hdrop16 ha_pos
              · push Not at hdrop16
                exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                  W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                  hD_pos h2r_T hPW hP_half hW_cl hEnon_P hT2_sliver hW_1024_r3 hsliver_rpow
                  hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                  (Or.inr ⟨h512, h4096_D, hmulti,
                    Or.inr ⟨hsp_W, x₀, hx₀W, hdeg128, hcl_step, hdrop16⟩⟩)

end ClassicalTuranSliverMasterSection

/-! ### Concrete Non-Vacuity Witness on `Fin 33`: `5`-Hole-Free Single-Layer `L_2` with `3`-Block Anticomplete Fibers -/

private def branchOf33 (x : Fin 33) : Fin 4 :=
  if x.1 = 0 then 0
  else if x.1 = 1 ∨ (4 ≤ x.1 ∧ x.1 < 13) then 1
  else if x.1 = 2 ∨ (13 ≤ x.1 ∧ x.1 < 22) then 2
  else 3

private def chordalShell33Adj (u v : Fin 33) : Bool :=
  (u != v) &&
  (((u == 0) && (v == 1 || v == 2 || v == 3)) ||
   ((v == 0) && (u == 1 || u == 2 || u == 3)) ||
   ((u != 0) && (v != 0) && (branchOf33 u == branchOf33 v)))

private def chordalShell33Graph : SimpleGraph (Fin 33) where
  Adj u v := chordalShell33Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableChordalShell33Adj : DecidableRel chordalShell33Graph.Adj :=
  fun u v => by change Decidable (chordalShell33Adj u v = true); infer_instance

private theorem chordalShell33_trans_noZero :
    ∀ a b c : Fin 33, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ c →
      chordalShell33Graph.Adj a b → chordalShell33Graph.Adj b c →
      chordalShell33Graph.Adj a c := by
  decide

private theorem chordalShell33_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) chordalShell33Graph := by
  refine ⟨fun emb => ?_⟩
  by_cases h012 : emb 0 ≠ 0 ∧ emb 1 ≠ 0 ∧ emb 2 ≠ 0
  · have hnot02 : ¬ (cycleGraph 6).Adj 0 2 := by decide
    refine hnot02 (emb.map_rel_iff.mp (chordalShell33_trans_noZero
      (emb 0) (emb 1) (emb 2) h012.1 h012.2.1 h012.2.2
      (fun h => (by decide : (0 : Fin 6) ≠ 2) (emb.injective h))
      (emb.map_rel_iff.mpr (by decide)) (emb.map_rel_iff.mpr (by decide))))
  · have h345 : emb 3 ≠ 0 ∧ emb 4 ≠ 0 ∧ emb 5 ≠ 0 := by
      refine ⟨fun h3 => h012 ?_, fun h4 => h012 ?_, fun h5 => h012 ?_⟩
      · exact ⟨fun h => (by decide : (0 : Fin 6) ≠ 3) (emb.injective (h.trans h3.symm)),
               fun h => (by decide : (1 : Fin 6) ≠ 3) (emb.injective (h.trans h3.symm)),
               fun h => (by decide : (2 : Fin 6) ≠ 3) (emb.injective (h.trans h3.symm))⟩
      · exact ⟨fun h => (by decide : (0 : Fin 6) ≠ 4) (emb.injective (h.trans h4.symm)),
               fun h => (by decide : (1 : Fin 6) ≠ 4) (emb.injective (h.trans h4.symm)),
               fun h => (by decide : (2 : Fin 6) ≠ 4) (emb.injective (h.trans h4.symm))⟩
      · exact ⟨fun h => (by decide : (0 : Fin 6) ≠ 5) (emb.injective (h.trans h5.symm)),
               fun h => (by decide : (1 : Fin 6) ≠ 5) (emb.injective (h.trans h5.symm)),
               fun h => (by decide : (2 : Fin 6) ≠ 5) (emb.injective (h.trans h5.symm))⟩
    have hnot35 : ¬ (cycleGraph 6).Adj 3 5 := by decide
    exact hnot35 (emb.map_rel_iff.mp (chordalShell33_trans_noZero
      (emb 3) (emb 4) (emb 5) h345.1 h345.2.1 h345.2.2
      (fun h => (by decide : (3 : Fin 6) ≠ 5) (emb.injective h))
      (emb.map_rel_iff.mpr (by decide)) (emb.map_rel_iff.mpr (by decide))))

private theorem chordalShell33_not_hasInducedC5 :
    ¬ HasInducedC5 chordalShell33Graph Finset.univ := by
  rintro ⟨v₀, _, v₁, _, v₂, _, v₃, _, v₄, _,
    h01, h12, h23, h34, h40, h02, h03, h13, h14, h24⟩
  have hne02 : v₀ ≠ v₂ := fun h => h03 (h ▸ h23)
  have hne13 : v₁ ≠ v₃ := fun h => h14 (h ▸ h34)
  have hne24 : v₂ ≠ v₄ := fun h => h14 (h ▸ h12)
  have hne30 : v₃ ≠ v₀ := fun h => h02 (h ▸ h23.symm)
  have hne41 : v₄ ≠ v₁ := fun h => h13 (h ▸ h34.symm)
  by_cases hv0 : v₀ = 0
  · subst hv0
    have hv4 : v₄ ≠ 0 := fun h => chordalShell33Graph.loopless.irrefl 0 (h ▸ h40)
    exact h24 (chordalShell33_trans_noZero v₂ v₃ v₄ hne02.symm hne30 hv4 hne24 h23 h34)
  · by_cases hv1 : v₁ = 0
    · subst hv1
      exact h03 (chordalShell33_trans_noZero v₀ v₄ v₃ hv0 hne41 hne13.symm hne30.symm h40.symm h34.symm)
    · by_cases hv2 : v₂ = 0
      · subst hv2
        exact h14 (chordalShell33_trans_noZero v₁ v₀ v₄ hv1 hv0 hne24.symm hne41.symm h01.symm h40.symm)
      · exact h02 (chordalShell33_trans_noZero v₀ v₁ v₂ hv0 hv1 hv2 hne02 h01 h12)

/-- **`5`-Hole-Free Single-Layer `L_2` Anticomplete-Fibers Non-Vacuity Witness on `Fin 33`**:
Certifies a `33`-vertex `InducedFree (cycleGraph 6)` chordal graph `G` with
`¬ HasInducedC5 G Finset.univ`, `8 * |iteratedBall G univ {0} 1| = 32 < 33`,
`bfsLayer G univ {0} 1 = {1, 2, 3}`, `|bfsLayer G univ {0} 2| = 29` (`3 * 33 < 4 * 29`), where the
`3` private `L_2`-fibers of `I = ![1, 2, 3]` form an exact `3`-block anticomplete blockade covering
all `29` vertices of `L_2(0)`. -/
theorem fiveHoleFree_layerTwo_anticompleteFibers_witness :
    ∃ (G : SimpleGraph (Fin 33)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      ¬ HasInducedC5 G Finset.univ ∧
      8 * (iteratedBall G Finset.univ {0} 1).card < (Finset.univ : Finset (Fin 33)).card ∧
      bfsLayer G Finset.univ {0} 1 = {1, 2, 3} ∧
      (bfsLayer G Finset.univ {0} 2).card = 29 ∧
      3 * (Finset.univ : Finset (Fin 33)).card < 4 * (bfsLayer G Finset.univ {0} 2).card ∧
      let I : Fin 3 → Fin 33 := ![1, 2, 3]
      let Priv : Fin 3 → Finset (Fin 33) := fun i =>
        (bfsLayer G Finset.univ {0} 2).filter
          (fun z => G.Adj (I i) z ∧ ∀ j : Fin 3, j ≠ i → ¬ G.Adj (I j) z)
      IsAnticompleteBlockade G Priv ∧
      Finset.univ.biUnion Priv = bfsLayer G Finset.univ {0} 2 := by
  refine ⟨chordalShell33Graph, instDecidableChordalShell33Adj,
    chordalShell33_inducedFree_cycleGraph_six, chordalShell33_not_hasInducedC5,
    by decide, by decide, by decide, by decide, ?_⟩
  let I : Fin 3 → Fin 33 := ![1, 2, 3]
  have hno_c5_B2 : ¬ HasInducedC5 chordalShell33Graph
      (iteratedBall chordalShell33Graph Finset.univ {0} 2) :=
    fun h => chordalShell33_not_hasInducedC5
      (h.mono (Finset.subset_univ _))
  have hanti := (bfs_layerTwo_fiveHoleFree_isAnticompleteBlockade_privateFibers
    chordalShell33Graph (Finset.mem_univ (0 : Fin 33)) hno_c5_B2 I
    (by decide) (by decide)).1
  exact ⟨hanti, by decide⟩

end TruthMines.ErdosHajnal
