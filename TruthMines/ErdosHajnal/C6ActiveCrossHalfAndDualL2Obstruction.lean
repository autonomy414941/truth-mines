/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6ThreeEighthsConflictAndHubPinning

/-!
# Primal `L_2` & Dual Co-`L_2` Active Cross-Half Forcing, `U_left` `(15 / 16)`-Drop Closure, and `C_5` / `C_6` Bridge-Confinement Obstructions for Single-Forbidden `C_6`

This module analyzes the midpoint splits `(Y_left, U_left, U_right)` of single-layer primal
distance-`2` shells `bfsLayer G U' {u₀} 2` and `(Y₀, U_left₀, U_right₀)` of dual max-co-degree
shells `U \ B₁`, proving that `(1 / K₀)`-pure-pair exclusion (`32 ≤ K₀`) eliminates disconnected-half
geometric-clique obstructions and forces macroscopic cross-half interaction in both regimes:

1. **Twin-Free `cycleGraph 6` Homomorphism Exclusion & Primal `L_2(u₀)` Active Cross-Half Forcing**
   (`no_adjIff_hom_of_inducedFree_cycleGraph_six`, `bfs_layerTwo_midpoint_activeSplit`,
   `primal_layerTwo_activeCrossHalves_and_dropClosure`,
   `bfs_layerTwo_crossHalfEdge_chord_or_bridge_or_c5`,
   `bfs_layerTwo_fiveHoleFree_activeLeft_twoNeighbors`):
   * Under `(1 / K₀)`-pure-pair exclusion (`32 ≤ K₀`) on `(U_left, U_right)` (`3 * W.card < 16 * U_left.card`,
     `11 * W.card < 64 * U_right.card`), proves that the cross-edge active subsets
     `U_left_act = {z ∈ U_left | ∃ w ∈ U_right, G.Adj z w}` and
     `U_right_act = {w ∈ U_right | ∃ z ∈ U_left, G.Adj z w}` satisfy
     **`5 * W.card < 32 * U_left_act.card`** and **`9 * W.card < 64 * U_right_act.card`**, and
     closes any `(15 / 16)`-independence drop on `U_left_act` or `U_right_act` directly under
     unchanged `hE_pivot` (`W.card < 128 * card`).
   * Proves every cross-edge `G.Adj z_L z_R` (`z_L ∈ U_left`, `z_R ∈ U_right`) forces an `L_1`-chord
     `G.Adj y_L y_R`, a shared bridge `G.Adj y_R z_L`, or `HasInducedC5 G (iteratedBall G U' {u₀} 2)`;
     hence on `5`-hole-free `B_2(u₀)` with `IsAnticompletePair G Y_left (L_1(u₀) \ Y_left)`, **every**
     `z_L ∈ U_left_act` has neighbors in **both** `Y_left` and `L_1(u₀) \ Y_left`
     (`2 ≤ ((bfsLayer G U' {u₀} 1).filter (fun y => G.Adj y z_L)).card`).
2. **Dual Max-Co-Degree Midpoint Active Cross-Non-Edge Forcing, `U_left₀` `(15 / 16)`-Drop Closure,
   Induced-`P_4`, & Dual Common-Neighbor `C_6` Confinement**
   (`maxCoDeg_midpoint_activeSplit`, `dual_midpoint_activeCrossNonEdges_and_dropClosure`,
   `dual_crossHalfNonEdge_inducesP4_and_c5_or_c6Confinement_of_inducedFree_cycleGraph_six`):
   * Upgrades max-co-degree midpoint peeling on `U` (`8 * (Δ + 1) ≤ U.card`, `W.card < 4 * U.card`)
     with explicit `Y₀`-non-neighbor witnesses on `U_left₀` (`7 * W.card < 64 * U_left₀.card`,
     `5 * W.card < 64 * U_right₀.card`).
   * Under `(1 / K₀)`-pure-pair exclusion (`32 ≤ K₀`), forces cross-non-edge active subsets
     `U_left₀_act` and `U_right₀_act` of sizes **`5 * W.card < 64 * U_left₀_act.card`** and
     **`3 * W.card < 64 * U_right₀_act.card`** (both `> |W| / 128`, closing `(15 / 16)`-drops
     directly under unchanged `hE_pivot`).
   * Proves every cross-non-edge `¬ G.Adj z_L z_R` induces `P_4` `(y_L, z_R, r_star, z_L)` in `G[U]`,
     and for every `y_R ∈ L₁ \ Y₀` with `¬ G.Adj y_R z_R` forces either a shared non-neighbor
     `¬ G.Adj y_R z_L`, an induced `C_5` `(r_star, z_L, y_R, y_L, z_R)`, or `¬ G.Adj y_L y_R` with
     `InducedFree (cycleGraph 6)` confining every common `G`-neighbor `w` of `{y_L, y_R}` to
     `G.Adj r_star w ∨ G.Adj z_L w ∨ G.Adj z_R w`.
3. **Concrete `Fin 9` `5`-Hole-Free Cross-Half `L_1`-Bridge Witness**
   (`activeCrossHalf_fiveHoleFree_bridge_witness`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Twin-Free `C_6` Homomorphism Exclusion & Primal `L_2(u₀)` Active Cross-Half Forcing -/

private theorem cycleGraph_six_twinFree :
    ∀ i j : Fin 6, (∀ k : Fin 6, (cycleGraph 6).Adj i k ↔ (cycleGraph 6).Adj j k) → i = j := by
  decide

/-- Because `cycleGraph 6` has six distinct vertex neighborhoods (twin-free), any map `v : Fin 6 → V`
satisfying `∀ i j, G.Adj (v i) (v j) ↔ (cycleGraph 6).Adj i j` is automatically injective and yields
an induced `C_6` embedding, contradicting `InducedFree (cycleGraph 6) G`. -/
theorem no_adjIff_hom_of_inducedFree_cycleGraph_six
    {V : Type*} {G : SimpleGraph V}
    (hfree : InducedFree (cycleGraph 6) G)
    (v : Fin 6 → V)
    (hiff : ∀ i j : Fin 6, G.Adj (v i) (v j) ↔ (cycleGraph 6).Adj i j) :
    False := by
  have hinj : Function.Injective v := by
    intro i j hij
    refine cycleGraph_six_twinFree i j (fun k => ?_)
    rw [← hiff i k, ← hiff j k, hij]
  exact hfree.false ⟨⟨v, hinj⟩, by intro i j; exact hiff i j⟩

section ClassicalActiveCrossHalfSection

open Classical

/-- **Witness-Equipped Primal `L_2(u₀)` Midpoint Anticomplete-Pair Split**:
Under `64 ≤ U₀.card`, `U₀.card < 2 * U'.card`, `u₀ ∈ U'`,
`∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card`, and
`3 * U'.card < 4 * (bfsLayer G U' {u₀} 2).card`, midpoint accumulation across `bfsLayer G U' {u₀} 1`
produces `Y_left ⊆ bfsLayer G U' {u₀} 1` and a disjoint partition
`U_left ∪ U_right = bfsLayer G U' {u₀} 2` satisfying `3 * U₀.card < 16 * U_left.card`,
`11 * U₀.card < 64 * U_right.card`, `13 ≤ Y_left.card`, `IsAnticompletePair G Y_left U_right`,
`subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U'`,
**`∀ z ∈ U_left, ∃ y ∈ Y_left, G.Adj y z`**, and
**`∀ w ∈ U_right, ∃ y ∈ bfsLayer G U' {u₀} 1 \ Y_left, G.Adj y w`**. -/
theorem bfs_layerTwo_midpoint_activeSplit
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₀ U' : Finset V} {u₀ : V}
    (hU₀_64 : 64 ≤ U₀.card)
    (hU₀_lt_2U' : U₀.card < 2 * U'.card)
    (hu₀ : u₀ ∈ U')
    (hU'_deg : ∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card)
    (h3_4_L2 : 3 * U'.card < 4 * (bfsLayer G U' {u₀} 2).card) :
    ∃ (Y_left U_left U_right : Finset V),
      Y_left ⊆ bfsLayer G U' {u₀} 1 ∧
      U_left ⊆ bfsLayer G U' {u₀} 2 ∧
      U_right ⊆ bfsLayer G U' {u₀} 2 ∧
      Disjoint U_left U_right ∧
      U_left ∪ U_right = bfsLayer G U' {u₀} 2 ∧
      3 * U₀.card < 16 * U_left.card ∧
      11 * U₀.card < 64 * U_right.card ∧
      13 ≤ Y_left.card ∧
      IsAnticompletePair G Y_left U_right ∧
      subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U' ∧
      (∀ z ∈ U_left, ∃ y ∈ Y_left, G.Adj y z) ∧
      (∀ w ∈ U_right, ∃ y ∈ bfsLayer G U' {u₀} 1 \ Y_left, G.Adj y w) := by
  set L₁ := bfsLayer G U' {u₀} 1
  set L₂ := bfsLayer G U' {u₀} 2
  let Δ_G := U'.card / 32
  have hΔ_pos : 1 ≤ Δ_G := by dsimp only [Δ_G]; omega
  let N₂ : V → Finset V := fun y => L₂.filter (fun z => G.Adj y z)
  have hL1_Δ : ∀ y ∈ L₁, (N₂ y).card ≤ Δ_G := by
    intro y hy
    have hyU' : y ∈ U' := bfsLayer_subset G U' {u₀} 1 hy
    have hsub : N₂ y ⊆ U'.filter (fun z => G.Adj y z) :=
      Finset.filter_subset_filter _ (bfsLayer_subset G U' {u₀} 2)
    have hle := Finset.card_le_card hsub
    have h32_deg := hU'_deg y hyU'
    dsimp only [Δ_G]
    omega
  obtain ⟨_, _, hL2_cov⟩ := bfs_layerTwo_cover_and_indepStep G hu₀
  have hpeel : ∀ (fuel : ℕ) (Y_acc : Finset V),
      Y_acc ⊆ L₁ →
      2 * (Y_acc.biUnion N₂).card < L₂.card →
      (L₁ \ Y_acc).card ≤ fuel →
      ∃ Y_left ⊆ L₁,
        L₂.card ≤ 2 * (Y_left.biUnion N₂).card ∧
        2 * (Y_left.biUnion N₂).card < L₂.card + 2 * Δ_G := by
    intro fuel
    induction fuel with
    | zero =>
      intro Y_acc _ h2U_lt hfuel0
      exfalso
      have hrem_emp : L₁ \ Y_acc = ∅ := Finset.card_eq_zero.mp (by omega)
      have hL₁_sub_Y : L₁ ⊆ Y_acc := Finset.sdiff_eq_empty_iff_subset.mp hrem_emp
      have hL₂_sub : L₂ ⊆ Y_acc.biUnion N₂ :=
        hL2_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left N₂ hL₁_sub_Y)
      have hle := Finset.card_le_card hL₂_sub
      omega
    | succ fuel ih =>
      intro Y_acc hYL₁ h2U_lt hfuel
      by_cases hrem_ne : (L₁ \ Y_acc).Nonempty
      · obtain ⟨y_next, hy_rem⟩ := hrem_ne
        obtain ⟨hy_L₁, _⟩ := Finset.mem_sdiff.mp hy_rem
        let Y' := insert y_next Y_acc
        have hY'_L₁ : Y' ⊆ L₁ := Finset.insert_subset_iff.mpr ⟨hy_L₁, hYL₁⟩
        have hbi_eq : Y'.biUnion N₂ = N₂ y_next ∪ Y_acc.biUnion N₂ := Finset.biUnion_insert
        by_cases hcross : L₂.card ≤ 2 * (Y'.biUnion N₂).card
        · refine ⟨Y', hY'_L₁, hcross, ?_⟩
          have hcard_le : (Y'.biUnion N₂).card ≤ (N₂ y_next).card + (Y_acc.biUnion N₂).card := by
            rw [hbi_eq]; exact Finset.card_union_le _ _
          have hNy_le : (N₂ y_next).card ≤ Δ_G := hL1_Δ y_next hy_L₁
          omega
        · have h2U'_lt : 2 * (Y'.biUnion N₂).card < L₂.card := Nat.lt_of_not_le hcross
          have hsdiff_eq : L₁ \ Y' = (L₁ \ Y_acc).erase y_next := by
            ext x
            simp only [Y', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          have hfuel' : (L₁ \ Y').card ≤ fuel := by
            rw [hsdiff_eq, Finset.card_erase_of_mem hy_rem]
            omega
          exact ih Y' hY'_L₁ h2U'_lt hfuel'
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty] at hrem_ne
        have hL₁_sub_Y : L₁ ⊆ Y_acc := Finset.sdiff_eq_empty_iff_subset.mp hrem_ne
        have hL₂_sub : L₂ ⊆ Y_acc.biUnion N₂ :=
          hL2_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left N₂ hL₁_sub_Y)
        have hle := Finset.card_le_card hL₂_sub
        omega
  have hL₂_pos : 0 < L₂.card := by omega
  obtain ⟨Y_left, hYL₁, hL2_le_2Ul, h2Ul_lt⟩ :=
    hpeel L₁.card ∅ (Finset.empty_subset _) (by simp [hL₂_pos]) (by simp)
  let U_left := Y_left.biUnion N₂
  let U_right := L₂ \ U_left
  have hUl_eq : U_left.card = (Y_left.biUnion N₂).card := rfl
  have hUl_L₂ : U_left ⊆ L₂ := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ L₂)
  have hUr_L₂ : U_right ⊆ L₂ := Finset.sdiff_subset
  have hdisj_lr : Disjoint U_left U_right := Finset.disjoint_sdiff
  have hunion_lr : U_left ∪ U_right = L₂ := Finset.union_sdiff_of_subset hUl_L₂
  have hcard_add : U_left.card + U_right.card = L₂.card := by
    rw [← Finset.card_union_of_disjoint hdisj_lr, hunion_lr]
  have h3_16 : 3 * U₀.card < 16 * U_left.card := by omega
  have h11_64 : 11 * U₀.card < 64 * U_right.card := by
    rw [← hUl_eq] at h2Ul_lt
    dsimp only [Δ_G] at h2Ul_lt
    omega
  have hbi_le : U_left.card ≤ Y_left.card * Δ_G := by
    calc U_left.card
        ≤ ∑ y ∈ Y_left, (N₂ y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Y_left, Δ_G := Finset.sum_le_sum (fun y hy => hL1_Δ y (hYL₁ hy))
      _ = Y_left.card * Δ_G := by rw [Finset.sum_const, smul_eq_mul]
  have h13_Y : 13 ≤ Y_left.card := by
    have h1 : 3 * U'.card < 8 * (Y_left.card * Δ_G) := by omega
    have h2 : 32 * Δ_G ≤ U'.card := Nat.mul_div_le U'.card 32
    nlinarith
  have hanti : IsAnticompletePair G Y_left U_right := by
    refine ⟨Finset.disjoint_left.mpr (fun x hxY hxR =>
      (Finset.mem_sdiff.mp (hUr_L₂ hxR)).2
        (bfsLayer_subset_iteratedBall G U' {u₀} 1 (hYL₁ hxY))),
      fun y hyY w hwR hadj => ?_⟩
    exact (Finset.mem_sdiff.mp hwR).2
      (Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨hUr_L₂ hwR, hadj⟩⟩)
  have hind_sum : subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U' :=
    subIndepNum_add_le_of_isAnticompletePair G
      (hYL₁.trans (bfsLayer_subset G U' {u₀} 1))
      (hUr_L₂.trans (bfsLayer_subset G U' {u₀} 2)) hanti
  have hUl_wit : ∀ z ∈ U_left, ∃ y ∈ Y_left, G.Adj y z := by
    intro z hz
    obtain ⟨y, hyY, hzN⟩ := Finset.mem_biUnion.mp hz
    exact ⟨y, hyY, (Finset.mem_filter.mp hzN).2⟩
  have hUr_wit : ∀ w ∈ U_right, ∃ y ∈ L₁ \ Y_left, G.Adj y w := by
    intro w hw
    obtain ⟨y, hyL₁, hwN⟩ := Finset.mem_biUnion.mp (hL2_cov (hUr_L₂ hw))
    have hadj : G.Adj y w := (Finset.mem_filter.mp hwN).2
    have hy_notY : y ∉ Y_left := fun hyY => hanti.2 y hyY w hw hadj
    exact ⟨y, Finset.mem_sdiff.mpr ⟨hyL₁, hy_notY⟩, hadj⟩
  exact ⟨Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj_lr, hunion_lr,
    h3_16, h11_64, h13_Y, hanti, hind_sum, hUl_wit, hUr_wit⟩

private theorem fifteenSixteenthsDrop_128_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W Y : Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_128 : W.card ≤ 128 * Y.card)
    (hdrop_16 : 16 * subIndepNum G Y ≤ 15 * subIndepNum G W) :
    (W.card : ℝ) ^ c * (subIndepNum G Y : ℝ) ^ E ≤
      (Y.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hE_128 : (c * Real.log (1 / (1 / 128 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
    have heq : (1 / (1 / 128 : ℝ)) = 128 := by norm_num
    rwa [heq]
  have hbig_r : (1 / 128 : ℝ) * (W.card : ℝ) ≤ (Y.card : ℝ) := by
    have : (W.card : ℝ) ≤ 128 * (Y.card : ℝ) := by exact_mod_cast hW_128
    linarith
  have hdrop_r : (subIndepNum G Y : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum G W : ℝ) := by
    have : (16 : ℝ) * (subIndepNum G Y : ℝ) ≤ 15 * (subIndepNum G W : ℝ) := by
      exact_mod_cast hdrop_16
    linarith
  exact linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_128 hbig_r hdrop_r

/-- **Primal `L_2` Cross-Half Active Forcing & `(15 / 16)`-Drop Potential Closure**:
Suppose `U_left, U_right ⊆ W` are disjoint (`3 * W.card < 16 * U_left.card`,
`11 * W.card < 64 * U_right.card`) on a `(1 / K₀)`-pure-pair-free active node `W` (`32 ≤ K₀`,
`1 ≤ W.card`). Defining the cross-edge active subsets
`U_left_act := U_left.filter (fun z => ∃ w ∈ U_right, G.Adj z w)` and
`U_right_act := U_right.filter (fun w => ∃ z ∈ U_left, G.Adj z w)`:
1. `K₀ * (U_left \ U_left_act).card < W.card` and **`5 * W.card < 32 * U_left_act.card`**,
2. `K₀ * (U_right \ U_right_act).card < W.card` and **`9 * W.card < 64 * U_right_act.card`**, and
3. Whenever `0 < c`, `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`, and `1 ≤ subIndepNum G W`,
   **either** `U_left_act` or `U_right_act` closes the scale-free potential directly via a
   `(15 / 16)`-drop, **or** **`15 * subIndepNum G W < 16 * subIndepNum G U_left_act` and
   `15 * subIndepNum G W < 16 * subIndepNum G U_right_act`**. -/
theorem primal_layerTwo_activeCrossHalves_and_dropClosure
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_left U_right : Finset V} {K₀ : ℕ}
    (hK₀ : 32 ≤ K₀) (_hW_pos : 1 ≤ W.card)
    (hUl_W : U_left ⊆ W) (hUr_W : U_right ⊆ W)
    (hdisj : Disjoint U_left U_right)
    (h3_16 : 3 * W.card < 16 * U_left.card)
    (h11_64 : 11 * W.card < 64 * U_right.card)
    (hno_pure : ¬ ∃ A B : Finset V,
      A ⊆ W ∧ B ⊆ W ∧ W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair G A B) :
    let U_left_act := U_left.filter (fun z => ∃ w ∈ U_right, G.Adj z w)
    let U_right_act := U_right.filter (fun w => ∃ z ∈ U_left, G.Adj z w)
    K₀ * (U_left \ U_left_act).card < W.card ∧
    5 * W.card < 32 * U_left_act.card ∧
    K₀ * (U_right \ U_right_act).card < W.card ∧
    9 * W.card < 64 * U_right_act.card ∧
    (∀ {c E : ℝ},
      0 < c →
      (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E →
      1 ≤ subIndepNum G W →
      (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) ∨
      (15 * subIndepNum G W < 16 * subIndepNum G U_left_act ∧
       15 * subIndepNum G W < 16 * subIndepNum G U_right_act)) := by
  let U_left_act := U_left.filter (fun z => ∃ w ∈ U_right, G.Adj z w)
  let U_right_act := U_right.filter (fun w => ∃ z ∈ U_left, G.Adj z w)
  let U_left_iso := U_left \ U_left_act
  let U_right_iso := U_right \ U_right_act
  have hanti_L : IsAnticompletePair G U_left_iso U_right := by
    refine ⟨hdisj.mono Finset.sdiff_subset (Finset.Subset.refl _), fun z hz w hw hadj => ?_⟩
    obtain ⟨hzUl, hz_not⟩ := Finset.mem_sdiff.mp hz
    exact hz_not (Finset.mem_filter.mpr ⟨hzUl, w, hw, hadj⟩)
  have hUr_K₀ : W.card ≤ K₀ * U_right.card := by
    have : 6 * U_right.card ≤ K₀ * U_right.card := Nat.mul_le_mul_right _ (by omega)
    omega
  have hUl_iso_lt : K₀ * U_left_iso.card < W.card := by
    by_contra hge
    exact hno_pure ⟨U_left_iso, U_right, Finset.sdiff_subset.trans hUl_W, hUr_W,
      Nat.le_of_not_lt hge, hUr_K₀, Or.inr hanti_L⟩
  have h32_iso_L : 32 * U_left_iso.card < W.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hK₀) hUl_iso_lt
  have hadd_L : U_left_iso.card + U_left_act.card = U_left.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U_left)
  have h5_32 : 5 * W.card < 32 * U_left_act.card := by omega
  have hanti_R : IsAnticompletePair G U_left U_right_iso := by
    refine ⟨hdisj.mono (Finset.Subset.refl _) Finset.sdiff_subset, fun z hz w hw hadj => ?_⟩
    obtain ⟨hwUr, hw_not⟩ := Finset.mem_sdiff.mp hw
    exact hw_not (Finset.mem_filter.mpr ⟨hwUr, z, hz, hadj⟩)
  have hUl_K₀ : W.card ≤ K₀ * U_left.card := by
    have : 6 * U_left.card ≤ K₀ * U_left.card := Nat.mul_le_mul_right _ (by omega)
    omega
  have hUr_iso_lt : K₀ * U_right_iso.card < W.card := by
    by_contra hge
    exact hno_pure ⟨U_left, U_right_iso, hUl_W, Finset.sdiff_subset.trans hUr_W,
      hUl_K₀, Nat.le_of_not_lt hge, Or.inr hanti_R⟩
  have h32_iso_R : 32 * U_right_iso.card < W.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hK₀) hUr_iso_lt
  have hadd_R : U_right_iso.card + U_right_act.card = U_right.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U_right)
  have h9_64 : 9 * W.card < 64 * U_right_act.card := by omega
  refine ⟨hUl_iso_lt, h5_32, hUr_iso_lt, h9_64, ?_⟩
  intro c E hc_pos hE_pivot ha_pos
  by_cases hdropL : 16 * subIndepNum G U_left_act ≤ 15 * subIndepNum G W
  · left
    have hsub : U_left_act ⊆ W := (Finset.filter_subset _ U_left).trans hUl_W
    have hltW : U_left_act.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hsub) (fun heq => ?_)
      have h_eq : U_left_act = W := Finset.eq_of_subset_of_card_le hsub heq.ge
      rw [h_eq] at hdropL; omega
    exact ⟨U_left_act, hsub, Finset.card_pos.mp (by omega), hltW,
      fifteenSixteenthsDrop_128_closes_scaleFree_potential G hc_pos hE_pivot (by omega) hdropL⟩
  · by_cases hdropR : 16 * subIndepNum G U_right_act ≤ 15 * subIndepNum G W
    · left
      have hsub : U_right_act ⊆ W := (Finset.filter_subset _ U_right).trans hUr_W
      have hltW : U_right_act.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hsub) (fun heq => ?_)
        have h_eq : U_right_act = W := Finset.eq_of_subset_of_card_le hsub heq.ge
        rw [h_eq] at hdropR; omega
      exact ⟨U_right_act, hsub, Finset.card_pos.mp (by omega), hltW,
        fifteenSixteenthsDrop_128_closes_scaleFree_potential G hc_pos hE_pivot (by omega) hdropR⟩
    · right
      exact ⟨Nat.lt_of_not_le hdropL, Nat.lt_of_not_le hdropR⟩

/-- **Primal `L_2` Cross-Half Edge Trichotomy (`L_1`-Chord / Shared `L_1`-Bridge / Induced `C_5`)**:
For any cross-edge `G.Adj z_L z_R` between `z_L ∈ bfsLayer G U' {u₀} 2` (with `y_L ∈ Y_left ⊆ L_1(u₀)`,
`G.Adj y_L z_L`) and `z_R ∈ U_right ⊆ bfsLayer G U' {u₀} 2` (`IsAnticompletePair G Y_left U_right`,
`y_R ∈ L_1(u₀) \ Y_left`, `G.Adj y_R z_R`), **either** `G.Adj y_L y_R`, **or** `G.Adj y_R z_L`,
**or** `HasInducedC5 G (iteratedBall G U' {u₀} 2)`. -/
theorem bfs_layerTwo_crossHalfEdge_chord_or_bridge_or_c5
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U' Y_left U_right : Finset V} {u₀ y_L y_R z_L z_R : V}
    (hu₀ : u₀ ∈ U')
    (hYL₁ : Y_left ⊆ bfsLayer G U' {u₀} 1)
    (hUr_L₂ : U_right ⊆ bfsLayer G U' {u₀} 2)
    (hanti : IsAnticompletePair G Y_left U_right)
    (hy_L : y_L ∈ Y_left)
    (hy_R : y_R ∈ bfsLayer G U' {u₀} 1 \ Y_left)
    (hz_L : z_L ∈ bfsLayer G U' {u₀} 2)
    (hz_R : z_R ∈ U_right)
    (hadj_Lz : G.Adj y_L z_L)
    (hadj_Rz : G.Adj y_R z_R)
    (hadj_cross : G.Adj z_L z_R) :
    G.Adj y_L y_R ∨ G.Adj y_R z_L ∨ HasInducedC5 G (iteratedBall G U' {u₀} 2) := by
  by_cases hchord : G.Adj y_L y_R
  · exact Or.inl hchord
  · by_cases hbridge : G.Adj y_R z_L
    · exact Or.inr (Or.inl hbridge)
    · right; right
      have hy_R_L1 : y_R ∈ bfsLayer G U' {u₀} 1 := (Finset.mem_sdiff.mp hy_R).1
      have hnot_LzR : ¬ G.Adj y_L z_R := hanti.2 y_L hy_L z_R hz_R
      exact bfs_layerTwo_privateEdge_hasInducedC5 G hu₀
        (hYL₁ hy_L) hy_R_L1 hchord hz_L (hUr_L₂ hz_R)
        hadj_Lz hbridge hnot_LzR hadj_Rz hadj_cross

/-- **`5`-Hole-Free `B_2(u₀)` with Cut-Anticomplete `L_1(u₀)` Forces `≥ 2` `L_1`-Neighbors on Every
Active Left Vertex `z_L ∈ U_left_act`**:
Whenever `¬ HasInducedC5 G (iteratedBall G U' {u₀} 2)` and
`IsAnticompletePair G Y_left (bfsLayer G U' {u₀} 1 \ Y_left)` (in particular whenever `L_1(u₀)` is an
independent set), **every** `z_L ∈ U_left_act` has neighbors in **both** `Y_left` and
`bfsLayer G U' {u₀} 1 \ Y_left`, forcing `2 ≤ ((bfsLayer G U' {u₀} 1).filter (fun y => G.Adj y z_L)).card`. -/
theorem bfs_layerTwo_fiveHoleFree_activeLeft_twoNeighbors
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U' Y_left U_left U_right : Finset V} {u₀ : V}
    (hu₀ : u₀ ∈ U')
    (hYL₁ : Y_left ⊆ bfsLayer G U' {u₀} 1)
    (hUl_L₂ : U_left ⊆ bfsLayer G U' {u₀} 2)
    (hUr_L₂ : U_right ⊆ bfsLayer G U' {u₀} 2)
    (hanti : IsAnticompletePair G Y_left U_right)
    (hUl_wit : ∀ z ∈ U_left, ∃ y ∈ Y_left, G.Adj y z)
    (hno_c5 : ¬ HasInducedC5 G (iteratedBall G U' {u₀} 2))
    (hL1_cut : IsAnticompletePair G Y_left (bfsLayer G U' {u₀} 1 \ Y_left)) :
    ∀ z_L ∈ U_left.filter (fun z => ∃ w ∈ U_right, G.Adj z w),
      (∃ y_L ∈ Y_left, G.Adj y_L z_L) ∧
      (∃ y_R ∈ bfsLayer G U' {u₀} 1 \ Y_left, G.Adj y_R z_L) ∧
      2 ≤ ((bfsLayer G U' {u₀} 1).filter (fun y => G.Adj y z_L)).card := by
  obtain ⟨_, _, hL2_cov⟩ := bfs_layerTwo_cover_and_indepStep G hu₀
  intro z_L hz_act
  obtain ⟨hz_Ul, z_R, hz_Ur, hadj_cross⟩ := Finset.mem_filter.mp hz_act
  obtain ⟨y_L, hy_L, hadj_Lz⟩ := hUl_wit z_L hz_Ul
  obtain ⟨y_R, hy_R_L1, hzR_N⟩ := Finset.mem_biUnion.mp (hL2_cov (hUr_L₂ hz_Ur))
  have hadj_Rz : G.Adj y_R z_R := (Finset.mem_filter.mp hzR_N).2
  have hy_R_sdiff : y_R ∈ bfsLayer G U' {u₀} 1 \ Y_left :=
    Finset.mem_sdiff.mpr ⟨hy_R_L1, fun hyY => hanti.2 y_R hyY z_R hz_Ur hadj_Rz⟩
  rcases bfs_layerTwo_crossHalfEdge_chord_or_bridge_or_c5 G hu₀ hYL₁ hUr_L₂ hanti
      hy_L hy_R_sdiff (hUl_L₂ hz_Ul) hz_Ur hadj_Lz hadj_Rz hadj_cross with
    hchord | hbridge | hc5
  · exact False.elim (hL1_cut.2 y_L hy_L y_R hy_R_sdiff hchord)
  · have hne_y : y_L ≠ y_R := fun h => (Finset.mem_sdiff.mp hy_R_sdiff).2 (h ▸ hy_L)
    have hpair_sub :
        ({y_L, y_R} : Finset V) ⊆ (bfsLayer G U' {u₀} 1).filter (fun y => G.Adj y z_L) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy2
      · exact Finset.mem_filter.mpr ⟨hYL₁ hy_L, hadj_Lz⟩
      · rw [Finset.mem_singleton.mp hy2]
        exact Finset.mem_filter.mpr ⟨hy_R_L1, hbridge⟩
    have hcard2 : ({y_L, y_R} : Finset V).card = 2 := Finset.card_pair hne_y
    exact ⟨⟨y_L, hy_L, hadj_Lz⟩, ⟨y_R, hy_R_sdiff, hbridge⟩,
      by rw [← hcard2]; exact Finset.card_le_card hpair_sub⟩
  · exact False.elim (hno_c5 hc5)

/-! ## Part 2: Dual Max-Co-Degree Midpoint Active Cross-Non-Edges, `P_4`, & Dual `C_6` Confinement -/

/-- **Witness-Equipped Dual Max-Co-Degree Root Complete-Split Dichotomy**:
On any nonempty `U ⊆ W` with max non-degree `Δ` at `r_star ∈ U` (`1 ≤ Δ`, `8 * (Δ + 1) ≤ U.card`),
setting `L₁ := U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)` and `B₁ := insert r_star L₁`:
1. **Either** `Out₂ ⊆ U` satisfies `7 * U.card < 16 * Out₂.card`, `IsCompletePair G B₁ Out₂`, and
   `subCliqueNum G B₁ + subCliqueNum G Out₂ ≤ subCliqueNum G U`,
2. **Or** midpoint peeling across `L₁` produces `Y₀ ⊆ L₁` and a disjoint partition
   `U_left₀ ∪ U_right₀ = U \ B₁` satisfying **`7 * U.card ≤ 16 * U_left₀.card`**
   (hence **`7 * W.card < 64 * U_left₀.card`** whenever `W.card < 4 * U.card`),
   `5 * U.card < 16 * U_right₀.card`, `7 * U.card ≤ 16 * Δ * Y₀.card`, `1 ≤ Y₀.card`,
   `subIndepNum G Y₀ + 1 ≤ subIndepNum G U`, `IsCompletePair G Y₀ U_right₀`,
   `subCliqueNum G Y₀ + subCliqueNum G U_right₀ ≤ subCliqueNum G U`,
   **`∀ z ∈ U_left₀, G.Adj r_star z ∧ ∃ y ∈ Y₀, y ≠ z ∧ ¬ G.Adj y z`**, and
   **`∀ w ∈ U_right₀, G.Adj r_star w`**. -/
theorem maxCoDeg_midpoint_activeSplit
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {r_star : V} {Δ : ℕ}
    (hr_U : r_star ∈ U)
    (hr_deg : (U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)).card = Δ)
    (hmax : ∀ u ∈ U, (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ Δ)
    (_hΔ_pos : 1 ≤ Δ) (h8Δ : 8 * (Δ + 1) ≤ U.card) :
    let L₁ := U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)
    let B₁ := insert r_star L₁
    (∃ Out₂ ⊆ U,
      7 * U.card < 16 * Out₂.card ∧
      IsCompletePair G B₁ Out₂ ∧
      subCliqueNum G B₁ + subCliqueNum G Out₂ ≤ subCliqueNum G U) ∨
    (∃ (Y₀ U_left₀ U_right₀ : Finset V),
      Y₀ ⊆ L₁ ∧
      U_left₀ ⊆ U \ B₁ ∧
      U_right₀ ⊆ U \ B₁ ∧
      Disjoint U_left₀ U_right₀ ∧
      U_left₀ ∪ U_right₀ = U \ B₁ ∧
      (U \ B₁).card ≤ 2 * U_left₀.card ∧
      7 * U.card ≤ 16 * U_left₀.card ∧
      5 * U.card < 16 * U_right₀.card ∧
      7 * U.card ≤ 16 * Δ * Y₀.card ∧
      1 ≤ Y₀.card ∧
      subIndepNum G Y₀ + 1 ≤ subIndepNum G U ∧
      IsCompletePair G Y₀ U_right₀ ∧
      subCliqueNum G Y₀ + subCliqueNum G U_right₀ ≤ subCliqueNum G U ∧
      (∀ z ∈ U_left₀, G.Adj r_star z ∧ ∃ y ∈ Y₀, y ≠ z ∧ ¬ G.Adj y z) ∧
      (∀ w ∈ U_right₀, G.Adj r_star w)) := by
  set L₁ := U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)
  set B₁ := insert r_star L₁
  have hL₁_U : L₁ ⊆ U := Finset.filter_subset _ U
  have hB₁_U : B₁ ⊆ U := Finset.insert_subset_iff.mpr ⟨hr_U, hL₁_U⟩
  have hr_not_L₁ : r_star ∉ L₁ := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hB₁_card : B₁.card = Δ + 1 := by
    rw [Finset.card_insert_of_notMem hr_not_L₁, hr_deg]
  have hanti_rL₁ : IsAnticompletePair G {r_star} L₁ := by
    refine ⟨Finset.disjoint_singleton_left.mpr hr_not_L₁, fun x hx y hy => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    exact (Finset.mem_filter.mp hy).2.2
  have hind_L₁ : subIndepNum G L₁ + 1 ≤ subIndepNum G U := by
    have h1 := subIndepNum_add_le_of_isAnticompletePair G
      (Finset.singleton_subset_iff.mpr hr_U) hL₁_U hanti_rL₁
    have hsing : 1 ≤ subIndepNum G ({r_star} : Finset V) :=
      one_le_subIndepNum (Finset.singleton_nonempty r_star)
    omega
  set U' := U \ B₁
  have hU'_U : U' ⊆ U := Finset.sdiff_subset
  have hU'_card_add : U'.card + B₁.card = U.card := Finset.card_sdiff_add_card_eq_card hB₁_U
  have h7U_8U' : 7 * U.card ≤ 8 * U'.card := by omega
  have hr_adj_U' : ∀ z ∈ U', G.Adj r_star z := by
    intro z hz
    obtain ⟨hzU, hz_notB₁⟩ := Finset.mem_sdiff.mp hz
    have hne : r_star ≠ z := fun h => hz_notB₁ (h ▸ Finset.mem_insert_self r_star L₁)
    by_contra hnot_adj
    exact hz_notB₁ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzU, hne, hnot_adj⟩))
  let M' : V → Finset V := fun y => U'.filter (fun z => y ≠ z ∧ ¬ G.Adj y z)
  have hM'_le : ∀ y ∈ L₁, (M' y).card ≤ Δ := by
    intro y hy
    have hsub : M' y ⊆ U.filter (fun z => y ≠ z ∧ ¬ G.Adj y z) :=
      Finset.filter_subset_filter _ hU'_U
    exact (Finset.card_le_card hsub).trans (hmax y (hL₁_U hy))
  set L₂ := L₁.biUnion M'
  have hL₂_U' : L₂ ⊆ U' := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ U')
  by_cases hL₂_small : 2 * L₂.card < U'.card
  · left
    let Out₂ := U' \ L₂
    have hOut_U' : Out₂ ⊆ U' := Finset.sdiff_subset
    have hOut_U : Out₂ ⊆ U := hOut_U'.trans hU'_U
    have hOut_card_add : Out₂.card + L₂.card = U'.card := Finset.card_sdiff_add_card_eq_card hL₂_U'
    have hcomp_B₁_Out : IsCompletePair G B₁ Out₂ := by
      refine ⟨Finset.disjoint_left.mpr
        (fun x hxB hxOut => (Finset.mem_sdiff.mp (hOut_U' hxOut)).2 hxB),
        fun x hxB z hzOut => ?_⟩
      obtain ⟨hzU', hz_notL₂⟩ := Finset.mem_sdiff.mp hzOut
      rcases Finset.mem_insert.mp hxB with rfl | hxL₁
      · exact hr_adj_U' z hzU'
      · have hxz_ne : x ≠ z := fun h =>
          (Finset.mem_sdiff.mp hzU').2 (h ▸ Finset.mem_insert_of_mem hxL₁)
        by_contra hnot_adj
        exact hz_notL₂
          (Finset.mem_biUnion.mpr ⟨x, hxL₁, Finset.mem_filter.mpr ⟨hzU', hxz_ne, hnot_adj⟩⟩)
    exact ⟨Out₂, hOut_U, by omega, hcomp_B₁_Out,
      subCliqueNum_add_le_of_isCompletePair G hB₁_U hOut_U hcomp_B₁_Out⟩
  · right
    have hU'_le_2L₂ : U'.card ≤ 2 * L₂.card := Nat.le_of_not_lt hL₂_small
    have hpeel : ∀ (fuel : ℕ) (Y_acc : Finset V),
        Y_acc ⊆ L₁ →
        2 * (Y_acc.biUnion M').card < U'.card →
        (L₁ \ Y_acc).card ≤ fuel →
        ∃ Y₀ ⊆ L₁,
          U'.card ≤ 2 * (Y₀.biUnion M').card ∧
          2 * (Y₀.biUnion M').card < U'.card + 2 * Δ := by
      intro fuel
      induction fuel with
      | zero =>
        intro Y_acc _ h2U_lt hfuel0
        exfalso
        have hrem_emp : L₁ \ Y_acc = ∅ := Finset.card_eq_zero.mp (by omega)
        have hL₁_sub_Y : L₁ ⊆ Y_acc := Finset.sdiff_eq_empty_iff_subset.mp hrem_emp
        have hL₂_sub : L₂ ⊆ Y_acc.biUnion M' :=
          Finset.biUnion_subset_biUnion_of_subset_left M' hL₁_sub_Y
        have hle := Finset.card_le_card hL₂_sub
        omega
      | succ fuel ih =>
        intro Y_acc hYL₁ h2U_lt hfuel
        by_cases hrem_ne : (L₁ \ Y_acc).Nonempty
        · obtain ⟨y_next, hy_rem⟩ := hrem_ne
          obtain ⟨hy_L₁, _⟩ := Finset.mem_sdiff.mp hy_rem
          let Y' := insert y_next Y_acc
          have hY'_L₁ : Y' ⊆ L₁ := Finset.insert_subset_iff.mpr ⟨hy_L₁, hYL₁⟩
          have hbi_eq : Y'.biUnion M' = M' y_next ∪ Y_acc.biUnion M' := Finset.biUnion_insert
          by_cases hcross : U'.card ≤ 2 * (Y'.biUnion M').card
          · refine ⟨Y', hY'_L₁, hcross, ?_⟩
            have hcard_le : (Y'.biUnion M').card ≤ (M' y_next).card + (Y_acc.biUnion M').card := by
              rw [hbi_eq]; exact Finset.card_union_le _ _
            have hMy_le : (M' y_next).card ≤ Δ := hM'_le y_next hy_L₁
            omega
          · have h2U'_lt : 2 * (Y'.biUnion M').card < U'.card := Nat.lt_of_not_le hcross
            have hsdiff_eq : L₁ \ Y' = (L₁ \ Y_acc).erase y_next := by
              ext x
              simp only [Y', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              tauto
            have hfuel' : (L₁ \ Y').card ≤ fuel := by
              rw [hsdiff_eq, Finset.card_erase_of_mem hy_rem]
              omega
            exact ih Y' hY'_L₁ h2U'_lt hfuel'
        · exfalso
          rw [Finset.not_nonempty_iff_eq_empty] at hrem_ne
          have hL₁_sub_Y : L₁ ⊆ Y_acc := Finset.sdiff_eq_empty_iff_subset.mp hrem_ne
          have hL₂_sub : L₂ ⊆ Y_acc.biUnion M' :=
            Finset.biUnion_subset_biUnion_of_subset_left M' hL₁_sub_Y
          have hle := Finset.card_le_card hL₂_sub
          omega
    have hU'_pos : 0 < U'.card := by omega
    obtain ⟨Y₀, hY₀_L₁, hU'_le_2Ul, h2Ul_lt⟩ :=
      hpeel L₁.card ∅ (Finset.empty_subset _) (by simp [hU'_pos]) (by simp)
    let U_left₀ := Y₀.biUnion M'
    let U_right₀ := U' \ U_left₀
    have hUl_eq : U_left₀.card = (Y₀.biUnion M').card := rfl
    have hΔ_lt : 8 * Δ < U.card := by omega
    have hUl_U' : U_left₀ ⊆ U' := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ U')
    have hUr_U' : U_right₀ ⊆ U' := Finset.sdiff_subset
    have hdisj_lr : Disjoint U_left₀ U_right₀ := Finset.disjoint_sdiff
    have hunion_lr : U_left₀ ∪ U_right₀ = U' := Finset.union_sdiff_of_subset hUl_U'
    have hcard_add : U_left₀.card + U_right₀.card = U'.card := by
      rw [← Finset.card_union_of_disjoint hdisj_lr, hunion_lr]
    have hbi_le : U_left₀.card ≤ Y₀.card * Δ := by
      calc U_left₀.card
          ≤ ∑ y ∈ Y₀, (M' y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ Y₀, Δ := Finset.sum_le_sum (fun y hy => hM'_le y (hY₀_L₁ hy))
        _ = Y₀.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    have h7_16_Y : 7 * U.card ≤ 16 * Δ * Y₀.card := by nlinarith
    have hY₀_pos : 1 ≤ Y₀.card := by
      by_contra h0
      have heq0 : Y₀.card = 0 := by omega
      rw [heq0, mul_zero] at h7_16_Y
      omega
    have hcomp_YU : IsCompletePair G Y₀ U_right₀ := by
      refine ⟨Finset.disjoint_left.mpr (fun x hxY hxR =>
        (Finset.mem_sdiff.mp (hUr_U' hxR)).2 (Finset.mem_insert_of_mem (hY₀_L₁ hxY))),
        fun y hyY z hzR => ?_⟩
      obtain ⟨hzU', hz_notU⟩ := Finset.mem_sdiff.mp hzR
      have hyz_ne : y ≠ z := fun h =>
        (Finset.mem_sdiff.mp hzU').2 (h ▸ Finset.mem_insert_of_mem (hY₀_L₁ hyY))
      by_contra hnot_adj
      exact hz_notU
        (Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨hzU', hyz_ne, hnot_adj⟩⟩)
    have hUl_wit : ∀ z ∈ U_left₀, G.Adj r_star z ∧ ∃ y ∈ Y₀, y ≠ z ∧ ¬ G.Adj y z := by
      intro z hz
      obtain ⟨y, hyY, hzM⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hzU', hne_yz, hnadj⟩ := Finset.mem_filter.mp hzM
      exact ⟨hr_adj_U' z hzU', y, hyY, hne_yz, hnadj⟩
    exact ⟨Y₀, U_left₀, U_right₀, hY₀_L₁, hUl_U', hUr_U', hdisj_lr, hunion_lr,
      hU'_le_2Ul, by omega, by omega, h7_16_Y, hY₀_pos,
      (Nat.add_le_add_right (subIndepNum_mono hY₀_L₁) 1).trans hind_L₁,
      hcomp_YU,
      subCliqueNum_add_le_of_isCompletePair G (hY₀_L₁.trans hL₁_U) (hUr_U'.trans hU'_U) hcomp_YU,
      hUl_wit, fun w hw => hr_adj_U' w (hUr_U' hw)⟩

/-- **Dual Midpoint Cross-Half Active Non-Edge Forcing & `(15 / 16)`-Drop Potential Closure**:
Suppose `U_left₀, U_right₀ ⊆ W` are disjoint (`7 * W.card < 64 * U_left₀.card`,
`5 * W.card < 64 * U_right₀.card`) on a `(1 / K₀)`-pure-pair-free active node `W` (`32 ≤ K₀`,
`1 ≤ W.card`). Defining the cross-non-edge active subsets
`U_left₀_act := U_left₀.filter (fun z => ∃ w ∈ U_right₀, ¬ G.Adj z w)` and
`U_right₀_act := U_right₀.filter (fun w => ∃ z ∈ U_left₀, ¬ G.Adj z w)`:
1. `K₀ * (U_left₀ \ U_left₀_act).card < W.card` and **`5 * W.card < 64 * U_left₀_act.card`**,
2. `K₀ * (U_right₀ \ U_right₀_act).card < W.card` and **`3 * W.card < 64 * U_right₀_act.card`**, and
3. Whenever `0 < c`, `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`, and `1 ≤ subIndepNum G W`,
   **either** `U_left₀_act` or `U_right₀_act` closes the scale-free potential directly via a
   `(15 / 16)`-drop (`W.card < 128 * card`), **or**
   **`15 * subIndepNum G W < 16 * subIndepNum G U_left₀_act` and
   `15 * subIndepNum G W < 16 * subIndepNum G U_right₀_act`**. -/
theorem dual_midpoint_activeCrossNonEdges_and_dropClosure
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_left₀ U_right₀ : Finset V} {K₀ : ℕ}
    (hK₀ : 32 ≤ K₀) (_hW_pos : 1 ≤ W.card)
    (hUl_W : U_left₀ ⊆ W) (hUr_W : U_right₀ ⊆ W)
    (hdisj : Disjoint U_left₀ U_right₀)
    (h7_64 : 7 * W.card < 64 * U_left₀.card)
    (h5_64 : 5 * W.card < 64 * U_right₀.card)
    (hno_pure : ¬ ∃ A B : Finset V,
      A ⊆ W ∧ B ⊆ W ∧ W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair G A B) :
    let U_left₀_act := U_left₀.filter (fun z => ∃ w ∈ U_right₀, ¬ G.Adj z w)
    let U_right₀_act := U_right₀.filter (fun w => ∃ z ∈ U_left₀, ¬ G.Adj z w)
    K₀ * (U_left₀ \ U_left₀_act).card < W.card ∧
    5 * W.card < 64 * U_left₀_act.card ∧
    K₀ * (U_right₀ \ U_right₀_act).card < W.card ∧
    3 * W.card < 64 * U_right₀_act.card ∧
    (∀ {c E : ℝ},
      0 < c →
      (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E →
      1 ≤ subIndepNum G W →
      (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) ∨
      (15 * subIndepNum G W < 16 * subIndepNum G U_left₀_act ∧
       15 * subIndepNum G W < 16 * subIndepNum G U_right₀_act)) := by
  let U_left₀_act := U_left₀.filter (fun z => ∃ w ∈ U_right₀, ¬ G.Adj z w)
  let U_right₀_act := U_right₀.filter (fun w => ∃ z ∈ U_left₀, ¬ G.Adj z w)
  let U_left₀_clq := U_left₀ \ U_left₀_act
  let U_right₀_clq := U_right₀ \ U_right₀_act
  have hcomp_L : IsCompletePair G U_left₀_clq U_right₀ := by
    refine ⟨hdisj.mono Finset.sdiff_subset (Finset.Subset.refl _), fun z hz w hw => ?_⟩
    obtain ⟨hzUl, hz_not⟩ := Finset.mem_sdiff.mp hz
    by_contra hnadj
    exact hz_not (Finset.mem_filter.mpr ⟨hzUl, w, hw, hnadj⟩)
  have hUr_K₀ : W.card ≤ K₀ * U_right₀.card := by
    have : 13 * U_right₀.card ≤ K₀ * U_right₀.card := Nat.mul_le_mul_right _ (by omega)
    omega
  have hUl_clq_lt : K₀ * U_left₀_clq.card < W.card := by
    by_contra hge
    exact hno_pure ⟨U_left₀_clq, U_right₀, Finset.sdiff_subset.trans hUl_W, hUr_W,
      Nat.le_of_not_lt hge, hUr_K₀, Or.inl hcomp_L⟩
  have h32_clq_L : 32 * U_left₀_clq.card < W.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hK₀) hUl_clq_lt
  have hadd_L : U_left₀_clq.card + U_left₀_act.card = U_left₀.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U_left₀)
  have h5_64_act : 5 * W.card < 64 * U_left₀_act.card := by omega
  have hcomp_R : IsCompletePair G U_left₀ U_right₀_clq := by
    refine ⟨hdisj.mono (Finset.Subset.refl _) Finset.sdiff_subset, fun z hz w hw => ?_⟩
    obtain ⟨hwUr, hw_not⟩ := Finset.mem_sdiff.mp hw
    by_contra hnadj
    exact hw_not (Finset.mem_filter.mpr ⟨hwUr, z, hz, hnadj⟩)
  have hUl_K₀ : W.card ≤ K₀ * U_left₀.card := by
    have : 10 * U_left₀.card ≤ K₀ * U_left₀.card := Nat.mul_le_mul_right _ (by omega)
    omega
  have hUr_clq_lt : K₀ * U_right₀_clq.card < W.card := by
    by_contra hge
    exact hno_pure ⟨U_left₀, U_right₀_clq, hUl_W, Finset.sdiff_subset.trans hUr_W,
      hUl_K₀, Nat.le_of_not_lt hge, Or.inl hcomp_R⟩
  have h32_clq_R : 32 * U_right₀_clq.card < W.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hK₀) hUr_clq_lt
  have hadd_R : U_right₀_clq.card + U_right₀_act.card = U_right₀.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U_right₀)
  have h3_64_act : 3 * W.card < 64 * U_right₀_act.card := by omega
  refine ⟨hUl_clq_lt, h5_64_act, hUr_clq_lt, h3_64_act, ?_⟩
  intro c E hc_pos hE_pivot ha_pos
  by_cases hdropL : 16 * subIndepNum G U_left₀_act ≤ 15 * subIndepNum G W
  · left
    have hsub : U_left₀_act ⊆ W := (Finset.filter_subset _ U_left₀).trans hUl_W
    have hltW : U_left₀_act.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hsub) (fun heq => ?_)
      have h_eq : U_left₀_act = W := Finset.eq_of_subset_of_card_le hsub heq.ge
      rw [h_eq] at hdropL; omega
    exact ⟨U_left₀_act, hsub, Finset.card_pos.mp (by omega), hltW,
      fifteenSixteenthsDrop_128_closes_scaleFree_potential G hc_pos hE_pivot (by omega) hdropL⟩
  · by_cases hdropR : 16 * subIndepNum G U_right₀_act ≤ 15 * subIndepNum G W
    · left
      have hsub : U_right₀_act ⊆ W := (Finset.filter_subset _ U_right₀).trans hUr_W
      have hltW : U_right₀_act.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hsub) (fun heq => ?_)
        have h_eq : U_right₀_act = W := Finset.eq_of_subset_of_card_le hsub heq.ge
        rw [h_eq] at hdropR; omega
      exact ⟨U_right₀_act, hsub, Finset.card_pos.mp (by omega), hltW,
        fifteenSixteenthsDrop_128_closes_scaleFree_potential G hc_pos hE_pivot (by omega) hdropR⟩
    · right
      exact ⟨Nat.lt_of_not_le hdropL, Nat.lt_of_not_le hdropR⟩

/-- **Dual Cross-Half Non-Edge Induced-`P_4` & Induced-`C_5` / `C_6` Common-Neighbor Confinement**:
Suppose `r_star, y_L, z_L, z_R ∈ U` satisfy `¬ G.Adj r_star y_L`, `G.Adj r_star z_L`,
`G.Adj r_star z_R`, `¬ G.Adj y_L z_L`, `G.Adj y_L z_R`, and `¬ G.Adj z_L z_R` (which holds for
**every** cross-half non-edge `z_L ∈ U_left₀`, `z_R ∈ U_right₀` with `Y₀`-non-neighbor `y_L ∈ Y₀`
since `IsCompletePair G Y₀ U_right₀`). Then:
1. `(y_L, z_R, r_star, z_L)` is an **induced `P_4`** in `G[U]` (`HasInducedP4 G U`), and
2. For **every** `y_R ∈ U` with `¬ G.Adj r_star y_R` and `¬ G.Adj y_R z_R` (i.e. `y_R ∈ L₁`
   non-adjacent to `z_R`), **either**:
   * `¬ G.Adj y_R z_L` (`y_R` is a shared `L₁` non-neighbor of both `z_L` and `z_R`),
   * `G.Adj y_L y_R ∧ HasInducedC5 G U` (`(r_star, z_L, y_R, y_L, z_R)` induces `C_5` in `G[U]`), **or**
   * `¬ G.Adj y_L y_R` (`{r_star, y_L, y_R}` is a `3`-independent set in `G`), and whenever
     `InducedFree (cycleGraph 6) G`, **every** common `G`-neighbor `w` of `y_L` and `y_R` satisfies
     **`G.Adj r_star w ∨ G.Adj z_L w ∨ G.Adj z_R w`** (otherwise `(r_star, z_L, y_R, w, y_L, z_R)`
     induces `C_6`). -/
theorem dual_crossHalfNonEdge_inducesP4_and_c5_or_c6Confinement_of_inducedFree_cycleGraph_six
    {V : Type*} {G : SimpleGraph V}
    {U : Finset V} {r_star y_L z_L z_R : V}
    (hr : r_star ∈ U) (hy_L : y_L ∈ U) (hz_L : z_L ∈ U) (hz_R : z_R ∈ U)
    (hn_ryL : ¬ G.Adj r_star y_L)
    (ha_rzL : G.Adj r_star z_L) (ha_rzR : G.Adj r_star z_R)
    (hn_yLzL : ¬ G.Adj y_L z_L) (ha_yLzR : G.Adj y_L z_R)
    (hn_cross : ¬ G.Adj z_L z_R) :
    HasInducedP4 G U ∧
    (∀ y_R ∈ U, ¬ G.Adj r_star y_R → ¬ G.Adj y_R z_R →
      ¬ G.Adj y_R z_L ∨
      (G.Adj y_L y_R ∧ HasInducedC5 G U) ∨
      (¬ G.Adj y_L y_R ∧
        (InducedFree (cycleGraph 6) G →
          ∀ w : V, G.Adj y_L w → G.Adj y_R w →
            G.Adj r_star w ∨ G.Adj z_L w ∨ G.Adj z_R w))) := by
  have hp4 : HasInducedP4 G U :=
    ⟨y_L, hy_L, z_R, hz_R, r_star, hr, z_L, hz_L,
      ha_yLzR, ha_rzR.symm, ha_rzL,
      fun h => hn_ryL h.symm, hn_yLzL, fun h => hn_cross h.symm⟩
  refine ⟨hp4, fun y_R hy_R hn_ryR hn_yRzR => ?_⟩
  by_cases ha_yRzL : G.Adj y_R z_L
  · by_cases ha_yLyR : G.Adj y_L y_R
    · right; left
      refine ⟨ha_yLyR, r_star, hr, z_L, hz_L, y_R, hy_R, y_L, hy_L, z_R, hz_R,
        ha_rzL, ha_yRzL.symm, ha_yLyR.symm, ha_yLzR, ha_rzR.symm,
        hn_ryR, hn_ryL, fun h => hn_yLzL h.symm, hn_cross, hn_yRzR⟩
    · right; right
      refine ⟨ha_yLyR, fun hfree w ha_yLw ha_yRw => ?_⟩
      by_contra hnone
      push Not at hnone
      obtain ⟨hn_rw, hn_zLw, hn_zRw⟩ := hnone
      let v : Fin 6 → V := ![r_star, z_L, y_R, w, y_L, z_R]
      refine no_adjIff_hom_of_inducedFree_cycleGraph_six hfree v (fun i j => ?_)
      have ha_zLyR : G.Adj z_L y_R := ha_yRzL.symm
      have ha_wyL : G.Adj w y_L := ha_yLw.symm
      have ha_zRr : G.Adj z_R r_star := ha_rzR.symm
      have ha_zLr : G.Adj z_L r_star := ha_rzL.symm
      have ha_wyR : G.Adj w y_R := ha_yRw.symm
      have ha_zRyL : G.Adj z_R y_L := ha_yLzR.symm
      have hn_yr : ¬ G.Adj y_R r_star := fun h => hn_ryR h.symm
      have hn_wr : ¬ G.Adj w r_star := fun h => hn_rw h.symm
      have hn_yLr : ¬ G.Adj y_L r_star := fun h => hn_ryL h.symm
      have hn_wzL : ¬ G.Adj w z_L := fun h => hn_zLw h.symm
      have hn_zLyL : ¬ G.Adj z_L y_L := fun h => hn_yLzL h.symm
      have hn_zRzL : ¬ G.Adj z_R z_L := fun h => hn_cross h.symm
      have hn_yRyL : ¬ G.Adj y_R y_L := fun h => ha_yLyR h.symm
      have hn_zRyR : ¬ G.Adj z_R y_R := fun h => hn_yRzR h.symm
      have hn_wzR : ¬ G.Adj w z_R := fun h => hn_zRw h.symm
      fin_cases i <;> fin_cases j <;>
        simp [v, cycleGraph, ha_rzL, ha_zLyR, ha_yRw, ha_wyL, ha_yLzR, ha_zRr,
          ha_zLr, ha_yRzL, ha_wyR, ha_yLw, ha_zRyL, ha_rzR,
          hn_ryR, hn_rw, hn_ryL, hn_zLw, hn_zLyL, hn_cross, ha_yLyR, hn_yRzR, hn_zRw,
          hn_yr, hn_wr, hn_yLr, hn_wzL, hn_yLzL, hn_zRzL, hn_yRyL, hn_zRyR, hn_wzR]
  · exact Or.inl ha_yRzL

end ClassicalActiveCrossHalfSection

/-! ## Part 3: Concrete `Fin 9` `5`-Hole-Free Cross-Half `L_1`-Bridge Witness -/

private def bridgeNineAdj (u v : Fin 9) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
  (v == 0 && (u == 1 || u == 2 || u == 3 || u == 4)) ||
  (u == 1 && v == 5) || (v == 1 && u == 5) ||
  (u == 3 && (v == 5 || v == 7)) || (v == 3 && (u == 5 || u == 7)) ||
  (u == 5 && v == 7) || (v == 5 && u == 7) ||
  (u == 2 && v == 6) || (v == 2 && u == 6) ||
  (u == 4 && (v == 6 || v == 8)) || (v == 4 && (u == 6 || u == 8)) ||
  (u == 6 && v == 8) || (v == 6 && u == 8)

private def bridgeNineGraph : SimpleGraph (Fin 9) where
  Adj u v := bridgeNineAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableBridgeNineAdj : DecidableRel bridgeNineGraph.Adj :=
  fun u v => by
    change Decidable (bridgeNineAdj u v = true)
    infer_instance

/-- **Concrete `Fin 9` `5`-Hole-Free Cross-Half `L_1`-Bridge Witness**:
Certifies a `9`-vertex `InducedFree (cycleGraph 6)` graph with `5`-hole-free `B_2({0}) = univ`,
independent `L_1(0) = {1, 2, 3, 4}`, `Y_left = {1, 2}`, `U_left = {5, 6}`, `U_right = {7, 8}`
(`IsAnticompletePair G Y_left U_right`), and cross-edges `5 ~ 7`, `6 ~ 8` where
`bfs_layerTwo_fiveHoleFree_activeLeft_twoNeighbors` forces every active left vertex
`z_L ∈ U_left_act = {5, 6}` to have `≥ 2` neighbors in `L_1(0)` bridging both `Y_left` and
`L_1(0) \ Y_left`. -/
theorem activeCrossHalf_fiveHoleFree_bridge_witness :
    ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj)
      (Y_left U_left U_right : Finset (Fin 9)),
      InducedFree (cycleGraph 6) G ∧
      ¬ HasInducedC5 G (iteratedBall G Finset.univ {0} 2) ∧
      G.IsIndepSet ((bfsLayer G Finset.univ {0} 1) : Set (Fin 9)) ∧
      Y_left ⊆ bfsLayer G Finset.univ {0} 1 ∧
      U_left ⊆ bfsLayer G Finset.univ {0} 2 ∧
      U_right ⊆ bfsLayer G Finset.univ {0} 2 ∧
      Disjoint U_left U_right ∧
      U_left ∪ U_right = bfsLayer G Finset.univ {0} 2 ∧
      IsAnticompletePair G Y_left U_right ∧
      (U_left.filter (fun z => ∃ w ∈ U_right, G.Adj z w)).card = 2 ∧
      ∀ z_L ∈ U_left.filter (fun z => ∃ w ∈ U_right, G.Adj z w),
        (∃ y_L ∈ Y_left, G.Adj y_L z_L) ∧
        (∃ y_R ∈ bfsLayer G Finset.univ {0} 1 \ Y_left, G.Adj y_R z_L) ∧
        2 ≤ ((bfsLayer G Finset.univ {0} 1).filter (fun y => G.Adj y z_L)).card := by
  let Y_left : Finset (Fin 9) := {1, 2}
  let U_left : Finset (Fin 9) := {5, 6}
  let U_right : Finset (Fin 9) := {7, 8}
  -- `0` is a cut-vertex splitting `Fin 9 \ {0}` into two components `{1, 3, 5, 7}` and `{2, 4, 6, 8}`
  -- of size `4` each! Let `side u = 0` for `u = 0`, `1` for `{1, 3, 5, 7}`, `2` for `{2, 4, 6, 8}`.
  let side : Fin 9 → Fin 3 := fun u =>
    if u = 0 then 0 else if u.1 % 2 = 1 then 1 else 2
  have hside_adj : ∀ u v : Fin 9,
      bridgeNineGraph.Adj u v → u ≠ 0 → v ≠ 0 → side u = side v := by decide
  have hcard_side : ∀ s : Fin 3, s = 1 ∨ s = 2 →
      (Finset.univ.filter (fun u : Fin 9 => side u = s)).card = 4 := by decide
  have hshift_ne : ∀ (k₀ : Fin 6) (t : Fin 5), k₀ + ⟨t.1 + 1, by omega⟩ ≠ k₀ := by decide
  have hstep_adj : ∀ (k₀ : Fin 6) (t : Fin 4),
      (cycleGraph 6).Adj (k₀ + ⟨t.1 + 1, by omega⟩) (k₀ + ⟨t.1 + 2, by omega⟩) := by decide
  have hside_nonzero : ∀ u : Fin 9, u ≠ 0 → side u = 1 ∨ side u = 2 := by decide
  have hshift_inj : ∀ (k₀ : Fin 6) (t₁ t₂ : Fin 5),
      k₀ + ⟨t₁.1 + 1, by omega⟩ = k₀ + ⟨t₂.1 + 1, by omega⟩ → t₁ = t₂ := by decide
  have hfree : InducedFree (cycleGraph 6) bridgeNineGraph := by
    refine ⟨fun emb => ?_⟩
    have hex_avoid : ∃ k₀ : Fin 6, ∀ t : Fin 5, emb (k₀ + ⟨t.1 + 1, by omega⟩) ≠ 0 := by
      by_cases h0 : ∃ k₀ : Fin 6, emb k₀ = 0
      · obtain ⟨k₀, hk₀⟩ := h0
        refine ⟨k₀, fun t ht_eq => ?_⟩
        exact hshift_ne k₀ t (emb.injective (ht_eq.trans hk₀.symm))
      · push Not at h0
        exact ⟨0, fun t => h0 _⟩
    obtain ⟨k₀, havoid⟩ := hex_avoid
    let path5 : Fin 5 → Fin 9 := fun t => emb (k₀ + ⟨t.1 + 1, by omega⟩)
    have hsame : ∀ t : Fin 5, side (path5 t) = side (path5 0) := by
      intro t
      fin_cases t
      · rfl
      · exact (hside_adj (path5 0) (path5 1)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 0)) (havoid 0) (havoid 1)).symm
      · have h1 := (hside_adj (path5 0) (path5 1)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 0)) (havoid 0) (havoid 1)).symm
        have h2 := (hside_adj (path5 1) (path5 2)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 1)) (havoid 1) (havoid 2)).symm
        exact h2.trans h1
      · have h1 := (hside_adj (path5 0) (path5 1)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 0)) (havoid 0) (havoid 1)).symm
        have h2 := (hside_adj (path5 1) (path5 2)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 1)) (havoid 1) (havoid 2)).symm
        have h3 := (hside_adj (path5 2) (path5 3)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 2)) (havoid 2) (havoid 3)).symm
        exact h3.trans (h2.trans h1)
      · have h1 := (hside_adj (path5 0) (path5 1)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 0)) (havoid 0) (havoid 1)).symm
        have h2 := (hside_adj (path5 1) (path5 2)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 1)) (havoid 1) (havoid 2)).symm
        have h3 := (hside_adj (path5 2) (path5 3)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 2)) (havoid 2) (havoid 3)).symm
        have h4 := (hside_adj (path5 3) (path5 4)
          (emb.map_rel_iff.mpr (hstep_adj k₀ 3)) (havoid 3) (havoid 4)).symm
        exact h4.trans (h3.trans (h2.trans h1))
    have hs12 : side (path5 0) = 1 ∨ side (path5 0) = 2 :=
      hside_nonzero (path5 0) (havoid 0)
    have hinj_p5 : Function.Injective path5 := fun t₁ t₂ heq =>
      hshift_inj k₀ t₁ t₂ (emb.injective heq)
    have himg_sub : Finset.univ.image path5 ⊆
        Finset.univ.filter (fun u : Fin 9 => side u = side (path5 0)) := by
      intro u hu
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame t⟩
    have h5_le_4 : 5 ≤ 4 := by
      calc 5 = (Finset.univ : Finset (Fin 5)).card := by decide
        _ = (Finset.univ.image path5).card := (Finset.card_image_of_injective _ hinj_p5).symm
        _ ≤ (Finset.univ.filter (fun u : Fin 9 => side u = side (path5 0))).card :=
            Finset.card_le_card himg_sub
        _ = 4 := hcard_side _ hs12
    omega
  have hno_c5 : ¬ HasInducedC5 bridgeNineGraph (iteratedBall bridgeNineGraph Finset.univ {0} 2) := by
    decide
  have hL1_ind : bridgeNineGraph.IsIndepSet
      ((bfsLayer bridgeNineGraph Finset.univ {0} 1) : Set (Fin 9)) := by
    intro x hx y hy hne hadj
    have hx' : x ∈ bfsLayer bridgeNineGraph Finset.univ {0} 1 := hx
    have hy' : y ∈ bfsLayer bridgeNineGraph Finset.univ {0} 1 := hy
    revert x y hx' hy' hne hadj; decide
  have hYL₁ : Y_left ⊆ bfsLayer bridgeNineGraph Finset.univ {0} 1 := by decide
  have hUl_L₂ : U_left ⊆ bfsLayer bridgeNineGraph Finset.univ {0} 2 := by decide
  have hUr_L₂ : U_right ⊆ bfsLayer bridgeNineGraph Finset.univ {0} 2 := by decide
  have hdisj : Disjoint U_left U_right := by decide
  have hunion : U_left ∪ U_right = bfsLayer bridgeNineGraph Finset.univ {0} 2 := by decide
  have hanti : IsAnticompletePair bridgeNineGraph Y_left U_right := by
    refine ⟨by decide, ?_⟩
    intro x hx y hy; revert x y hx hy; decide
  have hUl_wit : ∀ z ∈ U_left, ∃ y ∈ Y_left, bridgeNineGraph.Adj y z := by decide
  have hL1_cut : IsAnticompletePair bridgeNineGraph Y_left
      (bfsLayer bridgeNineGraph Finset.univ {0} 1 \ Y_left) := by
    refine ⟨Finset.disjoint_sdiff, fun x hx y hy => ?_⟩
    have hxL1 : x ∈ (bfsLayer bridgeNineGraph Finset.univ {0} 1 : Set (Fin 9)) := hYL₁ hx
    have hyL1 : y ∈ (bfsLayer bridgeNineGraph Finset.univ {0} 1 : Set (Fin 9)) :=
      (Finset.mem_sdiff.mp hy).1
    have hne : x ≠ y := fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hx)
    exact hL1_ind hxL1 hyL1 hne
  have hact_card :
      (U_left.filter (fun z => ∃ w ∈ U_right, bridgeNineGraph.Adj z w)).card = 2 := by decide
  have htwo := bfs_layerTwo_fiveHoleFree_activeLeft_twoNeighbors bridgeNineGraph
    (Finset.mem_univ (0 : Fin 9)) hYL₁ hUl_L₂ hUr_L₂ hanti hUl_wit hno_c5 hL1_cut
  exact ⟨bridgeNineGraph, instDecidableBridgeNineAdj, Y_left, U_left, U_right,
    hfree, hno_c5, hL1_ind, hYL₁, hUl_L₂, hUr_L₂, hdisj, hunion, hanti, hact_card, htwo⟩

end TruthMines.ErdosHajnal
