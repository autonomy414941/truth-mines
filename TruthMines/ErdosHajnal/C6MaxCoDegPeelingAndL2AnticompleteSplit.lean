/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6CoGoodCoreAndUpperTriangularL2

/-!
# Max-Non-Degree Root Complete-Split Peeling, Iterated Transition Blockade to Constant Co-Density, `(7 / 8)`-Drop Closure, and Primal `L_2` Midpoint Anticomplete Peeling for Single-Forbidden `C_6`

This module advances both surviving regimes of `C6CoGoodCoreAndUpperTriangularL2.lean`:

1. **Max-Non-Degree Root Direct Complete-Split Peeling & Iterated Transition Blockade into
   Constant Co-Density (Regime I: `512 * D_star ≤ W.card`)**
   (`maxCoDeg_root_clique_or_completeSplit`,
   `coGood_iterated_completeBlockade_to_constCoDensity`):
   * Eliminates `giantComponent` and `2`-packing losses by rooting dual co-peeling on any subset
     `U` (`8 * (Δ + 1) ≤ U.card`) directly at a **maximum-non-degree vertex** `r_star ∈ U`
     (`Δ = nondeg_U(r_star) = max_{u ∈ U} nondeg_U(u)`). Always certifies
     `U.card ≤ (Δ + 1) * subCliqueNum G U`, and splits `U \ B_1` (`B_1.card = Δ + 1`) into either:
     - **Heavy Outer `2`-Complement** (`Out_2` with **`7 * U.card < 16 * Out_2.card`**,
       `B_1.card = Δ + 1`, `U.card ≤ B_1.card * subCliqueNum G U`, and `IsCompletePair G B_1 Out_2`,
       forcing `(W.card : ℝ) ^ (1 - c) < 4 * (B_1.card : ℝ)` whenever `U = P_good` has not already
       closed `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`!), or
     - **Midpoint Co-Layer Complete Split** (`Y_left ⊆ L_1(r_star)` and `U_right ⊆ U \ B_1` with
       **`5 * U.card < 16 * U_right.card`**, `7 * U.card ≤ 16 * Δ * Y_left.card`,
       `subIndepNum G Y_left + 1 ≤ subIndepNum G U`, and `IsCompletePair G Y_left U_right`).
   * Iterates `maxCoDeg_root_clique_or_completeSplit` from `U_0 = P_good` until either
     `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)` closes at an intermediate step or an
     **`(s + 1)`-block complete blockade** `B_blk : Fin (s + 1) → Finset V` (`1 ≤ s`) bridges
     Regime I directly into a **constant-co-density tail block** `U_last = B_blk (Fin.last s)`
     satisfying **`10 * D_star < U_last.card < 8 * (4 * D_star + 1)`**
     (`(5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < (U_last.card : ℝ)`).
2. **`(7 / 8)`-Drop `1 / 8192` Potential Closure, Near-Maximum `((7 * a) / 8 + 1)` Rebuilding on
   `S_star`, and Primal `L_2(u_0)` Midpoint Anticomplete-Split Peeling (Regime II)**
   (`sevenEighthsDrop_8192_closes_scaleFree_potential`,
   `multiSlice_sevenEighthsDrop_or_nearMax_rebuilding`,
   `bfs_layerTwo_midpoint_anticompleteSplit_of_stepBound`,
   `bfs_layerTwo_midpoint_anticompleteSplit`):
   * Proves `(7 / 8 : ℝ) ^ 7 ≤ (15 / 16 : ℝ) ^ 13`, closing any `W.card ≤ 8192 * U''.card`
     `(7 / 8)`-multiplicative independence drop under the **unchanged** `hE_pivot`, and upgrades
     both multi-slice packings on `S_star` (`Z_h` and `Z_c`) as well as cross-`2`-ball rebuilding
     on `C_star` to near-maximum `((7 * a) / 8 + 1)`-independent packings.
   * Establishes primal midpoint anticomplete-pair peeling inside single-layer `bfsLayer G U' {u₀} 2`
     (`3 * U'.card < 4 * L_2.card`, `∀ u ∈ U', 32 * deg_{U'}(u) < U'.card`), extracting
     `Y_left ⊆ bfsLayer G U' {u₀} 1` (`13 ≤ Y_left.card`) and `U_right ⊆ bfsLayer G U' {u₀} 2`
     (`11 * W.card < 64 * U_right.card`) with `IsAnticompletePair G Y_left U_right` and
     `subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U'` (forcing
     `16 * subIndepNum H Y_left < a` and `K₀ * Y_left.card < W.card` once `(15 / 16)`-drop on
     `U_right` is closed!).
3. **Master Max-Co-Degree Bridge & Primal-Midpoint Closure + `Fin 21` Simplicial-Leaf Witness**
   (`hasErdosHajnalProperty_cycleGraph_six_of_maxCoDegBridge_and_primalMidpoint_closure`,
   `primalLayerTwo_midpoint_anticompleteSplit_witness`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Max-Non-Degree Root Complete-Split Peeling & Iterated Transition Blockade to Constant Co-Density -/

section ClassicalMaxCoDegPeelingSection

open Classical

/-- **Max-Non-Degree Root Clique Bound & Direct Complete-Split Dichotomy**:
On any nonempty `U : Finset V`, choose `r_star ∈ U` maximizing
`deg_non(u) := (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card`, and set `Δ := deg_non(r_star)`.
1. **Greedy Co-Degree Clique Bound**: `U.card ≤ (Δ + 1) * subCliqueNum G U`.
2. **Direct Root Complete Split** (when `1 ≤ Δ` and `8 * (Δ + 1) ≤ U.card`):
   Setting `L₁ := U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)` (`L₁.card = Δ`,
   `subIndepNum G L₁ + 1 ≤ subIndepNum G U`), `B₁ := insert r_star L₁` (`B₁.card = Δ + 1`),
   `U' := U \ B₁`, and `L₂ := L₁.biUnion (fun y => U'.filter (fun z => y ≠ z ∧ ¬ G.Adj y z))`:
   * **Either** `2 * L₂.card < U'.card`, in which case `Out₂ := U' \ L₂ ⊆ U` satisfies
     `7 * U.card < 16 * Out₂.card`, `U.card ≤ B₁.card * subCliqueNum G U`,
     `IsCompletePair G B₁ Out₂`, and `subCliqueNum G B₁ + subCliqueNum G Out₂ ≤ subCliqueNum G U`;
   * **Or** `U'.card ≤ 2 * L₂.card`, in which case midpoint peeling across `L₁` produces
     `Y_left ⊆ L₁` and a partition `U_left ∪ U_right = U'` (`Disjoint U_left U_right`) satisfying
     `U'.card ≤ 2 * U_left.card`, `5 * U.card < 16 * U_right.card`,
     `7 * U.card ≤ 16 * Δ * Y_left.card`, `1 ≤ Y_left.card`,
     `subIndepNum G Y_left + 1 ≤ subIndepNum G U`, `IsCompletePair G Y_left U_right`, and
     `subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U`. -/
theorem maxCoDeg_root_clique_or_completeSplit
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} (hU_ne : U.Nonempty) :
    ∃ (r_star : V) (Δ : ℕ),
      r_star ∈ U ∧
      (U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)).card = Δ ∧
      (∀ u ∈ U, (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ Δ) ∧
      U.card ≤ (Δ + 1) * subCliqueNum G U ∧
      (1 ≤ Δ → 8 * (Δ + 1) ≤ U.card →
        let L₁ := U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)
        let B₁ := insert r_star L₁
        subIndepNum G L₁ + 1 ≤ subIndepNum G U ∧
        B₁.card = Δ + 1 ∧
        ((∃ Out₂ ⊆ U,
            7 * U.card < 16 * Out₂.card ∧
            U.card ≤ B₁.card * subCliqueNum G U ∧
            IsCompletePair G B₁ Out₂ ∧
            subCliqueNum G B₁ + subCliqueNum G Out₂ ≤ subCliqueNum G U) ∨
         (∃ (Y_left U_left U_right : Finset V),
            Y_left ⊆ L₁ ∧
            U_left ⊆ U \ B₁ ∧
            U_right ⊆ U \ B₁ ∧
            Disjoint U_left U_right ∧
            U_left ∪ U_right = U \ B₁ ∧
            (U \ B₁).card ≤ 2 * U_left.card ∧
            5 * U.card < 16 * U_right.card ∧
            7 * U.card ≤ 16 * Δ * Y_left.card ∧
            1 ≤ Y_left.card ∧
            subIndepNum G Y_left + 1 ≤ subIndepNum G U ∧
            IsCompletePair G Y_left U_right ∧
            subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U))) := by
  let degU : V → ℕ := fun u => (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card
  obtain ⟨r_star, hr_U, hmax⟩ := Finset.exists_max_image U degU hU_ne
  let Δ := degU r_star
  obtain ⟨C, hCU, hC_clq, hU_le_C⟩ :=
    exists_clique_subset_of_nondeg_lt G U (D := Δ + 1) (by omega)
      (fun u hu => Nat.lt_succ_of_le (hmax u hu))
  have hC_le_cl : C.card ≤ subCliqueNum G U := card_le_subCliqueNum_of_subset hCU hC_clq
  have hU_cl : U.card ≤ (Δ + 1) * subCliqueNum G U := by
    calc U.card ≤ C.card * (Δ + 1) := hU_le_C
      _ = (Δ + 1) * C.card := mul_comm _ _
      _ ≤ (Δ + 1) * subCliqueNum G U := Nat.mul_le_mul_left (Δ + 1) hC_le_cl
  refine ⟨r_star, Δ, hr_U, rfl, hmax, hU_cl, ?_⟩
  intro hΔ_pos h8Δ
  set L₁ := U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)
  set B₁ := insert r_star L₁
  have hL₁_U : L₁ ⊆ U := Finset.filter_subset _ U
  have hB₁_U : B₁ ⊆ U := Finset.insert_subset_iff.mpr ⟨hr_U, hL₁_U⟩
  have hr_not_L₁ : r_star ∉ L₁ := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hL₁_card : L₁.card = Δ := rfl
  have hB₁_card : B₁.card = Δ + 1 := by
    rw [Finset.card_insert_of_notMem hr_not_L₁, hL₁_card]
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
    have hyU : y ∈ U := hL₁_U hy
    have hsub : M' y ⊆ U.filter (fun z => y ≠ z ∧ ¬ G.Adj y z) :=
      Finset.filter_subset_filter _ hU'_U
    exact (Finset.card_le_card hsub).trans (hmax y hyU)
  set L₂ := L₁.biUnion M'
  have hL₂_U' : L₂ ⊆ U' := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ U')
  refine ⟨hind_L₁, hB₁_card, ?_⟩
  by_cases hL₂_small : 2 * L₂.card < U'.card
  · left
    let Out₂ := U' \ L₂
    have hOut_U' : Out₂ ⊆ U' := Finset.sdiff_subset
    have hOut_U : Out₂ ⊆ U := hOut_U'.trans hU'_U
    have hOut_card_add : Out₂.card + L₂.card = U'.card := Finset.card_sdiff_add_card_eq_card hL₂_U'
    have h7U_16Out : 7 * U.card < 16 * Out₂.card := by omega
    have hcomp_B₁_Out : IsCompletePair G B₁ Out₂ := by
      refine ⟨Finset.disjoint_left.mpr (fun x hxB hxOut => (Finset.mem_sdiff.mp (hOut_U' hxOut)).2 hxB),
        fun x hxB z hzOut => ?_⟩
      obtain ⟨hzU', hz_notL₂⟩ := Finset.mem_sdiff.mp hzOut
      rcases Finset.mem_insert.mp hxB with rfl | hxL₁
      · exact hr_adj_U' z hzU'
      · have hxz_ne : x ≠ z := fun h =>
          (Finset.mem_sdiff.mp hzU').2 (h ▸ Finset.mem_insert_of_mem hxL₁)
        by_contra hnot_adj
        exact hz_notL₂ (Finset.mem_biUnion.mpr ⟨x, hxL₁, Finset.mem_filter.mpr ⟨hzU', hxz_ne, hnot_adj⟩⟩)
    have hcl_add : subCliqueNum G B₁ + subCliqueNum G Out₂ ≤ subCliqueNum G U :=
      subCliqueNum_add_le_of_isCompletePair G hB₁_U hOut_U hcomp_B₁_Out
    exact ⟨Out₂, hOut_U, h7U_16Out, by rwa [hB₁_card], hcomp_B₁_Out, hcl_add⟩
  · right
    have hU'_le_2L₂ : U'.card ≤ 2 * L₂.card := not_lt.mp hL₂_small
    have hcomp_sdiff : ∀ Y ⊆ L₁, IsCompletePair G Y (U' \ Y.biUnion M') := by
      intro Y hYL₁
      refine ⟨Finset.disjoint_left.mpr (fun x hxY hxR =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2 (Finset.mem_insert_of_mem (hYL₁ hxY))),
        fun y hyY z hzR => ?_⟩
      obtain ⟨hzU', hz_notU⟩ := Finset.mem_sdiff.mp hzR
      have hyz_ne : y ≠ z := fun h =>
        (Finset.mem_sdiff.mp hzU').2 (h ▸ Finset.mem_insert_of_mem (hYL₁ hyY))
      by_contra hnot_adj
      exact hz_notU (Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨hzU', hyz_ne, hnot_adj⟩⟩)
    have hpeel : ∀ (fuel : ℕ) (Y_acc : Finset V),
        Y_acc ⊆ L₁ →
        2 * (Y_acc.biUnion M').card < U'.card →
        (L₁ \ Y_acc).card ≤ fuel →
        ∃ Y_left ⊆ L₁,
          U'.card ≤ 2 * (Y_left.biUnion M').card ∧
          2 * (Y_left.biUnion M').card < U'.card + 2 * Δ := by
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
          · have h2U'_lt : 2 * (Y'.biUnion M').card < U'.card := not_le.mp hcross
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
    have h0_lt : 2 * ((∅ : Finset V).biUnion M').card < U'.card := by
      simp only [Finset.biUnion_empty, Finset.card_empty, mul_zero]; omega
    obtain ⟨Y_left, hYL₁, hU'_le_2Ul, h2Ul_lt⟩ :=
      hpeel L₁.card ∅ (Finset.empty_subset L₁) h0_lt (by simp)
    let U_left := Y_left.biUnion M'
    let U_right := U' \ U_left
    have hUl_U' : U_left ⊆ U' := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ U')
    have hUr_U' : U_right ⊆ U' := Finset.sdiff_subset
    have hcard_lr : U_left.card + U_right.card = U'.card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hUl_U']
    have hUl_le : U_left.card ≤ Y_left.card * Δ := by
      calc U_left.card ≤ ∑ y ∈ Y_left, (M' y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ Y_left, Δ := Finset.sum_le_sum (fun y hy => hM'_le y (hYL₁ hy))
        _ = Y_left.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    change U'.card ≤ 2 * U_left.card at hU'_le_2Ul
    change 2 * U_left.card < U'.card + 2 * Δ at h2Ul_lt
    have h5U_16Ur : 5 * U.card < 16 * U_right.card := by omega
    have h7U_16ΔY : 7 * U.card ≤ 16 * Δ * Y_left.card := by
      calc 7 * U.card ≤ 8 * U'.card := h7U_8U'
        _ ≤ 8 * (2 * U_left.card) := Nat.mul_le_mul_left 8 hU'_le_2Ul
        _ ≤ 16 * (Y_left.card * Δ) := by linarith
        _ = 16 * Δ * Y_left.card := by ring
    have h1_Y : 1 ≤ Y_left.card := by
      by_contra h0
      have hY0 : Y_left.card = 0 := by omega
      rw [hY0, mul_zero] at h7U_16ΔY
      omega
    have hind_Y : subIndepNum G Y_left + 1 ≤ subIndepNum G U :=
      (Nat.add_le_add_right (subIndepNum_mono hYL₁) 1).trans hind_L₁
    have hcomp_YU : IsCompletePair G Y_left U_right := hcomp_sdiff Y_left hYL₁
    have hcl_add : subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U :=
      subCliqueNum_add_le_of_isCompletePair G (hYL₁.trans hL₁_U) (hUr_U'.trans hU'_U) hcomp_YU
    exact ⟨Y_left, U_left, U_right, hYL₁, hUl_U', hUr_U', disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hUl_U', hU'_le_2Ul, h5U_16Ur, h7U_16ΔY, h1_Y,
      hind_Y, hcomp_YU, hcl_add⟩

/-- **Iterated Max-Non-Degree Complete-Blockade Peeling into Constant Co-Density (`10 * D_star < |U_last| < 8 * (4 * D_star + 1)`)**:
Starting from `U₀ ⊆ W` (`512 * D_star ≤ W.card`, `W.card < 4 * U₀.card`, `1 ≤ D_star`,
`∀ U ⊆ U₀, ∀ u ∈ U, nondeg_U(u) ≤ 4 * D_star`, `(W.card : ℝ) ^ c ≤ 4 * (D_star : ℝ)`), repeated
application of `maxCoDeg_root_clique_or_completeSplit` while `8 * (4 * D_star + 1) ≤ U.card`
terminates **either** in:
1. **Polynomial Clique Closure**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`, **or**
2. **Transition `(s + 1)`-Block Complete Blockade into Constant Co-Density**:
   `1 ≤ s` and `B_blk : Fin (s + 1) → Finset V` inside `U₀` such that
   `(∀ j, B_blk j ⊆ U₀ ∧ (B_blk j).Nonempty)`, `IsCompleteBlockade G B_blk`,
   `(∑ j : Fin (s + 1), subCliqueNum G (B_blk j)) ≤ subCliqueNum G W`,
   `s + subCliqueNum G (B_blk (Fin.last s)) ≤ subCliqueNum G W`,
   **`10 * D_star < (B_blk (Fin.last s)).card`**, and
   **`(B_blk (Fin.last s)).card < 8 * (4 * D_star + 1)`**. -/
theorem coGood_iterated_completeBlockade_to_constCoDensity
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U₀ : Finset V} {D_star : ℕ} {c : ℝ}
    (hD_pos : 1 ≤ D_star)
    (h512 : 512 * D_star ≤ W.card)
    (hU₀_W : U₀ ⊆ W)
    (hW_lt_4U₀ : W.card < 4 * U₀.card)
    (hU₀_4D : ∀ U ⊆ U₀, ∀ u ∈ U,
      (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star)
    (hWc_le_4D : (W.card : ℝ) ^ c ≤ 4 * (D_star : ℝ)) :
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
    (∃ (s : ℕ) (B_blk : Fin (s + 1) → Finset V),
      1 ≤ s ∧
      (∀ j : Fin (s + 1), B_blk j ⊆ U₀ ∧ (B_blk j).Nonempty) ∧
      IsCompleteBlockade G B_blk ∧
      (∑ j : Fin (s + 1), subCliqueNum G (B_blk j)) ≤ subCliqueNum G W ∧
      s + subCliqueNum G (B_blk (Fin.last s)) ≤ subCliqueNum G W ∧
      10 * D_star < (B_blk (Fin.last s)).card ∧
      (B_blk (Fin.last s)).card < 8 * (4 * D_star + 1)) := by
  have hcomp_mono : ∀ {A B A' B' : Finset V},
      A' ⊆ A → B' ⊆ B → IsCompletePair G A B → IsCompletePair G A' B' := by
    intro A B A' B' hA hB ⟨hdisj, hadj⟩
    exact ⟨hdisj.mono hA hB, fun x hx y hy => hadj x (hA hx) y (hB hy)⟩
  have hcomp_symm : ∀ {A B : Finset V}, IsCompletePair G A B → IsCompletePair G B A := by
    intro A B ⟨hdisj, hadj⟩
    exact ⟨hdisj.symm, fun x hx y hy => (hadj y hy x hx).symm⟩
  have hiter : ∀ (fuel : ℕ) (U : Finset V),
      U ⊆ U₀ →
      8 * (4 * D_star + 1) ≤ U.card →
      U.card ≤ fuel →
      (W.card : ℝ) ^ c ≤ (subCliqueNum G U : ℝ) ∨
      (∃ (s : ℕ) (B_blk : Fin (s + 1) → Finset V),
        1 ≤ s ∧
        (∀ j : Fin (s + 1), B_blk j ⊆ U ∧ (B_blk j).Nonempty) ∧
        IsCompleteBlockade G B_blk ∧
        10 * D_star < (B_blk (Fin.last s)).card ∧
        (B_blk (Fin.last s)).card < 8 * (4 * D_star + 1)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro U _ h8_U hfuel0
      omega
    | succ fuel ih =>
      intro U hU_sub h8_U hfuel
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r_star, Δ, hr_U, hr_eq, _, hU_cl, hsplit⟩ :=
        maxCoDeg_root_clique_or_completeSplit G hU_ne
      have hΔ_le_4D : Δ ≤ 4 * D_star := by
        rw [← hr_eq]; exact hU₀_4D U hU_sub r_star hr_U
      by_cases hclq : (W.card : ℝ) ^ c * ((Δ + 1 : ℕ) : ℝ) ≤ (U.card : ℝ)
      · left
        have hU_cl_r : (U.card : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) * (subCliqueNum G U : ℝ) := by
          exact_mod_cast hU_cl
        have hpos : (0 : ℝ) < ((Δ + 1 : ℕ) : ℝ) := by positivity
        have h1 : ((Δ + 1 : ℕ) : ℝ) * (W.card : ℝ) ^ c ≤
            ((Δ + 1 : ℕ) : ℝ) * (subCliqueNum G U : ℝ) := by linarith
        exact le_of_mul_le_mul_left h1 hpos
      · have hΔ_pos : 1 ≤ Δ := by
          by_contra h0
          have hΔ0 : Δ = 0 := by omega
          have h4D_lt_U : 4 * (D_star : ℝ) < (U.card : ℝ) := by
            have : 4 * D_star < U.card := by omega
            exact_mod_cast this
          have h1 : (W.card : ℝ) ^ c * (((0 + 1 : ℕ) : ℝ)) ≤ (U.card : ℝ) := by
            push_cast; linarith
          exact hclq (hΔ0 ▸ h1)
        have h8Δ_U : 8 * (Δ + 1) ≤ U.card := by omega
        obtain ⟨_, hB₁_card, hbranches⟩ := hsplit hΔ_pos h8Δ_U
        have hex_step : ∃ X_head U_next : Finset V,
            X_head ⊆ U ∧ U_next ⊆ U ∧ X_head.Nonempty ∧
            5 * U.card < 16 * U_next.card ∧
            IsCompletePair G X_head U_next := by
          rcases hbranches with
            ⟨Out₂, hOut_U, h7U_16Out, _, hcomp_B₁_Out, _⟩ |
            ⟨Y_left, _, U_right, hYL₁, _, hUr_U', _, _, _, h5U_16Ur, _, h1_Y, _, hcomp_YU, _⟩
          · refine ⟨insert r_star (U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)),
              Out₂, Finset.insert_subset_iff.mpr ⟨hr_U, Finset.filter_subset _ U⟩,
              hOut_U, Finset.insert_nonempty _ _, by omega, hcomp_B₁_Out⟩
          · refine ⟨Y_left, U_right, hYL₁.trans (Finset.filter_subset _ U),
              hUr_U'.trans Finset.sdiff_subset, Finset.card_pos.mp h1_Y, h5U_16Ur, hcomp_YU⟩
        obtain ⟨X_head, U_next, hX_U, hUn_U, hX_ne, h5U_16Un, hcomp_XU⟩ := hex_step
        have hUn_ne : U_next.Nonempty := Finset.card_pos.mp (by omega)
        have hcard_sum : X_head.card + U_next.card ≤ U.card := by
          rw [← Finset.card_union_of_disjoint hcomp_XU.1]
          exact Finset.card_le_card (Finset.union_subset hX_U hUn_U)
        have hX_pos : 1 ≤ X_head.card := Finset.card_pos.mpr hX_ne
        have hUn_fuel : U_next.card ≤ fuel := by omega
        by_cases hstop : U_next.card < 8 * (4 * D_star + 1)
        · right
          let B_blk : Fin 2 → Finset V := Fin.cases X_head (fun _ : Fin 1 => U_next)
          have hprops : ∀ j : Fin 2, B_blk j ⊆ U ∧ (B_blk j).Nonempty := by
            refine Fin.cases ⟨hX_U, hX_ne⟩ (fun _ => ⟨hUn_U, hUn_ne⟩)
          have hblk : IsCompleteBlockade G B_blk := by
            refine Fin.cases ?_ ?_
            · refine Fin.cases (fun h => (h rfl).elim) (fun _ _ => hcomp_XU)
            · intro i₀
              refine Fin.cases (fun _ => hcomp_symm hcomp_XU) (fun i₁ h => ?_)
              exact (h (congrArg Fin.succ (Subsingleton.elim i₀ i₁))).elim
          have hlast_eq : B_blk (Fin.last 1) = U_next := rfl
          refine ⟨1, B_blk, le_rfl, hprops, hblk, ?_, ?_⟩
          · rw [hlast_eq]; omega
          · rw [hlast_eq]; exact hstop
        · have h8_Un : 8 * (4 * D_star + 1) ≤ U_next.card := not_lt.mp hstop
          rcases ih U_next (hUn_U.trans hU_sub) h8_Un hUn_fuel with
            hclq_next | ⟨s', B_tail, hs'_pos, htail_props, htail_blk, h10_last, hlt_last⟩
          · left
            exact hclq_next.trans (by exact_mod_cast subCliqueNum_mono hUn_U)
          · right
            let B_blk : Fin ((s' + 1) + 1) → Finset V := Fin.cases X_head B_tail
            have hprops : ∀ j : Fin ((s' + 1) + 1), B_blk j ⊆ U ∧ (B_blk j).Nonempty := by
              refine Fin.cases ⟨hX_U, hX_ne⟩ (fun j =>
                ⟨(htail_props j).1.trans hUn_U, (htail_props j).2⟩)
            have hblk : IsCompleteBlockade G B_blk := by
              refine Fin.cases ?_ ?_
              · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_)
                exact hcomp_mono (Finset.Subset.refl X_head) (htail_props j).1 hcomp_XU
              · intro i
                refine Fin.cases (fun _ => ?_) (fun j hij => ?_)
                · exact hcomp_symm (hcomp_mono (Finset.Subset.refl X_head) (htail_props i).1 hcomp_XU)
                · exact htail_blk i j (fun h => hij (congrArg Fin.succ h))
            have hlast_eq : B_blk (Fin.last (s' + 1)) = B_tail (Fin.last s') := by
              have hl : Fin.last (s' + 1) = (Fin.last s').succ := by
                ext; simp [Fin.last]
              rw [hl]; rfl
            refine ⟨s' + 1, B_blk, by omega, hprops, hblk, ?_, ?_⟩
            · rwa [hlast_eq]
            · rwa [hlast_eq]
  have h8_U₀ : 8 * (4 * D_star + 1) ≤ U₀.card := by omega
  rcases hiter U₀.card U₀ (Finset.Subset.refl U₀) h8_U₀ le_rfl with
    hclq_U₀ | ⟨s, B_blk, hs_pos, hprops, hblk, h10_last, hlt_last⟩
  · left
    exact hclq_U₀.trans (by exact_mod_cast subCliqueNum_mono hU₀_W)
  · right
    have hB_W : ∀ j : Fin (s + 1), B_blk j ⊆ W := fun j => (hprops j).1.trans hU₀_W
    have hsum_cl : (∑ j : Fin (s + 1), subCliqueNum G (B_blk j)) ≤ subCliqueNum G W :=
      subCliqueNum_sum_le_of_isCompleteBlockade G hB_W hblk
    have hs_cl : s + subCliqueNum G (B_blk (Fin.last s)) ≤ subCliqueNum G W := by
      have hsplit_sum : (∑ j : Fin (s + 1), subCliqueNum G (B_blk j)) =
          (∑ j : Fin s, subCliqueNum G (B_blk j.castSucc)) +
            subCliqueNum G (B_blk (Fin.last s)) := Fin.sum_univ_castSucc _
      have hprefix_ge : s ≤ ∑ j : Fin s, subCliqueNum G (B_blk j.castSucc) := by
        calc s = ∑ _j : Fin s, 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          _ ≤ ∑ j : Fin s, subCliqueNum G (B_blk j.castSucc) :=
              Finset.sum_le_sum (fun j _ => one_le_subCliqueNum (hprops j.castSucc).2)
      omega
    exact ⟨s, B_blk, hs_pos, hprops, hblk, hsum_cl, hs_cl, h10_last, hlt_last⟩

end ClassicalMaxCoDegPeelingSection

/-! ## Part 2: `(7 / 8)`-Drop `1 / 8192` Potential Closure, Near-Maximum `S_star` Rebuilding & Primal `L_2` Midpoint Anticomplete Split -/

section ClassicalPrimalMidpointAndSevenEighthsSection

open Classical

/-- **`1 / 8192`-Linear `(7 / 8)`-Drop Potential Closure Under Unchanged `hE_pivot`**:
Because `(7 / 8 : ℝ) ^ 7 ≤ (15 / 16 : ℝ) ^ 13`
(`823543 / 2097152 ≤ 1946195068359375 / 4503599627370496`), **every** subset `U'' ⊆ W` with
`W.card ≤ 8192 * U''.card` and `8 * subIndepNum G U'' ≤ 7 * subIndepNum G W` closes the decoupled
active-node potential
`(W.card : ℝ) ^ c * (subIndepNum G U'' : ℝ) ^ E ≤ (U''.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`
under the unchanged `1 / 128`-pivot threshold `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`. -/
theorem sevenEighthsDrop_8192_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U'' : Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_8192 : W.card ≤ 8192 * U''.card)
    (hdrop_78 : 8 * subIndepNum G U'' ≤ 7 * subIndepNum G W) :
    (W.card : ℝ) ^ c * (subIndepNum G U'' : ℝ) ^ E ≤
      (U''.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hlog78_neg : Real.log (7 / 8 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog15_neg : Real.log (15 / 16 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_cmp : ((7 / 8 : ℝ) ^ (7 : ℕ)) ≤ ((15 / 16 : ℝ) ^ (13 : ℕ)) := by norm_num
  have hlog_cmp : 13 * (- Real.log (15 / 16 : ℝ)) ≤ 7 * (- Real.log (7 / 8 : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hpow_cmp
    rw [Real.log_pow, Real.log_pow] at h1
    norm_num at h1
    linarith
  have hlog8192 : Real.log (1 / (1 / 8192 : ℝ)) = 13 * Real.log 2 := by
    have heq : (1 / (1 / 8192 : ℝ)) = (2 : ℝ) ^ (13 : ℕ) := by norm_num
    rw [heq, Real.log_pow]; norm_num
  have hlog128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    have heq : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [heq, Real.log_pow]; norm_num
  have hE_8192 : (c * Real.log (1 / (1 / 8192 : ℝ))) / (- Real.log (7 / 8)) ≤ E := by
    have hle : (c * Real.log (1 / (1 / 8192 : ℝ))) / (- Real.log (7 / 8)) ≤
        (c * Real.log 128) / (- Real.log (15 / 16)) := by
      rw [hlog8192, hlog128,
        div_le_div_iff₀ (neg_pos.mpr hlog78_neg) (neg_pos.mpr hlog15_neg)]
      have h1 : (c * Real.log 2) * (13 * (- Real.log (15 / 16 : ℝ))) ≤
          (c * Real.log 2) * (7 * (- Real.log (7 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_cmp (mul_nonneg hc_pos.le hlog2_pos.le)
      linarith
    exact hle.trans hE_pivot
  have hbig_r : (1 / 8192 : ℝ) * (W.card : ℝ) ≤ (U''.card : ℝ) := by
    have : (W.card : ℝ) ≤ 8192 * (U''.card : ℝ) := by exact_mod_cast hW_8192
    linarith
  have hdrop_r : (subIndepNum G U'' : ℝ) ≤ (7 / 8 : ℝ) * (subIndepNum G W : ℝ) := by
    have : (8 : ℝ) * (subIndepNum G U'' : ℝ) ≤ 7 * (subIndepNum G W : ℝ) := by
      exact_mod_cast hdrop_78
    linarith
  exact linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_8192 hbig_r hdrop_r

/-- **`(7 / 8)`-Drop vs. Near-Maximum `((7 * a) / 8 + 1)` Independent Packing Across Both `S_star`
Multi-Slice Branches**:
Given a `> |W| / 2048` disjoint anchored multi-slice packing `Z : Fin M → Finset V` inside `S_star`
(`8192 ≤ W.card`, `8 ≤ a`, `subIndepNum G W = a`), splitting into `(1 / 2)`-drop slices `Z_h` vs.
`(⌊a^{1/16}⌋ + 1)`-chain-drop slices `Z_c` and applying
`greedy_halfCovering_indepDrop_or_disjoint_indepPacking` at threshold `k_78 := (7 * a) / 8 + 1`
produces **either**:
1. **Linear `(7 / 8)`-Drop Subcore in `S_star`**:
   `U'' ⊆ S_star` (`U''.Nonempty`, `U''.card < W.card`, `W.card < 8192 * U''.card`,
   `8 * subIndepNum G U'' ≤ 7 * a`), **or**
2. **Cross-`(1 / 2)`-Slice Near-Maximum `((7 * a) / 8 + 1)`-Rebuilding (`≥ 3 a / 8` Cross-Slice Escape)**:
   `M_h ≥ 1` disjoint `(1 / 2)`-drop anchored slices `Z_h` (`W.card < 4096 * |biUnion Z_h|`) and
   `T_h ≥ 1` disjoint `((7 * a) / 8 + 1)`-independent sets `J_h` inside `biUnion Z_h`
   (`W.card < 8192 * |biUnion J_h|`) with `((7 * a) / 8 + 1) - (a / 2) ≤ (J_h t \ Z_h j).card` for
   every `t, j`, **or**
3. **Chain-Drop Multi-Slice Union with Near-Maximum `((7 * a) / 8 + 1)`-Packing Inside `S_star`**:
   `M_c ≥ 1` disjoint `(⌊a^{1/16}⌋ + 1)`-chain-drop anchored slices `Z_c`
   (`W.card < 4096 * |biUnion Z_c|`) together with `T_c ≥ 1` disjoint `((7 * a) / 8 + 1)`-independent
   sets `J_c` inside `biUnion Z_c ⊆ S_star` (`W.card < 8192 * |biUnion J_c|`). -/
theorem multiSlice_sevenEighthsDrop_or_nearMax_rebuilding
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W S_star : Finset V} {a M : ℕ}
    {Z : Fin M → Finset V} {p q : Fin M → V}
    (hW_8192 : 8192 ≤ W.card) (ha_ge8 : 8 ≤ a) (hW_ind : subIndepNum G W = a)
    (hSW : S_star ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z)
    (hprops : ∀ j : Fin M,
      Z j ⊆ S_star ∧ (Z j).Nonempty ∧
      p j ∈ S_star ∧ q j ∈ S_star ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
      (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
      (2 * subIndepNum G (Z j) ≤ a ∨
       subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a))
    (hW_2048 : W.card < 2048 * (Finset.univ.biUnion Z).card) :
    (∃ U'' ⊆ S_star, U''.Nonempty ∧ U''.card < W.card ∧
      W.card < 8192 * U''.card ∧ 8 * subIndepNum G U'' ≤ 7 * a) ∨
    ((∃ (M_h : ℕ) (Z_h : Fin M_h → Finset V) (p_h q_h : Fin M_h → V)
        (T_h : ℕ) (J_h : Fin T_h → Finset V),
        1 ≤ M_h ∧ 1 ≤ T_h ∧
        ((Finset.univ : Finset (Fin M_h)) : Set (Fin M_h)).PairwiseDisjoint Z_h ∧
        W.card < 4096 * (Finset.univ.biUnion Z_h).card ∧
        (∀ j : Fin M_h,
          Z_h j ⊆ S_star ∧ (Z_h j).Nonempty ∧
          p_h j ∈ S_star ∧ q_h j ∈ S_star ∧ p_h j ≠ q_h j ∧ ¬ G.Adj (p_h j) (q_h j) ∧
          (∀ z ∈ Z_h j, z ≠ p_h j ∧ z ≠ q_h j ∧ G.Adj (p_h j) z ∧ ¬ G.Adj (q_h j) z) ∧
          2 * subIndepNum G (Z_h j) ≤ a) ∧
        ((Finset.univ : Finset (Fin T_h)) : Set (Fin T_h)).PairwiseDisjoint J_h ∧
        W.card < 8192 * (Finset.univ.biUnion J_h).card ∧
        ∀ t : Fin T_h,
          J_h t ⊆ Finset.univ.biUnion Z_h ∧
          G.IsIndepSet ((J_h t) : Set V) ∧
          (J_h t).card = (7 * a) / 8 + 1 ∧
          ∀ j : Fin M_h, ((7 * a) / 8 + 1) - (a / 2) ≤ (J_h t \ Z_h j).card) ∨
     (∃ (M_c : ℕ) (Z_c : Fin M_c → Finset V) (p_c q_c : Fin M_c → V)
        (T_c : ℕ) (J_c : Fin T_c → Finset V),
        1 ≤ M_c ∧ 1 ≤ T_c ∧
        ((Finset.univ : Finset (Fin M_c)) : Set (Fin M_c)).PairwiseDisjoint Z_c ∧
        W.card < 4096 * (Finset.univ.biUnion Z_c).card ∧
        (∀ j : Fin M_c,
          Z_c j ⊆ S_star ∧ (Z_c j).Nonempty ∧
          p_c j ∈ S_star ∧ q_c j ∈ S_star ∧ p_c j ≠ q_c j ∧ ¬ G.Adj (p_c j) (q_c j) ∧
          (∀ z ∈ Z_c j, z ≠ p_c j ∧ z ≠ q_c j ∧ G.Adj (p_c j) z ∧ ¬ G.Adj (q_c j) z) ∧
          subIndepNum G (Z_c j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) ∧
        ((Finset.univ : Finset (Fin T_c)) : Set (Fin T_c)).PairwiseDisjoint J_c ∧
        W.card < 8192 * (Finset.univ.biUnion J_c).card ∧
        ∀ t : Fin T_c,
          J_c t ⊆ Finset.univ.biUnion Z_c ∧
          G.IsIndepSet ((J_c t) : Set V) ∧
          (J_c t).card = (7 * a) / 8 + 1)) := by
  -- First reuse `multiSlice_threeQuarterDrop_or_crossSlice_rebuilding` to get the `1 / 4096` split!
  rcases multiSlice_threeQuarterDrop_or_crossSlice_rebuilding G hW_8192 (by omega) hW_ind hSW
      hdisj hprops hW_2048 with
    ⟨U'', hU''_S, hU''_ne, hU''_lt_W, hW_8192_U'', h34_drop⟩ |
    (⟨M_h, Z_h, p_h, q_h, _, _, hMh_pos, _, hZh_disj, hW_4096_Zh, hZh_props, _, _, _⟩ |
     ⟨M_c, Z_c, p_c, q_c, hMc_pos, hZc_disj, hW_4096_Zc, hZc_props⟩)
  · left
    exact ⟨U'', hU''_S, hU''_ne, hU''_lt_W, hW_8192_U'', by omega⟩
  · set U_h := Finset.univ.biUnion Z_h
    have hUh_S : U_h ⊆ S_star := Finset.biUnion_subset.mpr (fun j _ => (hZh_props j).1)
    have hUh_pos : 1 ≤ U_h.card := by omega
    let k_78 := (7 * a) / 8 + 1
    rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking G hUh_pos (k := k_78) (by omega) with
      ⟨U'', hU''_Uh, hUh_2U'', hU''_ind⟩ |
      ⟨T_h, J_h, hTh_pos, hJh_disj, hUh_lt_2Jh, hJh_props⟩
    · left
      have hU''_S : U'' ⊆ S_star := hU''_Uh.trans hUh_S
      have hU''_W : U'' ⊆ W := hU''_S.trans hSW
      have h8_7 : 8 * subIndepNum G U'' ≤ 7 * a := by
        change subIndepNum G U'' ≤ (7 * a) / 8 + 1 - 1 at hU''_ind
        omega
      have hU''_lt_W : U''.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
        have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
        rw [h_eq, hW_ind] at h8_7; omega
      exact ⟨U'', hU''_S, Finset.card_pos.mp (by omega), hU''_lt_W, by omega, h8_7⟩
    · right; left
      refine ⟨M_h, Z_h, p_h, q_h, T_h, J_h, hMh_pos, hTh_pos, hZh_disj, hW_4096_Zh, hZh_props,
        hJh_disj, by omega, fun t => ?_⟩
      obtain ⟨hJt_Uh, hJt_ind, hJt_card⟩ := hJh_props t
      refine ⟨hJt_Uh, hJt_ind, hJt_card, fun j => ?_⟩
      have h_inter_ind : G.IsIndepSet ((J_h t ∩ Z_h j : Finset V) : Set V) :=
        hJt_ind.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
      have h_inter_le : (J_h t ∩ Z_h j).card ≤ a / 2 := by
        have h1 : (J_h t ∩ Z_h j).card ≤ subIndepNum G (Z_h j) :=
          card_le_subIndepNum_of_subset Finset.inter_subset_right h_inter_ind
        have h2 := (hZh_props j).2.2.2.2.2.2.2
        omega
      have hsplit : (J_h t \ Z_h j).card + (J_h t ∩ Z_h j).card = (J_h t).card :=
        Finset.card_sdiff_add_card_inter (J_h t) (Z_h j)
      omega
  · set U_c := Finset.univ.biUnion Z_c
    have hUc_S : U_c ⊆ S_star := Finset.biUnion_subset.mpr (fun j _ => (hZc_props j).1)
    have hUc_pos : 1 ≤ U_c.card := by omega
    let k_78 := (7 * a) / 8 + 1
    rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking G hUc_pos (k := k_78) (by omega) with
      ⟨U'', hU''_Uc, hUc_2U'', hU''_ind⟩ |
      ⟨T_c, J_c, hTc_pos, hJc_disj, hUc_lt_2Jc, hJc_props⟩
    · left
      have hU''_S : U'' ⊆ S_star := hU''_Uc.trans hUc_S
      have hU''_W : U'' ⊆ W := hU''_S.trans hSW
      have h8_7 : 8 * subIndepNum G U'' ≤ 7 * a := by
        change subIndepNum G U'' ≤ (7 * a) / 8 + 1 - 1 at hU''_ind
        omega
      have hU''_lt_W : U''.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
        have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
        rw [h_eq, hW_ind] at h8_7; omega
      exact ⟨U'', hU''_S, Finset.card_pos.mp (by omega), hU''_lt_W, by omega, h8_7⟩
    · right; right
      exact ⟨M_c, Z_c, p_c, q_c, T_c, J_c, hMc_pos, hTc_pos, hZc_disj, hW_4096_Zc, hZc_props,
        hJc_disj, by omega, hJc_props⟩

/-- **Scale-Free Primal `L_2(u₀)` Midpoint Anticomplete-Pair Peeling Under Step Bound `Δ_G`**:
For any `u₀ ∈ U'` and `1 ≤ Δ_G` such that every `y ∈ bfsLayer G U' {u₀} 1` has at most `Δ_G`
`G`-neighbors in `bfsLayer G U' {u₀} 2` and `2 * Δ_G < (bfsLayer G U' {u₀} 2).card`, greedy
accumulation of `Y_left ⊆ bfsLayer G U' {u₀} 1` up to `(bfsLayer G U' {u₀} 2).card ≤ 2 * U_left.card`
partitions `bfsLayer G U' {u₀} 2 = U_left ∪ U_right` (`Disjoint U_left U_right`) with
`U_right.Nonempty`, `(bfsLayer G U' {u₀} 2).card < 2 * U_right.card + 2 * Δ_G`,
`(bfsLayer G U' {u₀} 2).card ≤ 2 * Δ_G * Y_left.card`, `IsAnticompletePair G Y_left U_right`, and
`subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U'`. -/
theorem bfs_layerTwo_midpoint_anticompleteSplit_of_stepBound
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U' : Finset V} {u₀ : V} {Δ_G : ℕ}
    (_hΔ_pos : 1 ≤ Δ_G)
    (hu₀ : u₀ ∈ U')
    (hL1_Δ : ∀ y ∈ bfsLayer G U' {u₀} 1,
      ((bfsLayer G U' {u₀} 2).filter (fun z => G.Adj y z)).card ≤ Δ_G)
    (h2Δ_L2 : 2 * Δ_G < (bfsLayer G U' {u₀} 2).card) :
    ∃ (Y_left U_left U_right : Finset V),
      Y_left ⊆ bfsLayer G U' {u₀} 1 ∧
      U_left ⊆ bfsLayer G U' {u₀} 2 ∧
      U_right ⊆ bfsLayer G U' {u₀} 2 ∧
      Disjoint U_left U_right ∧
      U_left ∪ U_right = bfsLayer G U' {u₀} 2 ∧
      (bfsLayer G U' {u₀} 2).card ≤ 2 * U_left.card ∧
      (bfsLayer G U' {u₀} 2).card < 2 * U_right.card + 2 * Δ_G ∧
      U_right.Nonempty ∧
      (bfsLayer G U' {u₀} 2).card ≤ 2 * Δ_G * Y_left.card ∧
      IsAnticompletePair G Y_left U_right ∧
      subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U' := by
  set L₁ := bfsLayer G U' {u₀} 1
  set L₂ := bfsLayer G U' {u₀} 2
  let N₂ : V → Finset V := fun y => L₂.filter (fun z => G.Adj y z)
  obtain ⟨_, _, hL2_cov⟩ := bfs_layerTwo_cover_and_indepStep G hu₀
  have hanti_sdiff : ∀ Y ⊆ L₁, IsAnticompletePair G Y (L₂ \ Y.biUnion N₂) := by
    intro Y hYL₁
    refine ⟨Finset.disjoint_left.mpr (fun x hxY hxR =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2
        (bfsLayer_subset_iteratedBall G U' {u₀} 1 (hYL₁ hxY))),
      fun y hyY z hzR => ?_⟩
    obtain ⟨hzL₂, hz_notU⟩ := Finset.mem_sdiff.mp hzR
    intro hadj
    exact hz_notU (Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨hzL₂, hadj⟩⟩)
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
        · have h2U'_lt : 2 * (Y'.biUnion N₂).card < L₂.card := not_le.mp hcross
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
  have h0_lt : 2 * ((∅ : Finset V).biUnion N₂).card < L₂.card := by
    simp only [Finset.biUnion_empty, Finset.card_empty, mul_zero]; omega
  obtain ⟨Y_left, hYL₁, hL₂_le_2U, h2U_lt⟩ :=
    hpeel L₁.card ∅ (Finset.empty_subset L₁) h0_lt (by simp)
  let U_left := Y_left.biUnion N₂
  let U_right := L₂ \ U_left
  have hUl_L₂ : U_left ⊆ L₂ := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ L₂)
  have hUr_L₂ : U_right ⊆ L₂ := Finset.sdiff_subset
  have hcard_lr : U_left.card + U_right.card = L₂.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hUl_L₂]
  have hUl_le : U_left.card ≤ Y_left.card * Δ_G := by
    calc U_left.card ≤ ∑ y ∈ Y_left, (N₂ y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Y_left, Δ_G := Finset.sum_le_sum (fun y hy => hL1_Δ y (hYL₁ hy))
      _ = Y_left.card * Δ_G := by rw [Finset.sum_const, smul_eq_mul]
  change L₂.card ≤ 2 * U_left.card at hL₂_le_2U
  change 2 * U_left.card < L₂.card + 2 * Δ_G at h2U_lt
  have hUr_bound : L₂.card < 2 * U_right.card + 2 * Δ_G := by omega
  have hUr_ne : U_right.Nonempty := Finset.card_pos.mp (by omega)
  have hY_bound : L₂.card ≤ 2 * Δ_G * Y_left.card := by
    calc L₂.card ≤ 2 * U_left.card := hL₂_le_2U
      _ ≤ 2 * (Y_left.card * Δ_G) := Nat.mul_le_mul_left 2 hUl_le
      _ = 2 * Δ_G * Y_left.card := by ring
  have hanti_YU : IsAnticompletePair G Y_left U_right := hanti_sdiff Y_left hYL₁
  have hind_sum : subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U' :=
    subIndepNum_add_le_of_isAnticompletePair G
      (hYL₁.trans (bfsLayer_subset G U' {u₀} 1))
      (hUr_L₂.trans (bfsLayer_subset G U' {u₀} 2)) hanti_YU
  exact ⟨Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset hUl_L₂, hL₂_le_2U, hUr_bound, hUr_ne, hY_bound,
    hanti_YU, hind_sum⟩

/-- **Primal Single-Layer `L_2(u₀)` Midpoint Anticomplete-Pair Peeling on `< |U'| / 32`-Degree Cores**:
Given `u₀ ∈ U' ⊆ W` (`64 ≤ W.card`, `W.card < 2 * U'.card`),
`∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card`, and
`3 * U'.card < 4 * (bfsLayer G U' {u₀} 2).card`, midpoint peeling produces
`Y_left ⊆ bfsLayer G U' {u₀} 1` and `U_left ∪ U_right = bfsLayer G U' {u₀} 2`
(`Disjoint U_left U_right`) satisfying `3 * W.card < 16 * U_left.card`,
**`11 * W.card < 64 * U_right.card`** (`W.card < 6 * U_right.card`), **`13 ≤ Y_left.card`**,
**`IsAnticompletePair G Y_left U_right`**, and
**`subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U'`**. -/
theorem bfs_layerTwo_midpoint_anticompleteSplit
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U' : Finset V} {u₀ : V}
    (hW64 : 64 ≤ W.card)
    (hW_lt_2U : W.card < 2 * U'.card)
    (hu₀ : u₀ ∈ U')
    (hU'_deg : ∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card)
    (h3_4_L2 : 3 * U'.card < 4 * (bfsLayer G U' {u₀} 2).card) :
    ∃ (Y_left U_left U_right : Finset V),
      Y_left ⊆ bfsLayer G U' {u₀} 1 ∧
      U_left ⊆ bfsLayer G U' {u₀} 2 ∧
      U_right ⊆ bfsLayer G U' {u₀} 2 ∧
      Disjoint U_left U_right ∧
      U_left ∪ U_right = bfsLayer G U' {u₀} 2 ∧
      3 * W.card < 16 * U_left.card ∧
      11 * W.card < 64 * U_right.card ∧
      13 ≤ Y_left.card ∧
      IsAnticompletePair G Y_left U_right ∧
      subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G U' := by
  let Δ_G := (U'.card - 1) / 32
  have hΔ_pos : 1 ≤ Δ_G := by dsimp only [Δ_G]; omega
  have h32Δ_lt : 32 * Δ_G < U'.card := by dsimp only [Δ_G]; omega
  have hL1_Δ : ∀ y ∈ bfsLayer G U' {u₀} 1,
      ((bfsLayer G U' {u₀} 2).filter (fun z => G.Adj y z)).card ≤ Δ_G := by
    intro y hy
    have hyU' : y ∈ U' := bfsLayer_subset G U' {u₀} 1 hy
    have hsub : (bfsLayer G U' {u₀} 2).filter (fun z => G.Adj y z) ⊆
        U'.filter (fun z => G.Adj y z) :=
      Finset.filter_subset_filter _ (bfsLayer_subset G U' {u₀} 2)
    have h32_y : 32 * ((bfsLayer G U' {u₀} 2).filter (fun z => G.Adj y z)).card < U'.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 32 (Finset.card_le_card hsub)) (hU'_deg y hyU')
    dsimp only [Δ_G]; omega
  have h2Δ_L2 : 2 * Δ_G < (bfsLayer G U' {u₀} 2).card := by omega
  obtain ⟨Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj, hunion, hmid, hUr_b, _,
    hY_b, hanti, hind_sum⟩ :=
    bfs_layerTwo_midpoint_anticompleteSplit_of_stepBound G hΔ_pos hu₀ hL1_Δ h2Δ_L2
  have h3W_16Ul : 3 * W.card < 16 * U_left.card := by omega
  have h11W_64Ur : 11 * W.card < 64 * U_right.card := by omega
  have h13_Y : 13 ≤ Y_left.card := by
    have h1 : 3 * U'.card < 4 * (2 * Δ_G * Y_left.card) :=
      lt_of_lt_of_le h3_4_L2 (Nat.mul_le_mul_left 4 hY_b)
    have h2 : 4 * (32 * Δ_G) * 3 < 4 * (32 * Δ_G) * Y_left.card := by
      -- Even stronger: `12 * (32 * Δ_G) < 32 * Δ_G * Y_left.card`!
      have h3 : 12 * (32 * Δ_G) < 12 * U'.card := Nat.mul_lt_mul_of_pos_left h32Δ_lt (by decide)
      have h4 : 12 * U'.card < 32 * Δ_G * Y_left.card := by linarith
      linarith
    have h12_lt : 12 * (32 * Δ_G) < Y_left.card * (32 * Δ_G) := by
      have h3 : 12 * (32 * Δ_G) < 12 * U'.card := Nat.mul_lt_mul_of_pos_left h32Δ_lt (by decide)
      linarith
    have hgt12 : 12 < Y_left.card := Nat.lt_of_mul_lt_mul_right h12_lt
    omega
  exact ⟨Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj, hunion,
    h3W_16Ul, h11W_64Ur, h13_Y, hanti, hind_sum⟩

end ClassicalPrimalMidpointAndSevenEighthsSection


/-! ## Part 3: Master Max-Co-Degree Bridge & Primal-Midpoint Closure and `Fin 21` Simplicial-Leaf Witness -/

section ClassicalMaxCoDegMasterSection

open Classical

/-- **Master Max-Co-Degree Transition-Blockade, `(7 / 8)`-Rebuilding & Primal-Midpoint Closure for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Upgrades `hasErdosHajnalProperty_cycleGraph_six_of_midpointCoL2_and_turanSliver_closure` across
every surviving active node `W` (`32 ≤ K₀`, `(4 * 2 ^ 256) ^ 2 ≤ M₁`, `0 < c ≤ 1 / 512`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`, `(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`):
* **Regime I (`512 * D_star ≤ W.card`)**:
  - Roots direct complete-split peeling on `P_good ⊆ P_star` (`W.card < 4 * P_good.card`,
    `∀ U ⊆ P_good, ∀ u ∈ U, nondeg_U(u) ≤ 4 * D_star`) at its exact maximum-non-degree vertex
    `r₀ ∈ P_good` (`Δ₀ = nondeg_{P_good}(r₀)`), enforcing `(W.card : ℝ) ^ (1 - c) < 4 * ((Δ₀ + 1 : ℕ) : ℝ)`
    and producing either a `> (7 / 64) |W|` outer complete split `(B₁, Out₂)` with
    `(W.card : ℝ) ^ (1 - c) < 4 * (B₁.card : ℝ)`, `K₀ * B₁.card < W.card`, and
    `15 * a < 16 * subIndepNum H Out₂`, or a `> (5 / 64) |W|` midpoint complete split
    `(Y₀, U_left₀, U_right₀)` with `K₀ * Y₀.card < W.card`, `subIndepNum H Y₀ + 1 ≤ a`, and
    `15 * a < 16 * subIndepNum H U_right₀`.
  - Simultaneously supplies an **`(s + 1)`-block transition complete blockade**
    `B_blk : Fin (s + 1) → Finset (Fin m)` (`1 ≤ s`) inside `P_good` bridging Regime I into a
    constant-co-density tail block `U_last = B_blk (Fin.last s)` satisfying
    `10 * D_star < U_last.card < 8 * (4 * D_star + 1)` and
    `(5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < (U_last.card : ℝ)`.
* **Regime II (`W.card < 512 * D_star`)**:
  - Upgrades both multi-slice packings on `S_star` (`Z_h` and `Z_c`) and cross-`2`-ball rebuilding
    on `C_star` to near-maximum **`((7 * a) / 8 + 1)`-independent packings** via
    `sevenEighthsDrop_8192_closes_scaleFree_potential`.
  - Applies primal midpoint anticomplete-pair peeling on single-layer `bfsLayer H U' {u₀} 2`,
    closing `(15 / 16)`-drop on `U_right` (`11 * W.card < 64 * U_right.card`) and enforcing
    `13 ≤ Y_left.card`, `K₀ * Y_left.card < W.card`, `IsAnticompletePair H Y_left U_right`,
    `subIndepNum H Y_left + subIndepNum H U_right ≤ a`, `16 * subIndepNum H Y_left < a`, and
    `15 * a < 16 * subIndepNum H U_right`. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_maxCoDegBridge_and_primalMidpoint_closure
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
            (W.card : ℝ) ^ (1 - c) < 4 * (D_star : ℝ) →
            W.card ^ 3 < 256 * D_star ^ 4 →
            64 * a ^ 2 * W.card < D_star ^ 2 →
            4096 * a ^ 2 < D_star →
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
              ∃ (P_good : Finset (Fin m)) (r₀ : Fin m) (Δ₀ : ℕ)
                (s : ℕ) (B_blk : Fin (s + 1) → Finset (Fin m)),
                P_good ⊆ P_star ∧ W.card < 4 * P_good.card ∧
                (∀ U ⊆ P_good, ∀ u ∈ U,
                  (U.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card ≤ 4 * D_star) ∧
                r₀ ∈ P_good ∧ Δ₀ ≤ 4 * D_star ∧
                (P_good.filter (fun w => r₀ ≠ w ∧ ¬ H.Adj r₀ w)).card = Δ₀ ∧
                (∀ u ∈ P_good,
                  (P_good.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card ≤ Δ₀) ∧
                (W.card : ℝ) ^ (1 - c) < 4 * ((Δ₀ + 1 : ℕ) : ℝ) ∧
                1 ≤ s ∧
                (∀ j : Fin (s + 1), B_blk j ⊆ P_good ∧ (B_blk j).Nonempty) ∧
                IsCompleteBlockade H B_blk ∧
                (∑ j : Fin (s + 1), subCliqueNum H (B_blk j)) ≤ subCliqueNum H W ∧
                s + subCliqueNum H (B_blk (Fin.last s)) ≤ subCliqueNum H W ∧
                10 * D_star < (B_blk (Fin.last s)).card ∧
                (B_blk (Fin.last s)).card < 8 * (4 * D_star + 1) ∧
                (5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < ((B_blk (Fin.last s)).card : ℝ) ∧
                ((∃ (B₁ Out₂ : Finset (Fin m)),
                    B₁ = insert r₀ (P_good.filter (fun w => r₀ ≠ w ∧ ¬ H.Adj r₀ w)) ∧
                    Out₂ ⊆ P_good ∧
                    B₁.card = Δ₀ + 1 ∧
                    (W.card : ℝ) ^ (1 - c) < 4 * (B₁.card : ℝ) ∧
                    K₀ * B₁.card < W.card ∧
                    7 * W.card < 64 * Out₂.card ∧
                    IsCompletePair H B₁ Out₂ ∧
                    subCliqueNum H B₁ + subCliqueNum H Out₂ ≤ subCliqueNum H W ∧
                    15 * a < 16 * subIndepNum H Out₂) ∨
                 (∃ (Y₀ U_left₀ U_right₀ : Finset (Fin m)),
                    Y₀ ⊆ P_good.filter (fun w => r₀ ≠ w ∧ ¬ H.Adj r₀ w) ∧
                    U_left₀ ⊆ P_good ∧ U_right₀ ⊆ P_good ∧
                    Disjoint U_left₀ U_right₀ ∧
                    5 * W.card < 64 * U_right₀.card ∧
                    7 * W.card < 64 * Δ₀ * Y₀.card ∧
                    1 ≤ Y₀.card ∧
                    K₀ * Y₀.card < W.card ∧
                    subIndepNum H Y₀ + 1 ≤ a ∧
                    IsCompletePair H Y₀ U_right₀ ∧
                    subCliqueNum H Y₀ + subCliqueNum H U_right₀ ≤ subCliqueNum H W ∧
                    15 * a < 16 * subIndepNum H U_right₀))) ∨
             (W.card < 512 * D_star ∧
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
                  W.card < 8192 * (Finset.univ.biUnion J_h).card ∧
                  ∀ t : Fin T_h,
                    J_h t ⊆ Finset.univ.biUnion Z_h ∧
                    H.IsIndepSet ((J_h t) : Set (Fin m)) ∧
                    (J_h t).card = (7 * a) / 8 + 1 ∧
                    ∀ j : Fin M_h, ((7 * a) / 8 + 1) - (a / 2) ≤ (J_h t \ Z_h j).card) ∨
               (∃ (M_c : ℕ) (Z_c : Fin M_c → Finset (Fin m)) (p_c q_c : Fin M_c → Fin m)
                  (T_c : ℕ) (J_c : Fin T_c → Finset (Fin m)),
                  1 ≤ M_c ∧ 1 ≤ T_c ∧
                  ((Finset.univ : Finset (Fin M_c)) : Set (Fin M_c)).PairwiseDisjoint Z_c ∧
                  W.card < 4096 * (Finset.univ.biUnion Z_c).card ∧
                  (∀ j : Fin M_c,
                    Z_c j ⊆ S_star ∧ (Z_c j).Nonempty ∧
                    p_c j ∈ S_star ∧ q_c j ∈ S_star ∧ p_c j ≠ q_c j ∧
                    ¬ H.Adj (p_c j) (q_c j) ∧
                    (∀ z ∈ Z_c j, z ≠ p_c j ∧ z ≠ q_c j ∧
                      H.Adj (p_c j) z ∧ ¬ H.Adj (q_c j) z) ∧
                    subIndepNum H (Z_c j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) ∧
                  ((Finset.univ : Finset (Fin T_c)) : Set (Fin T_c)).PairwiseDisjoint J_c ∧
                  W.card < 8192 * (Finset.univ.biUnion J_c).card ∧
                  ∀ t : Fin T_c,
                    J_c t ⊆ Finset.univ.biUnion Z_c ∧
                    H.IsIndepSet ((J_c t) : Set (Fin m)) ∧
                    (J_c t).card = (7 * a) / 8 + 1)) ∧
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
                        K₀ * (iteratedBall H U' {u₀} 1).card < W.card ∧
                        IsAnticompletePair H (iteratedBall H U' {u₀} 1)
                          (U' \ iteratedBall H U' {u₀} 2) ∧
                        16 * subIndepNum H (iteratedBall H U' {u₀} 1) < a ∧
                        15 * a < 16 * subIndepNum H (U' \ iteratedBall H U' {u₀} 2)) ∨
                       (8 * (iteratedBall H U' {u₀} 1).card < U'.card ∧
                        8 * (U' \ iteratedBall H U' {u₀} 2).card < U'.card ∧
                        3 * U'.card < 4 * (bfsLayer H U' {u₀} 2).card ∧
                        subIndepNum H (bfsLayer H U' {u₀} 2) + 1 ≤ a ∧
                        15 * a < 16 * subIndepNum H (bfsLayer H U' {u₀} 2) ∧
                        ∃ (Y_left U_left U_right : Finset (Fin m)),
                          Y_left ⊆ bfsLayer H U' {u₀} 1 ∧
                          U_left ⊆ bfsLayer H U' {u₀} 2 ∧
                          U_right ⊆ bfsLayer H U' {u₀} 2 ∧
                          Disjoint U_left U_right ∧
                          U_left ∪ U_right = bfsLayer H U' {u₀} 2 ∧
                          3 * W.card < 16 * U_left.card ∧
                          11 * W.card < 64 * U_right.card ∧
                          13 ≤ Y_left.card ∧
                          K₀ * Y_left.card < W.card ∧
                          IsAnticompletePair H Y_left U_right ∧
                          subIndepNum H Y_left + subIndepNum H U_right ≤ a ∧
                          16 * subIndepNum H Y_left < a ∧
                          15 * a < 16 * subIndepNum H U_right))) ∨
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
                      7 * W.card < 32 * (Finset.univ.biUnion J_new).card ∧
                      ∀ t : Fin T_new,
                        J_new t ⊆ C_star ∧ H.IsIndepSet ((J_new t) : Set (Fin m)) ∧
                        (J_new t).card = (7 * a) / 8 + 1 ∧
                        ∀ j : Fin P_dom.card,
                          ((7 * a) / 8 + 1) - ((a - 1) / 16) ≤ (J_new t \ Z j).card))) ∨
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
  refine hasErdosHajnalProperty_cycleGraph_six_of_midpointCoL2_and_turanSliver_closure
    hK hK₀ hM₁ hc_pos hc_le hKc_le2 hE_pivot hE_pure ?_
  intro _δ m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ a ha_big hW_act hloc_pure _k _r_T D_star T P_star S_star J
    hD_pos h2r_T hPW hP_half hW_cl hEnon_P
    hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
    hT2_sliver hW_1024_r3 hsliver_rpow
    hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hregimes
  have ha_pos : 1 ≤ a := by omega
  have ha_ge8 : 8 ≤ a := by omega
  have hW_big : (4 * 2 ^ 256) ^ 2 ≤ W.card := hM₁.trans hW_M₁
  have hW_8192 : 8192 ≤ W.card := le_trans (by decide : 8192 ≤ 2097152) (hM₁_2M.trans hW_M₁)
  have hW64 : 64 ≤ W.card := by omega
  have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := by positivity
  rcases hregimes with ⟨h512, _⟩ | ⟨hlt512, _hmulti_old, hprimal_or_dense⟩
  · -- Regime I (`512 * D_star ≤ W.card`): direct max-co-degree split + transition blockade!
    obtain ⟨P_good, hPg_P, _, hW_lt_4Pg, _, hPg_4D⟩ :=
      exists_fourDstar_boundedCoDeg_quarterCore H (by omega) hD_pos hPW hP_half hEnon_P
    have hPg_W : P_good ⊆ W := hPg_P.trans hPW
    have hPg_ne : P_good.Nonempty := Finset.card_pos.mp (by omega)
    have hWc_le_4D : (W.card : ℝ) ^ c ≤ 4 * (D_star : ℝ) := by
      have hW_ge1_r : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ W.card)
      exact (Real.rpow_le_rpow_of_exponent_le hW_ge1_r (by linarith)).trans hD_large.le
    rcases coGood_iterated_completeBlockade_to_constCoDensity H hD_pos h512 hPg_W hW_lt_4Pg
        hPg_4D hWc_le_4D with
      hclq_iter | ⟨s, B_blk, hs_pos, hB_props, hB_blk, hsum_cl, hs_cl, h10_last, hlt_last⟩
    · exact Or.inl hclq_iter
    · have h52_last : (5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < ((B_blk (Fin.last s)).card : ℝ) := by
        have h10_r : 10 * (D_star : ℝ) < ((B_blk (Fin.last s)).card : ℝ) := by
          exact_mod_cast h10_last
        linarith
      obtain ⟨r₀, Δ₀, hr₀_Pg, hr₀_deg, hmax₀, hPg_cl, hsplit₀⟩ :=
        maxCoDeg_root_clique_or_completeSplit H hPg_ne
      have hΔ₀_le_4D : Δ₀ ≤ 4 * D_star := by
        rw [← hr₀_deg]; exact hPg_4D P_good (Finset.Subset.refl _) r₀ hr₀_Pg
      by_cases hΔ₀_small : 4 * ((Δ₀ + 1 : ℕ) : ℝ) ≤ (W.card : ℝ) ^ (1 - c)
      · left
        have hW_4Δ : W.card ≤ (4 * (Δ₀ + 1)) * subCliqueNum H W := by
          calc W.card ≤ 4 * P_good.card := hW_lt_4Pg.le
            _ ≤ 4 * ((Δ₀ + 1) * subCliqueNum H P_good) := Nat.mul_le_mul_left 4 hPg_cl
            _ = (4 * (Δ₀ + 1)) * subCliqueNum H P_good := by ring
            _ ≤ (4 * (Δ₀ + 1)) * subCliqueNum H W :=
                Nat.mul_le_mul_left _ (subCliqueNum_mono hPg_W)
        have hW_r : (W.card : ℝ) ≤ (4 * ((Δ₀ + 1 : ℕ) : ℝ)) * (subCliqueNum H W : ℝ) := by
          exact_mod_cast hW_4Δ
        have h1 : (W.card : ℝ) ≤ (W.card : ℝ) ^ (1 - c) * (subCliqueNum H W : ℝ) :=
          hW_r.trans (mul_le_mul_of_nonneg_right hΔ₀_small (Nat.cast_nonneg _))
        have hsplit_W : (W.card : ℝ) = (W.card : ℝ) ^ (1 - c) * (W.card : ℝ) ^ c := by
          rw [← Real.rpow_add hW_pos_r, sub_add_cancel, Real.rpow_one]
        have hpow_pos : 0 < (W.card : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos hW_pos_r (1 - c)
        have h2 : (W.card : ℝ) ^ (1 - c) * (W.card : ℝ) ^ c ≤
            (W.card : ℝ) ^ (1 - c) * (subCliqueNum H W : ℝ) := by
          calc (W.card : ℝ) ^ (1 - c) * (W.card : ℝ) ^ c
              = (W.card : ℝ) := hsplit_W.symm
            _ ≤ (W.card : ℝ) ^ (1 - c) * (subCliqueNum H W : ℝ) := h1
        exact le_of_mul_le_mul_left h2 hpow_pos
      · have hΔ₀_large : (W.card : ℝ) ^ (1 - c) < 4 * ((Δ₀ + 1 : ℕ) : ℝ) :=
          not_le.mp hΔ₀_small
        have hΔ₀_pos : 1 ≤ Δ₀ := by
          by_contra h0
          have hΔ0 : Δ₀ = 0 := by omega
          have h64_le : (64 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW64
          have h1 : (64 : ℝ) ^ (1 / 2 : ℝ) ≤ (W.card : ℝ) ^ (1 - c) := by
            calc (64 : ℝ) ^ (1 / 2 : ℝ) ≤ (W.card : ℝ) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by norm_num) h64_le (by norm_num)
              _ ≤ (W.card : ℝ) ^ (1 - c) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have h8 : (8 : ℝ) ≤ (64 : ℝ) ^ (1 / 2 : ℝ) := by
            have heq : (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          have hlt4 : (W.card : ℝ) ^ (1 - c) < 4 := by
            rw [hΔ0] at hΔ₀_large; push_cast at hΔ₀_large; linarith
          linarith
        have h8Δ₀ : 8 * (Δ₀ + 1) ≤ P_good.card := by omega
        obtain ⟨_, hB₁_card, hbranches₀⟩ := hsplit₀ hΔ₀_pos h8Δ₀
        rcases hbranches₀ with
          ⟨Out₂, hOut_Pg, h7Pg_16Out, _, hcomp_B₁_Out, hcl_B₁_Out⟩ |
          ⟨Y₀, U_left₀, U_right₀, hY₀_L₁, hUl₀_s, hUr₀_s, hdisj₀, _, _, h5Pg_16Ur, h7Pg_16ΔY,
            h1_Y₀, hind_Y₀_Pg, hcomp_Y₀_Ur, hcl_Y₀_Ur⟩
        · set B₁ := insert r₀ (P_good.filter (fun w => r₀ ≠ w ∧ ¬ H.Adj r₀ w))
          have hB₁_Pg : B₁ ⊆ P_good := Finset.insert_subset_iff.mpr ⟨hr₀_Pg, Finset.filter_subset _ _⟩
          have hOut_W : Out₂ ⊆ W := hOut_Pg.trans hPg_W
          have h7W_64Out : 7 * W.card < 64 * Out₂.card := by omega
          by_cases hOut_drop : 16 * subIndepNum H Out₂ ≤ 15 * a
          · right; right
            exact hclose_drop128 H hOut_W (Finset.card_pos.mp (by omega)) (by omega) hOut_drop ha_pos
          · push Not at hOut_drop
            have hKB₁_lt : K₀ * B₁.card < W.card := by
              by_contra hge
              have hle_B₁ : W.card ≤ K₀ * B₁.card := not_lt.mp hge
              have hle_Out : W.card ≤ K₀ * Out₂.card := by
                have h10 : W.card ≤ 10 * Out₂.card := by omega
                exact h10.trans (Nat.mul_le_mul_right _ (by omega : 10 ≤ K₀))
              exact hloc_pure ⟨B₁, Out₂, hB₁_Pg.trans hPg_W, hOut_W, hle_B₁, hle_Out,
                Or.inl hcomp_B₁_Out⟩
            have h4B₁ : (W.card : ℝ) ^ (1 - c) < 4 * (B₁.card : ℝ) := by
              rwa [hB₁_card]
            exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
              W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
              hD_pos h2r_T hPW hP_half hW_cl hEnon_P
              hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
              hT2_sliver hW_1024_r3 hsliver_rpow
              hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
              (Or.inl ⟨h512, P_good, r₀, Δ₀, s, B_blk, hPg_P, hW_lt_4Pg, hPg_4D,
                hr₀_Pg, hΔ₀_le_4D, hr₀_deg, hmax₀, hΔ₀_large, hs_pos, hB_props, hB_blk,
                hsum_cl, hs_cl, h10_last, hlt_last, h52_last,
                Or.inl ⟨B₁, Out₂, rfl, hOut_Pg, hB₁_card, h4B₁, hKB₁_lt, h7W_64Out,
                  hcomp_B₁_Out, hcl_B₁_Out.trans (subCliqueNum_mono hPg_W), hOut_drop⟩⟩)
        · have hUr₀_Pg : U_right₀ ⊆ P_good := hUr₀_s.trans Finset.sdiff_subset
          have hUl₀_Pg : U_left₀ ⊆ P_good := hUl₀_s.trans Finset.sdiff_subset
          have hUr₀_W : U_right₀ ⊆ W := hUr₀_Pg.trans hPg_W
          have hY₀_W : Y₀ ⊆ W := (hY₀_L₁.trans (Finset.filter_subset _ P_good)).trans hPg_W
          have h5W_64Ur : 5 * W.card < 64 * U_right₀.card := by omega
          have h7W_64ΔY : 7 * W.card < 64 * Δ₀ * Y₀.card := by
            calc 7 * W.card < 7 * (4 * P_good.card) := Nat.mul_lt_mul_of_pos_left hW_lt_4Pg (by decide)
              _ = 4 * (7 * P_good.card) := by ring
              _ ≤ 4 * (16 * Δ₀ * Y₀.card) := Nat.mul_le_mul_left 4 h7Pg_16ΔY
              _ = 64 * Δ₀ * Y₀.card := by ring
          by_cases hUr₀_drop : 16 * subIndepNum H U_right₀ ≤ 15 * a
          · right; right
            exact hclose_drop128 H hUr₀_W (Finset.card_pos.mp (by omega)) (by omega) hUr₀_drop ha_pos
          · push Not at hUr₀_drop
            have hKY₀_lt : K₀ * Y₀.card < W.card := by
              by_contra hge
              have hle_Y : W.card ≤ K₀ * Y₀.card := not_lt.mp hge
              have hle_Ur : W.card ≤ K₀ * U_right₀.card := by
                have h13 : W.card ≤ 13 * U_right₀.card := by omega
                exact h13.trans (Nat.mul_le_mul_right _ (by omega : 13 ≤ K₀))
              exact hloc_pure ⟨Y₀, U_right₀, hY₀_W, hUr₀_W, hle_Y, hle_Ur, Or.inl hcomp_Y₀_Ur⟩
            exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
              W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
              hD_pos h2r_T hPW hP_half hW_cl hEnon_P
              hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
              hT2_sliver hW_1024_r3 hsliver_rpow
              hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
              (Or.inl ⟨h512, P_good, r₀, Δ₀, s, B_blk, hPg_P, hW_lt_4Pg, hPg_4D,
                hr₀_Pg, hΔ₀_le_4D, hr₀_deg, hmax₀, hΔ₀_large, hs_pos, hB_props, hB_blk,
                hsum_cl, hs_cl, h10_last, hlt_last, h52_last,
                Or.inr ⟨Y₀, U_left₀, U_right₀, hY₀_L₁, hUl₀_Pg, hUr₀_Pg, hdisj₀,
                  h5W_64Ur, h7W_64ΔY, h1_Y₀, hKY₀_lt,
                  hind_Y₀_Pg.trans (subIndepNum_mono hPg_W), hcomp_Y₀_Ur,
                  hcl_Y₀_Ur.trans (subCliqueNum_mono hPg_W), hUr₀_drop⟩⟩)
  · -- Regime II (`W.card < 512 * D_star`): `(7 / 8)`-near-max rebuilding + primal `L_2` midpoint!
    have h8a_3D : 8 * a ≤ 3 * D_star := by
      have ha_le_a2 : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
      omega
    have h64a2S_9D2 : 64 * a ^ 2 * S_star.card ≤ 9 * D_star ^ 2 := by
      have h1 : 64 * a ^ 2 * S_star.card ≤ 64 * a ^ 2 * W.card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hSW)
      omega
    rcases constDensity_multiSlice_packing_or_scaleFree_closure_of_inducedFree_cycleGraph_six
        hfree ha_pos rfl hc_pos hc_le hW_big hSW hS_half hS_min
        h8a_3D h64a2S_9D2 hlt512 with
      hclq | hblk | ⟨_, M_s, Z_s, p_s, q_s, _, hZs_disj, hZs_props, _, hW_2048⟩
    · exact Or.inl hclq
    · exact Or.inr (Or.inl hblk)
    · rcases multiSlice_sevenEighthsDrop_or_nearMax_rebuilding H
          hW_8192 ha_ge8 rfl hSW hZs_disj hZs_props hW_2048 with
        ⟨U'', hU''_S, hU''_ne, hU''_lt_W, hW_8192_U'', h78_drop⟩ | hmulti78
      · right; right
        exact ⟨U'', hU''_S.trans hSW, hU''_ne, hU''_lt_W,
          sevenEighthsDrop_8192_closes_scaleFree_potential H hc_pos hE_pivot
            hW_8192_U''.le h78_drop⟩
      · rcases hprimal_or_dense with
          ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8, hU'_deg, hC_anti,
            hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a, hrad3_or_reb⟩ |
          hdense_W
        · rcases hrad3_or_reb with
            ⟨u₀, hu₀P, h7_8_B3,
              ⟨hW16_out, hanti_out, h16_B1, h15_out⟩ |
              ⟨h8B1, h8out_pr, h3_4_L2, hind_L2_W, h15_L2⟩⟩ |
            ⟨Z, _, _, hZ_disj, hZ_covC, hZ_B2, hZ_16a, _, _, _, _⟩
          · -- Primal outer anticomplete split: enforce `K₀ * |B_1| < |W|`!
            have hKB1_lt : K₀ * (iteratedBall H U' {u₀} 1).card < W.card := by
              by_contra hge
              have hle_B1 : W.card ≤ K₀ * (iteratedBall H U' {u₀} 1).card := not_lt.mp hge
              have hle_out : W.card ≤ K₀ * (U' \ iteratedBall H U' {u₀} 2).card :=
                hW16_out.le.trans (Nat.mul_le_mul_right _ (by omega : 16 ≤ K₀))
              exact hloc_pure ⟨iteratedBall H U' {u₀} 1, U' \ iteratedBall H U' {u₀} 2,
                (iteratedBall_subset H U' {u₀} 1).trans hU'_W,
                Finset.sdiff_subset.trans hU'_W, hle_B1, hle_out, Or.inr hanti_out⟩
            exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
              W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
              hD_pos h2r_T hPW hP_half hW_cl hEnon_P
              hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
              hT2_sliver hW_1024_r3 hsliver_rpow
              hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
              (Or.inr ⟨hlt512, hmulti78,
                Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                  hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                  hC_cov2, hC_le_a,
                  Or.inl ⟨u₀, hu₀P, h7_8_B3,
                    Or.inl ⟨hW16_out, hKB1_lt, hanti_out, h16_B1, h15_out⟩⟩⟩⟩)
          · -- Primal single-layer `L_2(u₀)`: midpoint anticomplete split!
            have hu₀U : u₀ ∈ U' := hC_U' (hP_C hu₀P)
            obtain ⟨Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj_lr, hunion_lr,
              h3W_16Ul, h11W_64Ur, h13_Y, hanti_YU, hind_sum_U'⟩ :=
              bfs_layerTwo_midpoint_anticompleteSplit H hW64 hW_lt_2U hu₀U hU'_deg h3_4_L2
            have hUr_W : U_right ⊆ W :=
              (hUr_L₂.trans (bfsLayer_subset H U' {u₀} 2)).trans hU'_W
            have hYL_W : Y_left ⊆ W :=
              (hYL₁.trans (bfsLayer_subset H U' {u₀} 1)).trans hU'_W
            have hind_sum_a : subIndepNum H Y_left + subIndepNum H U_right ≤ a :=
              hind_sum_U'.trans (subIndepNum_mono hU'_W)
            by_cases hUr_drop : 16 * subIndepNum H U_right ≤ 15 * a
            · right; right
              exact hclose_drop128 H hUr_W (Finset.card_pos.mp (by omega)) (by omega)
                hUr_drop ha_pos
            · push Not at hUr_drop
              have h16_Y : 16 * subIndepNum H Y_left < a := by omega
              have hKY_lt : K₀ * Y_left.card < W.card := by
                by_contra hge
                have hle_Y : W.card ≤ K₀ * Y_left.card := not_lt.mp hge
                have hle_Ur : W.card ≤ K₀ * U_right.card := by
                  have h6 : W.card ≤ 6 * U_right.card := by omega
                  exact h6.trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ K₀))
                exact hloc_pure ⟨Y_left, U_right, hYL_W, hUr_W, hle_Y, hle_Ur, Or.inr hanti_YU⟩
              exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                hD_pos h2r_T hPW hP_half hW_cl hEnon_P
                hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
                hT2_sliver hW_1024_r3 hsliver_rpow
                hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                (Or.inr ⟨hlt512, hmulti78,
                  Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                    hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                    hC_cov2, hC_le_a,
                    Or.inl ⟨u₀, hu₀P, h7_8_B3,
                      Or.inr ⟨h8B1, h8out_pr, h3_4_L2, hind_L2_W, h15_L2,
                        Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj_lr, hunion_lr,
                        h3W_16Ul, h11W_64Ur, h13_Y, hKY_lt, hanti_YU, hind_sum_a, h16_Y,
                        hUr_drop⟩⟩⟩⟩)
          · -- Primal cross-`2`-ball rebuilding: upgrade `J_new` to `(7 * a) / 8 + 1`!
            have hC_W : C_star ⊆ W := hC_U'.trans hU'_W
            have h7W_16C : 7 * W.card < 16 * C_star.card := by omega
            have hC_pos : 1 ≤ C_star.card := by omega
            let k_78 := (7 * a) / 8 + 1
            rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking H hC_pos
                (k := k_78) (by omega) with
              ⟨U'', hU''_C, hC_2U'', hU''_ind⟩ |
              ⟨T_new, J_new, hTn_pos, hJn_disj, hC_lt_2Jn, hJn_props⟩
            · right; right
              have hU''_W : U'' ⊆ W := hU''_C.trans hC_W
              have h8_7 : 8 * subIndepNum H U'' ≤ 7 * a := by
                change subIndepNum H U'' ≤ (7 * a) / 8 + 1 - 1 at hU''_ind
                omega
              have hU''_lt_W : U''.card < W.card := by
                refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
                have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
                change 8 * subIndepNum H U'' ≤ 7 * subIndepNum H W at h8_7
                rw [h_eq] at h8_7; omega
              exact ⟨U'', hU''_W, Finset.card_pos.mp (by omega), hU''_lt_W,
                sevenEighthsDrop_8192_closes_scaleFree_potential H hc_pos hE_pivot
                  (by omega) h8_7⟩
            · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                hD_pos h2r_T hPW hP_half hW_cl hEnon_P
                hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
                hT2_sliver hW_1024_r3 hsliver_rpow
                hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                (Or.inr ⟨hlt512, hmulti78,
                  Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                    hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                    hC_cov2, hC_le_a,
                    Or.inr ⟨Z, T_new, J_new, hZ_disj, hZ_covC, hZ_B2, hZ_16a, hTn_pos,
                      hJn_disj, by omega, fun t => ⟨(hJn_props t).1, (hJn_props t).2.1,
                        (hJn_props t).2.2, fun j => by
                          have h_inter_ind : H.IsIndepSet ((J_new t ∩ Z j : Finset (Fin m)) : Set (Fin m)) :=
                            (hJn_props t).2.1.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
                          have h_inter_le : (J_new t ∩ Z j).card ≤ (a - 1) / 16 := by
                            have h1 : (J_new t ∩ Z j).card ≤ subIndepNum H (Z j) :=
                              card_le_subIndepNum_of_subset Finset.inter_subset_right h_inter_ind
                            have h2 : 16 * subIndepNum H (Z j) < a := hZ_16a j
                            omega
                          have hsplit_j : (J_new t \ Z j).card + (J_new t ∩ Z j).card =
                              (J_new t).card := Finset.card_sdiff_add_card_inter _ _
                          have hc_t : (J_new t).card = (7 * a) / 8 + 1 := (hJn_props t).2.2
                          have h_escape : ((7 * a) / 8 + 1) - ((a - 1) / 16) ≤
                              (J_new t \ Z j).card := by omega
                          exact h_escape⟩⟩⟩⟩)
        · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
            W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
            hD_pos h2r_T hPW hP_half hW_cl hEnon_P
            hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
            hT2_sliver hW_1024_r3 hsliver_rpow
            hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
            (Or.inr ⟨hlt512, hmulti78, Or.inr hdense_W⟩)

end ClassicalMaxCoDegMasterSection

/-! ### Concrete Non-Vacuity Witness on `Fin 21`: `C_6`-Free Simplicial-Leaf Single-Layer `L_2` Midpoint Anticomplete Split -/

private def splitStar21Adj (u v : Fin 21) : Bool :=
  (u != v) &&
  (((u.1 ≤ 4) && (v.1 ≤ 4)) ||
   ((1 ≤ u.1) && (u.1 ≤ 4) && (5 ≤ v.1) && ((v.1 - 5) / 4 + 1 == u.1)) ||
   ((1 ≤ v.1) && (v.1 ≤ 4) && (5 ≤ u.1) && ((u.1 - 5) / 4 + 1 == v.1)) ||
   ((5 ≤ u.1) && (5 ≤ v.1) && ((u.1 - 5) / 4 == (v.1 - 5) / 4)))

private def splitStar21Graph : SimpleGraph (Fin 21) where
  Adj u v := splitStar21Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableSplitStar21Adj : DecidableRel splitStar21Graph.Adj :=
  fun u v => by change Decidable (splitStar21Adj u v = true); infer_instance

private theorem splitStar21_simplicial_leaves :
    ∀ z u w : Fin 21, 5 ≤ z.1 → u ≠ w →
      splitStar21Graph.Adj z u → splitStar21Graph.Adj z w →
      splitStar21Graph.Adj u w := by
  decide

private theorem splitStar21_exists_leaf_of_inj_six :
    ∀ f : Fin 6 → Fin 21, Function.Injective f → ∃ i : Fin 6, 5 ≤ (f i).1 := by
  intro f hinj
  by_contra hnone
  push Not at hnone
  let g : Fin 6 → Fin 5 := fun i => ⟨(f i).1, hnone i⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hval : (g i).1 = (g j).1 := congrArg Fin.val hij
    exact hinj (Fin.ext hval)
  have hle := Fintype.card_le_of_injective g hg_inj
  simp at hle

private theorem cycleGraph_six_prev_next :
    ∀ i : Fin 6,
      (cycleGraph 6).Adj i (i - 1) ∧
      (cycleGraph 6).Adj i (i + 1) ∧
      i - 1 ≠ i + 1 ∧
      ¬ (cycleGraph 6).Adj (i - 1) (i + 1) := by
  decide

private theorem splitStar21_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) splitStar21Graph := by
  refine ⟨fun emb => ?_⟩
  obtain ⟨i, hi5⟩ := splitStar21_exists_leaf_of_inj_six emb emb.injective
  obtain ⟨hprev_adj, hnext_adj, hpn_ne, hpn_not_adj⟩ := cycleGraph_six_prev_next i
  exact hpn_not_adj (emb.map_rel_iff.mp (splitStar21_simplicial_leaves
    (emb i) (emb (i - 1)) (emb (i + 1)) hi5
    (fun h => hpn_ne (emb.injective h))
    (emb.map_rel_iff.mpr hprev_adj)
    (emb.map_rel_iff.mpr hnext_adj)))

/-- **Simplicial-Leaf Single-Layer `L_2` Midpoint Anticomplete-Split Non-Vacuity Witness on `Fin 21`**:
Certifies a `21`-vertex `InducedFree (cycleGraph 6)` simplicial-leaf graph `G` with
`bfsLayer G univ {0} 1 = {1, 2, 3, 4}`, `|bfsLayer G univ {0} 2| = 16` (`3 * 21 < 4 * 16`),
max `L_1 → L_2` degree `≤ 4`, and an explicit midpoint anticomplete split `(Y_left, U_left, U_right)`
produced by `bfs_layerTwo_midpoint_anticompleteSplit_of_stepBound` satisfying
`IsAnticompletePair G Y_left U_right` and
`subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G univ`. -/
theorem primalLayerTwo_midpoint_anticompleteSplit_witness :
    ∃ (G : SimpleGraph (Fin 21)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      bfsLayer G Finset.univ {0} 1 = {1, 2, 3, 4} ∧
      (bfsLayer G Finset.univ {0} 2).card = 16 ∧
      3 * (Finset.univ : Finset (Fin 21)).card < 4 * (bfsLayer G Finset.univ {0} 2).card ∧
      (∀ y ∈ bfsLayer G Finset.univ {0} 1,
        ((bfsLayer G Finset.univ {0} 2).filter (fun z => G.Adj y z)).card ≤ 4) ∧
      ∃ (Y_left U_left U_right : Finset (Fin 21)),
        Y_left ⊆ bfsLayer G Finset.univ {0} 1 ∧
        U_left ⊆ bfsLayer G Finset.univ {0} 2 ∧
        U_right ⊆ bfsLayer G Finset.univ {0} 2 ∧
        Disjoint U_left U_right ∧
        U_left ∪ U_right = bfsLayer G Finset.univ {0} 2 ∧
        (bfsLayer G Finset.univ {0} 2).card ≤ 2 * U_left.card ∧
        U_right.Nonempty ∧
        IsAnticompletePair G Y_left U_right ∧
        subIndepNum G Y_left + subIndepNum G U_right ≤ subIndepNum G Finset.univ := by
  have hdeg4 : ∀ y ∈ bfsLayer splitStar21Graph Finset.univ {(0 : Fin 21)} 1,
      ((bfsLayer splitStar21Graph Finset.univ {(0 : Fin 21)} 2).filter
        (fun z => splitStar21Graph.Adj y z)).card ≤ 4 := by decide
  have h2Δ : 2 * 4 < (bfsLayer splitStar21Graph Finset.univ {(0 : Fin 21)} 2).card := by decide
  obtain ⟨Y_left, U_left, U_right, hYL₁, hUl, hUr, hdisj, hunion, hmid, _, hUr_ne, _, hanti, hind⟩ :=
    bfs_layerTwo_midpoint_anticompleteSplit_of_stepBound splitStar21Graph (by decide : 1 ≤ 4)
      (Finset.mem_univ (0 : Fin 21)) hdeg4 h2Δ
  exact ⟨splitStar21Graph, instDecidableSplitStar21Adj, splitStar21_inducedFree_cycleGraph_six,
    by decide, by decide, by decide, hdeg4,
    Y_left, U_left, U_right, hYL₁, hUl, hUr, hdisj, hunion, hmid, hUr_ne, hanti, hind⟩

end TruthMines.ErdosHajnal
