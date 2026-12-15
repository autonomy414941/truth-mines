/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TuranSliverAndLayerFibers

/-!
# Pointwise `4 D_star`-Bounded Co-Degree Quarter-Core, `3 |W| < 256 D_star^2` Co-Layer Quadratic Lock, and Midpoint Complete-Split Peeling of `L_2^{Gᶜ}` for Single-Forbidden `C_6`

This module upgrades Regime I (`512 * D_star ≤ W.card`) of `C6TuranSliverAndLayerFibers.lean` by
replacing the coarse `< |U_co| / 32` co-degree core with an exact **`≤ 4 * D_star` pointwise
co-degree quarter-core `P_good ⊆ P_star`** and peeling the single co-layer `L_2^{Gᶜ}(r_star)`:

1. **Pointwise `4 * D_star`-Bounded Co-Degree Quarter-Core & Quadratic Co-Layer-`2` Size Bound**
   (`exists_fourDstar_boundedCoDeg_quarterCore`,
   `coGood_dualBfs_completePair_or_boundedCoLayers`):
   * Applies one-shot Markov pruning to `P_star ⊆ W` (`W.card ≤ 2 * P_star.card`,
     `E_non(P_star) ≤ 2 * D_star * P_star.card`) to extract `P_good ⊆ P_star` covering
     `W.card < 4 * P_good.card` such that **every** `u ∈ P_good` has at most `4 * D_star`
     `G`-non-neighbors in all of `P_star` (and hence in **every** subset `U ⊆ P_good`).
   * Runs dual `Gᶜ`-BFS directly on `U_co := P_good` under `512 * D_star ≤ W.card`, proving
     `(bfsLayer Gᶜ U_co {r_star} 1).card ≤ 4 * D_star`,
     `(bfsLayer Gᶜ U_co {r_star} 2).card ≤ 16 * D_star ^ 2`, and the quadratic co-layer lock
     `3 * W.card < 256 * D_star ^ 2` whenever `3 * U_co.card < 4 * (bfsLayer Gᶜ U_co {r_star} 2).card`.
2. **Midpoint Complete-Pair Peeling Inside Single Co-Layer `L_2^{Gᶜ}(r_star)`**
   (`coBfs_layerTwo_midpoint_completeSplit`):
   * Exploits the cover `L_2^{Gᶜ}(r_star) = ⋃_{y ∈ L_1^{Gᶜ}(r_star)} M_{L_2}(y)` where every trace
     `M_{L_2}(y)` has size `≤ 4 * D_star ≤ |W| / 128 < |L_2^{Gᶜ}(r_star)| / 24` to accumulate
     `Y_left ⊆ bfsLayer Gᶜ U_co {r_star} 1` up to the exact midpoint threshold
     `L_2.card ≤ 2 * U_left.card`, producing `U_right := L_2 \ U_left ⊆ L_2` with
     `W.card < 12 * U_right.card`, **`3 * W.card < 128 * D_star * Y_left.card`** (`12 ≤ Y_left.card`),
     **`IsCompletePair G Y_left U_right`**, and
     **`subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U_co`** (upgrading the
     single-root `1 + ω(L_2) ≤ ω(W)` bound to a growing-prefix `ω(Y_left) + ω(U_right) ≤ ω(W)`
     complete split!).
3. **Universal Active-Node Sublinear Co-Degree Lock & Master Midpoint-Split Closure + `Fin 21` Witness**
   (`activeNode_cliqueClosure_or_highDstar_and_peelingBounds`,
   `coBfs_layerTwo_midpoint_completeSplit_of_stepBound`,
   `hasErdosHajnalProperty_cycleGraph_six_of_midpointCoL2_and_turanSliver_closure`,
   `coLayerTwo_midpoint_completeSplit_witness`):
   * Combines `W.card ≤ 2 * (D_star + 1) * subCliqueNum H W` with `5 * c ≤ E` (`32 ≤ K₀`) to prove
     that **every** active node not yet closed by `(W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ)` obeys
     `(W.card : ℝ) ^ (1 - c) < 4 * (D_star : ℝ)`, `W.card ^ 3 < 256 * D_star ^ 4`,
     `64 * a ^ 2 * W.card < D_star ^ 2`, and `4096 * a ^ 2 < D_star` across **both** regimes!
   * Integrates `P_good`, `3 * W.card < 256 * D_star ^ 2`, `(1 / K₀)`-pure-pair upper bounds
     `K₀ * (iteratedBall Hᶜ U_co {r_star} 1).card < W.card` and `K₀ * Y_left.card < W.card`, and
     `(15 / 16)`-drop closure on `U_right` into the master closure for
     `HasErdosHajnalProperty (cycleGraph 6)`, and certifies midpoint complete-pair peeling on a
     `21`-vertex `InducedFree (cycleGraph 6)` co-bipartite witness.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Pointwise `4 * D_star`-Bounded Co-Degree Quarter-Core & Quadratic Co-Layer Lock -/

section ClassicalCoGoodCoreSection

open Classical

/-- **One-Shot Markov `4 * D_star`-Bounded Co-Degree Quarter-Core Inside `P_star`**:
Given `1 ≤ W.card`, `1 ≤ D_star`, `P_star ⊆ W`, `W.card ≤ 2 * P_star.card`, and
`∑ u ∈ P_star, nondeg_{P_star}(u) ≤ 2 * D_star * P_star.card`, the low-non-degree subset
`P_good := P_star.filter (fun u => nondeg_{P_star}(u) ≤ 4 * D_star)` satisfies
`P_star.card < 2 * P_good.card`, `W.card < 4 * P_good.card`, and
`∀ U ⊆ P_good, ∀ u ∈ U, (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star`. -/
theorem exists_fourDstar_boundedCoDeg_quarterCore
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W P_star : Finset V} {D_star : ℕ}
    (hW_pos : 1 ≤ W.card) (_hD_pos : 1 ≤ D_star)
    (_hPW : P_star ⊆ W) (hP_half : W.card ≤ 2 * P_star.card)
    (hEnon_P :
      (∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ≤
        2 * D_star * P_star.card) :
    ∃ P_good ⊆ P_star,
      P_star.card < 2 * P_good.card ∧
      W.card < 4 * P_good.card ∧
      (∀ u ∈ P_good, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star) ∧
      (∀ U ⊆ P_good, ∀ u ∈ U,
        (U.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star) := by
  let degP : V → ℕ := fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card
  let P_good := P_star.filter (fun u => degP u ≤ 4 * D_star)
  let P_bad := P_star.filter (fun u => ¬ (degP u ≤ 4 * D_star))
  have hP_pos : 1 ≤ P_star.card := by omega
  have hpart : P_good.card + P_bad.card = P_star.card :=
    Finset.card_filter_add_card_filter_not (s := P_star) (fun u => degP u ≤ 4 * D_star)
  have hbad_sum : (4 * D_star + 1) * P_bad.card ≤ 2 * D_star * P_star.card := by
    calc (4 * D_star + 1) * P_bad.card
        = ∑ _u ∈ P_bad, (4 * D_star + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ P_bad, degP u := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have hnot := (Finset.mem_filter.mp hu).2
            omega
      _ ≤ ∑ u ∈ P_star, degP u :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ P_star)
      _ ≤ 2 * D_star * P_star.card := hEnon_P
  have hbad_lt_good : P_bad.card < P_good.card := by
    by_contra hge
    have hgood_le : P_good.card ≤ P_bad.card := not_lt.mp hge
    have hbad_pos : 1 ≤ P_bad.card := by omega
    have h1 : (4 * D_star + 1) * P_bad.card ≤ 2 * D_star * (2 * P_bad.card) :=
      hbad_sum.trans (Nat.mul_le_mul_left (2 * D_star) (by omega))
    have h2 : 4 * D_star * P_bad.card + P_bad.card ≤ 4 * D_star * P_bad.card := by
      calc 4 * D_star * P_bad.card + P_bad.card
          = (4 * D_star + 1) * P_bad.card := by ring
        _ ≤ 2 * D_star * (2 * P_bad.card) := h1
        _ = 4 * D_star * P_bad.card := by ring
    omega
  have hP_sub : P_good ⊆ P_star := Finset.filter_subset _ P_star
  refine ⟨P_good, hP_sub, by omega, by omega,
    fun u hu => (Finset.mem_filter.mp hu).2, fun U hUP u huU => ?_⟩
  have hU_P : U ⊆ P_star := hUP.trans hP_sub
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hU_P)).trans
    ((Finset.mem_filter.mp (hUP huU)).2)

/-- **Dual `Gᶜ`-BFS on `P_good` Under `512 * D_star ≤ W.card` with `≤ 4 * D_star` Co-Layer-`1` and
`≤ 16 * D_star ^ 2` Co-Layer-`2` Bounds**:
Upgrades `coSparse_completePair_or_dualBfs_cliqueDomination`: under `64 ≤ W.card`, `1 ≤ D_star`,
`P_star ⊆ W`, `W.card ≤ 2 * P_star.card`, `E_non(P_star) ≤ 2 * D_star * P_star.card`, and
`512 * D_star ≤ W.card`, **either**:
1. `P_star` contains a `(1 / 32)`-linear complete pure pair `(A, B)` (`W.card ≤ 32 * A.card`,
   `W.card ≤ 32 * B.card`, `IsCompletePair G A B`), **or**
2. `P_good` (`W.card < 4 * U_co.card`, `∀ u ∈ U_co, nondeg_{U_co}(u) ≤ 4 * D_star`) admits giant
   `Gᶜ`-component `C_co`, `G`-clique `2`-packing `P_clq` with heavy root `r_star ∈ P_clq` satisfying
   `(bfsLayer Gᶜ U_co {r_star} 1).card ≤ 4 * D_star` and
   `(bfsLayer Gᶜ U_co {r_star} 2).card ≤ 16 * D_star ^ 2`. -/
theorem coGood_dualBfs_completePair_or_boundedCoLayers
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W P_star : Finset V} {D_star : ℕ}
    (hW64 : 64 ≤ W.card) (hD_pos : 1 ≤ D_star)
    (hPW : P_star ⊆ W) (hP_half : W.card ≤ 2 * P_star.card)
    (hEnon_P :
      (∑ u ∈ P_star, (P_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ≤
        2 * D_star * P_star.card)
    (h512 : 512 * D_star ≤ W.card) :
    (∃ A B : Finset V, A ⊆ P_star ∧ B ⊆ P_star ∧
      W.card ≤ 32 * A.card ∧ W.card ≤ 32 * B.card ∧ IsCompletePair G A B) ∨
    (∃ (U_co C_co P_clq : Finset V) (r_star : V),
      C_co ⊆ U_co ∧ U_co ⊆ P_star ∧
      W.card < 4 * U_co.card ∧ 7 * U_co.card < 8 * C_co.card ∧
      (∀ u ∈ U_co, (U_co.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star) ∧
      (∀ u ∈ U_co, 32 * (U_co.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card < U_co.card) ∧
      IsCompletePair G C_co (U_co \ C_co) ∧
      P_clq ⊆ C_co ∧ r_star ∈ P_clq ∧
      1 ≤ P_clq.card ∧ P_clq.card ≤ subCliqueNum G W ∧
      G.IsClique (P_clq : Set V) ∧
      ((P_clq : Set V).PairwiseDisjoint (fun u => iteratedBall Gᶜ U_co {u} 1)) ∧
      C_co ⊆ P_clq.biUnion (fun u => iteratedBall Gᶜ U_co {u} 2) ∧
      C_co.card ≤ subCliqueNum G W * (iteratedBall Gᶜ U_co {r_star} 2).card ∧
      (bfsLayer Gᶜ U_co {r_star} 1).card ≤ 4 * D_star ∧
      (bfsLayer Gᶜ U_co {r_star} 2).card ≤ 16 * D_star ^ 2) := by
  obtain ⟨U_co, hU_P, _, hW_lt_4U, _, hU_sub_bound⟩ :=
    exists_fourDstar_boundedCoDeg_quarterCore G (by omega) hD_pos hPW hP_half hEnon_P
  have hU_4D : ∀ u ∈ U_co, (U_co.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star :=
    hU_sub_bound U_co (Finset.Subset.refl U_co)
  have hU_32 : ∀ u ∈ U_co,
      32 * (U_co.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card < U_co.card := by
    intro u hu
    have hle := hU_4D u hu
    omega
  have hU_ge16 : 16 ≤ U_co.card := by omega
  by_cases hex_anti : ∃ A B : Finset V, A ⊆ U_co ∧ B ⊆ U_co ∧
      U_co.card ≤ 8 * A.card ∧ U_co.card ≤ 8 * B.card ∧ IsAnticompletePair Gᶜ A B
  · left
    obtain ⟨A, B, hAU, hBU, hA8, hB8, hanti⟩ := hex_anti
    exact ⟨A, B, hAU.trans hU_P, hBU.trans hU_P, by omega, by omega,
      (isAnticompletePair_compl_iff G A B).mp hanti⟩
  · rcases anticompletePair_or_giantComponent Gᶜ (U := U_co) (by omega) with hanti1 |
      ⟨C_co, hC_U, h7_8, hC_anti_co, _⟩
    · exact (hex_anti hanti1).elim
    · right
      have hC_comp : IsCompletePair G C_co (U_co \ C_co) :=
        (isAnticompletePair_compl_iff G C_co (U_co \ C_co)).mp hC_anti_co
      have hC_ne : C_co.Nonempty := Finset.card_pos.mp (by omega)
      have h_ind_co : subIndepNum Gᶜ U_co ≤ subCliqueNum G W := by
        rw [subIndepNum_compl]
        exact subCliqueNum_mono (hU_P.trans hPW)
      obtain ⟨P_clq, r_star, hP_C, hr_P, hP_ge1, hP_le_cl, hP_ind_co, _,
        hP_disj1, _, hC_cov2, _, hC_le_cl⟩ :=
        exists_radiusTwo_dominating_indepSet_and_heavy_twoBall Gᶜ hC_U hC_ne h_ind_co
      have hP_clq : G.IsClique (P_clq : Set V) := by
        intro x hx y hy hxy
        by_contra hnot
        exact hP_ind_co hx hy hxy ⟨hxy, hnot⟩
      have hr_U : r_star ∈ U_co := hC_U (hP_C hr_P)
      obtain ⟨_, _, hL1_nonedge, hL2_cov⟩ := coBfs_layerTwo_subset_neighbors_and_cliqueStep G hr_U
      have hL1_sub_M : bfsLayer Gᶜ U_co {r_star} 1 ⊆
          U_co.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w) :=
        fun y hy => Finset.mem_filter.mpr ⟨bfsLayer_subset Gᶜ U_co {r_star} 1 hy, hL1_nonedge y hy⟩
      have hL1_le : (bfsLayer Gᶜ U_co {r_star} 1).card ≤ 4 * D_star :=
        (Finset.card_le_card hL1_sub_M).trans (hU_4D r_star hr_U)
      have hL2_le : (bfsLayer Gᶜ U_co {r_star} 2).card ≤ 16 * D_star ^ 2 := by
        calc (bfsLayer Gᶜ U_co {r_star} 2).card
            ≤ ((bfsLayer Gᶜ U_co {r_star} 1).biUnion
                (fun y => (bfsLayer Gᶜ U_co {r_star} 2).filter
                  (fun z => y ≠ z ∧ ¬ G.Adj y z))).card :=
              Finset.card_le_card hL2_cov
          _ ≤ ∑ y ∈ bfsLayer Gᶜ U_co {r_star} 1,
                ((bfsLayer Gᶜ U_co {r_star} 2).filter (fun z => y ≠ z ∧ ¬ G.Adj y z)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ bfsLayer Gᶜ U_co {r_star} 1, (4 * D_star) := by
              refine Finset.sum_le_sum (fun y hy => ?_)
              have hyU : y ∈ U_co := bfsLayer_subset Gᶜ U_co {r_star} 1 hy
              have hsub_y : (bfsLayer Gᶜ U_co {r_star} 2).filter (fun z => y ≠ z ∧ ¬ G.Adj y z) ⊆
                  U_co.filter (fun z => y ≠ z ∧ ¬ G.Adj y z) :=
                Finset.filter_subset_filter _ (bfsLayer_subset Gᶜ U_co {r_star} 2)
              exact (Finset.card_le_card hsub_y).trans (hU_4D y hyU)
          _ = (bfsLayer Gᶜ U_co {r_star} 1).card * (4 * D_star) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (4 * D_star) * (4 * D_star) := Nat.mul_le_mul_right (4 * D_star) hL1_le
          _ = 16 * D_star ^ 2 := by ring
      exact ⟨U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_4D, hU_32, hC_comp,
        hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl, hL1_le, hL2_le⟩

/-! ## Part 2: Midpoint Complete-Pair Peeling Inside Single Co-Layer `L_2^{Gᶜ}(r_star)` -/

/-- **Midpoint Complete-Pair Peeling of Single Co-Layer `L_2^{Gᶜ}(r_star)`**:
Suppose `r_star ∈ U_co ⊆ W` (`1 ≤ W.card`, `1 ≤ D_star`, `512 * D_star ≤ W.card`,
`W.card < 4 * U_co.card`), `∀ u ∈ U_co, nondeg_{U_co}(u) ≤ 4 * D_star`, and
`3 * U_co.card < 4 * (bfsLayer Gᶜ U_co {r_star} 2).card`. Then:
1. **Quadratic Co-Layer-`2` Lock**: `3 * W.card < 256 * D_star ^ 2`, and
2. **Midpoint Complete Split `(Y_left, U_left, U_right)`**: there exist
   `Y_left ⊆ bfsLayer Gᶜ U_co {r_star} 1` and a partition `U_left ∪ U_right = bfsLayer Gᶜ U_co {r_star} 2`
   (`Disjoint U_left U_right`) such that:
   * `3 * W.card < 32 * U_left.card` and **`W.card < 12 * U_right.card`** (`U_right.Nonempty`),
   * **`3 * W.card < 128 * D_star * Y_left.card`** (`12 ≤ Y_left.card`),
   * **`IsCompletePair G Y_left U_right`**, and
   * **`subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U_co`**. -/
theorem coBfs_layerTwo_midpoint_completeSplit
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_co : Finset V} {r_star : V} {D_star : ℕ}
    (_hW_pos : 1 ≤ W.card) (_hD_pos : 1 ≤ D_star)
    (h512 : 512 * D_star ≤ W.card)
    (hW_lt_4U : W.card < 4 * U_co.card)
    (hr_U : r_star ∈ U_co)
    (hU_4D : ∀ u ∈ U_co, (U_co.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star)
    (h3_4_L2 : 3 * U_co.card < 4 * (bfsLayer Gᶜ U_co {r_star} 2).card) :
    3 * W.card < 256 * D_star ^ 2 ∧
    ∃ (Y_left U_left U_right : Finset V),
      Y_left ⊆ bfsLayer Gᶜ U_co {r_star} 1 ∧
      U_left ⊆ bfsLayer Gᶜ U_co {r_star} 2 ∧
      U_right ⊆ bfsLayer Gᶜ U_co {r_star} 2 ∧
      Disjoint U_left U_right ∧
      U_left ∪ U_right = bfsLayer Gᶜ U_co {r_star} 2 ∧
      3 * W.card < 32 * U_left.card ∧
      W.card < 12 * U_right.card ∧
      3 * W.card < 128 * D_star * Y_left.card ∧
      12 ≤ Y_left.card ∧
      IsCompletePair G Y_left U_right ∧
      subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U_co := by
  set L₁ := bfsLayer Gᶜ U_co {r_star} 1
  set L₂ := bfsLayer Gᶜ U_co {r_star} 2
  let M₂ : V → Finset V := fun y => L₂.filter (fun z => y ≠ z ∧ ¬ G.Adj y z)
  obtain ⟨_, _, hL1_nonedge, hL2_cov⟩ := coBfs_layerTwo_subset_neighbors_and_cliqueStep G hr_U
  have hM₂_le : ∀ y ∈ L₁, (M₂ y).card ≤ 4 * D_star := by
    intro y hy
    have hyU : y ∈ U_co := bfsLayer_subset Gᶜ U_co {r_star} 1 hy
    have hsub : M₂ y ⊆ U_co.filter (fun z => y ≠ z ∧ ¬ G.Adj y z) :=
      Finset.filter_subset_filter _ (bfsLayer_subset Gᶜ U_co {r_star} 2)
    exact (Finset.card_le_card hsub).trans (hU_4D y hyU)
  have hL1_le : L₁.card ≤ 4 * D_star := by
    have hsub : L₁ ⊆ U_co.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w) :=
      fun y hy => Finset.mem_filter.mpr ⟨bfsLayer_subset Gᶜ U_co {r_star} 1 hy, hL1_nonedge y hy⟩
    exact (Finset.card_le_card hsub).trans (hU_4D r_star hr_U)
  have hL2_le_16D2 : L₂.card ≤ 16 * D_star ^ 2 := by
    calc L₂.card ≤ (L₁.biUnion M₂).card := Finset.card_le_card hL2_cov
      _ ≤ ∑ y ∈ L₁, (M₂ y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ L₁, (4 * D_star) := Finset.sum_le_sum (fun y hy => hM₂_le y hy)
      _ = L₁.card * (4 * D_star) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * D_star) * (4 * D_star) := Nat.mul_le_mul_right (4 * D_star) hL1_le
      _ = 16 * D_star ^ 2 := by ring
  have h3W_16L2 : 3 * W.card < 16 * L₂.card := by omega
  have hquad : 3 * W.card < 256 * D_star ^ 2 := by omega
  -- For every `Y ⊆ L₁`, `Y` is `G`-complete to `L₂ \ (Y.biUnion M₂)`!
  have hcomp_sdiff : ∀ Y ⊆ L₁, IsCompletePair G Y (L₂ \ Y.biUnion M₂) := by
    intro Y hYL₁
    refine ⟨Finset.disjoint_left.mpr (fun x hxY hxR => ?_), fun y hyY z hzR => ?_⟩
    · have hxB1 : x ∈ iteratedBall Gᶜ U_co {r_star} 1 :=
        bfsLayer_subset_iteratedBall Gᶜ U_co {r_star} 1 (hYL₁ hxY)
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2 hxB1
    · obtain ⟨hzL₂, hz_notU⟩ := Finset.mem_sdiff.mp hzR
      have hyz_ne : y ≠ z := by
        intro heq
        subst heq
        exact (Finset.mem_sdiff.mp hzL₂).2
          (bfsLayer_subset_iteratedBall Gᶜ U_co {r_star} 1 (hYL₁ hyY))
      by_contra hnot_adj
      exact hz_notU (Finset.mem_biUnion.mpr
        ⟨y, hyY, Finset.mem_filter.mpr ⟨hzL₂, hyz_ne, hnot_adj⟩⟩)
  -- Fuel recursion accumulating `Y_acc ⊆ L₁` while `2 * (Y_acc.biUnion M₂).card < L₂.card`
  have hpeel : ∀ (fuel : ℕ) (Y_acc : Finset V),
      Y_acc ⊆ L₁ →
      2 * (Y_acc.biUnion M₂).card < L₂.card →
      (L₁ \ Y_acc).card ≤ fuel →
      ∃ Y_left ⊆ L₁,
        L₂.card ≤ 2 * (Y_left.biUnion M₂).card ∧
        2 * (Y_left.biUnion M₂).card < L₂.card + 8 * D_star := by
    intro fuel
    induction fuel with
    | zero =>
      intro Y_acc hYL₁ h2U_lt hfuel0
      exfalso
      have hrem_emp : L₁ \ Y_acc = ∅ := Finset.card_eq_zero.mp (by omega)
      have hL₁_sub_Y : L₁ ⊆ Y_acc := Finset.sdiff_eq_empty_iff_subset.mp hrem_emp
      have hL₂_sub : L₂ ⊆ Y_acc.biUnion M₂ :=
        hL2_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left M₂ hL₁_sub_Y)
      have hle := Finset.card_le_card hL₂_sub
      omega
    | succ fuel ih =>
      intro Y_acc hYL₁ h2U_lt hfuel
      by_cases hrem_ne : (L₁ \ Y_acc).Nonempty
      · obtain ⟨y_next, hy_rem⟩ := hrem_ne
        obtain ⟨hy_L₁, hy_notY⟩ := Finset.mem_sdiff.mp hy_rem
        let Y' := insert y_next Y_acc
        have hY'_L₁ : Y' ⊆ L₁ := Finset.insert_subset_iff.mpr ⟨hy_L₁, hYL₁⟩
        have hbi_eq : Y'.biUnion M₂ = M₂ y_next ∪ Y_acc.biUnion M₂ := Finset.biUnion_insert
        by_cases hcross : L₂.card ≤ 2 * (Y'.biUnion M₂).card
        · refine ⟨Y', hY'_L₁, hcross, ?_⟩
          have hcard_le : (Y'.biUnion M₂).card ≤ (M₂ y_next).card + (Y_acc.biUnion M₂).card := by
            rw [hbi_eq]; exact Finset.card_union_le _ _
          have hMy_le : (M₂ y_next).card ≤ 4 * D_star := hM₂_le y_next hy_L₁
          omega
        · have h2U'_lt : 2 * (Y'.biUnion M₂).card < L₂.card := not_le.mp hcross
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
        have hL₂_sub : L₂ ⊆ Y_acc.biUnion M₂ :=
          hL2_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left M₂ hL₁_sub_Y)
        have hle := Finset.card_le_card hL₂_sub
        omega
  have hL₂_pos : 0 < 2 → 2 * ((∅ : Finset V).biUnion M₂).card < L₂.card := fun _ => by
    simp only [Finset.biUnion_empty, Finset.card_empty, mul_zero]; omega
  obtain ⟨Y_left, hYL₁, hL₂_le_2U, h2U_lt_8D⟩ :=
    hpeel L₁.card ∅ (Finset.empty_subset L₁) (hL₂_pos (by decide)) (by simp)
  let U_left := Y_left.biUnion M₂
  let U_right := L₂ \ U_left
  have hUl_L₂ : U_left ⊆ L₂ := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ L₂)
  have hUr_L₂ : U_right ⊆ L₂ := Finset.sdiff_subset
  have hdisj_lr : Disjoint U_left U_right := disjoint_sdiff_self_right
  have hunion_lr : U_left ∪ U_right = L₂ := Finset.union_sdiff_of_subset hUl_L₂
  have hcard_lr : U_left.card + U_right.card = L₂.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hUl_L₂]
  have hUl_le_YD : U_left.card ≤ Y_left.card * (4 * D_star) := by
    calc U_left.card ≤ ∑ y ∈ Y_left, (M₂ y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Y_left, (4 * D_star) := Finset.sum_le_sum (fun y hy => hM₂_le y (hYL₁ hy))
      _ = Y_left.card * (4 * D_star) := by rw [Finset.sum_const, smul_eq_mul]
  have h3W_32Ul : 3 * W.card < 32 * U_left.card := by
    change L₂.card ≤ 2 * U_left.card at hL₂_le_2U
    omega
  have hW_12Ur : W.card < 12 * U_right.card := by
    change 2 * U_left.card < L₂.card + 8 * D_star at h2U_lt_8D
    omega
  have h3W_128DY : 3 * W.card < 128 * D_star * Y_left.card := by
    calc 3 * W.card < 32 * U_left.card := h3W_32Ul
      _ ≤ 32 * (Y_left.card * (4 * D_star)) := Nat.mul_le_mul_left 32 hUl_le_YD
      _ = 128 * D_star * Y_left.card := by ring
  have h12_Y : 12 ≤ Y_left.card := by
    have h1 : 12 * (128 * D_star) ≤ 3 * W.card := by omega
    have h2 : 12 * (128 * D_star) < Y_left.card * (128 * D_star) := by linarith
    exact (Nat.lt_of_mul_lt_mul_right h2).le
  have hcomp_YU : IsCompletePair G Y_left U_right := hcomp_sdiff Y_left hYL₁
  have hcl_sum : subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U_co :=
    subCliqueNum_add_le_of_isCompletePair G
      (hYL₁.trans (bfsLayer_subset Gᶜ U_co {r_star} 1))
      (hUr_L₂.trans (bfsLayer_subset Gᶜ U_co {r_star} 2)) hcomp_YU
  exact ⟨hquad, Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj_lr, hunion_lr,
    h3W_32Ul, hW_12Ur, h3W_128DY, h12_Y, hcomp_YU, hcl_sum⟩

end ClassicalCoGoodCoreSection


/-! ## Part 3: Universal Active-Node Sublinear Co-Degree Lock, Master Midpoint-Split Closure & `Fin 21` Witness -/

section ClassicalMidpointMasterSection

open Classical

/-- **Scale-Free Midpoint Complete-Pair Peeling of `L_2^{Gᶜ}(r_star)` Under Any Co-Degree Bound `Δ`**:
For any `r_star ∈ U_co` and `1 ≤ Δ` with `∀ u ∈ U_co, nondeg_{U_co}(u) ≤ Δ` and
`2 * Δ < (bfsLayer Gᶜ U_co {r_star} 2).card`, greedy accumulation of `Y_left ⊆ bfsLayer Gᶜ U_co {r_star} 1`
up to the midpoint threshold `(bfsLayer Gᶜ U_co {r_star} 2).card ≤ 2 * U_left.card` yields a
partition `U_left ∪ U_right = bfsLayer Gᶜ U_co {r_star} 2` (`Disjoint U_left U_right`) with
`U_right.Nonempty`, `(bfsLayer Gᶜ U_co {r_star} 2).card < 2 * U_right.card + 2 * Δ`,
`(bfsLayer Gᶜ U_co {r_star} 2).card ≤ 2 * Δ * Y_left.card`, `IsCompletePair G Y_left U_right`, and
`subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U_co`. -/
theorem coBfs_layerTwo_midpoint_completeSplit_of_stepBound
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U_co : Finset V} {r_star : V} {Δ : ℕ}
    (_hΔ_pos : 1 ≤ Δ)
    (hr_U : r_star ∈ U_co)
    (hU_Δ : ∀ u ∈ U_co, (U_co.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ Δ)
    (h2Δ_L2 : 2 * Δ < (bfsLayer Gᶜ U_co {r_star} 2).card) :
    ∃ (Y_left U_left U_right : Finset V),
      Y_left ⊆ bfsLayer Gᶜ U_co {r_star} 1 ∧
      U_left ⊆ bfsLayer Gᶜ U_co {r_star} 2 ∧
      U_right ⊆ bfsLayer Gᶜ U_co {r_star} 2 ∧
      Disjoint U_left U_right ∧
      U_left ∪ U_right = bfsLayer Gᶜ U_co {r_star} 2 ∧
      (bfsLayer Gᶜ U_co {r_star} 2).card ≤ 2 * U_left.card ∧
      (bfsLayer Gᶜ U_co {r_star} 2).card < 2 * U_right.card + 2 * Δ ∧
      U_right.Nonempty ∧
      (bfsLayer Gᶜ U_co {r_star} 2).card ≤ 2 * Δ * Y_left.card ∧
      IsCompletePair G Y_left U_right ∧
      subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U_co := by
  set L₁ := bfsLayer Gᶜ U_co {r_star} 1
  set L₂ := bfsLayer Gᶜ U_co {r_star} 2
  let M₂ : V → Finset V := fun y => L₂.filter (fun z => y ≠ z ∧ ¬ G.Adj y z)
  obtain ⟨_, _, _, hL2_cov⟩ := coBfs_layerTwo_subset_neighbors_and_cliqueStep G hr_U
  have hM₂_le : ∀ y ∈ L₁, (M₂ y).card ≤ Δ := by
    intro y hy
    have hyU : y ∈ U_co := bfsLayer_subset Gᶜ U_co {r_star} 1 hy
    have hsub : M₂ y ⊆ U_co.filter (fun z => y ≠ z ∧ ¬ G.Adj y z) :=
      Finset.filter_subset_filter _ (bfsLayer_subset Gᶜ U_co {r_star} 2)
    exact (Finset.card_le_card hsub).trans (hU_Δ y hyU)
  have hcomp_sdiff : ∀ Y ⊆ L₁, IsCompletePair G Y (L₂ \ Y.biUnion M₂) := by
    intro Y hYL₁
    refine ⟨Finset.disjoint_left.mpr (fun x hxY hxR => ?_), fun y hyY z hzR => ?_⟩
    · have hxB1 : x ∈ iteratedBall Gᶜ U_co {r_star} 1 :=
        bfsLayer_subset_iteratedBall Gᶜ U_co {r_star} 1 (hYL₁ hxY)
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2 hxB1
    · obtain ⟨hzL₂, hz_notU⟩ := Finset.mem_sdiff.mp hzR
      have hyz_ne : y ≠ z := by
        intro heq
        subst heq
        exact (Finset.mem_sdiff.mp hzL₂).2
          (bfsLayer_subset_iteratedBall Gᶜ U_co {r_star} 1 (hYL₁ hyY))
      by_contra hnot_adj
      exact hz_notU (Finset.mem_biUnion.mpr
        ⟨y, hyY, Finset.mem_filter.mpr ⟨hzL₂, hyz_ne, hnot_adj⟩⟩)
  have hpeel : ∀ (fuel : ℕ) (Y_acc : Finset V),
      Y_acc ⊆ L₁ →
      2 * (Y_acc.biUnion M₂).card < L₂.card →
      (L₁ \ Y_acc).card ≤ fuel →
      ∃ Y_left ⊆ L₁,
        L₂.card ≤ 2 * (Y_left.biUnion M₂).card ∧
        2 * (Y_left.biUnion M₂).card < L₂.card + 2 * Δ := by
    intro fuel
    induction fuel with
    | zero =>
      intro Y_acc _ h2U_lt hfuel0
      exfalso
      have hrem_emp : L₁ \ Y_acc = ∅ := Finset.card_eq_zero.mp (by omega)
      have hL₁_sub_Y : L₁ ⊆ Y_acc := Finset.sdiff_eq_empty_iff_subset.mp hrem_emp
      have hL₂_sub : L₂ ⊆ Y_acc.biUnion M₂ :=
        hL2_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left M₂ hL₁_sub_Y)
      have hle := Finset.card_le_card hL₂_sub
      omega
    | succ fuel ih =>
      intro Y_acc hYL₁ h2U_lt hfuel
      by_cases hrem_ne : (L₁ \ Y_acc).Nonempty
      · obtain ⟨y_next, hy_rem⟩ := hrem_ne
        obtain ⟨hy_L₁, _⟩ := Finset.mem_sdiff.mp hy_rem
        let Y' := insert y_next Y_acc
        have hY'_L₁ : Y' ⊆ L₁ := Finset.insert_subset_iff.mpr ⟨hy_L₁, hYL₁⟩
        have hbi_eq : Y'.biUnion M₂ = M₂ y_next ∪ Y_acc.biUnion M₂ := Finset.biUnion_insert
        by_cases hcross : L₂.card ≤ 2 * (Y'.biUnion M₂).card
        · refine ⟨Y', hY'_L₁, hcross, ?_⟩
          have hcard_le : (Y'.biUnion M₂).card ≤ (M₂ y_next).card + (Y_acc.biUnion M₂).card := by
            rw [hbi_eq]; exact Finset.card_union_le _ _
          have hMy_le : (M₂ y_next).card ≤ Δ := hM₂_le y_next hy_L₁
          omega
        · have h2U'_lt : 2 * (Y'.biUnion M₂).card < L₂.card := not_le.mp hcross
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
        have hL₂_sub : L₂ ⊆ Y_acc.biUnion M₂ :=
          hL2_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left M₂ hL₁_sub_Y)
        have hle := Finset.card_le_card hL₂_sub
        omega
  have h0_lt : 2 * ((∅ : Finset V).biUnion M₂).card < L₂.card := by
    simp only [Finset.biUnion_empty, Finset.card_empty, mul_zero]; omega
  obtain ⟨Y_left, hYL₁, hL₂_le_2U, h2U_lt⟩ :=
    hpeel L₁.card ∅ (Finset.empty_subset L₁) h0_lt (by simp)
  let U_left := Y_left.biUnion M₂
  let U_right := L₂ \ U_left
  have hUl_L₂ : U_left ⊆ L₂ := Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ L₂)
  have hUr_L₂ : U_right ⊆ L₂ := Finset.sdiff_subset
  have hcard_lr : U_left.card + U_right.card = L₂.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hUl_L₂]
  have hUl_le : U_left.card ≤ Y_left.card * Δ := by
    calc U_left.card ≤ ∑ y ∈ Y_left, (M₂ y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Y_left, Δ := Finset.sum_le_sum (fun y hy => hM₂_le y (hYL₁ hy))
      _ = Y_left.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
  change L₂.card ≤ 2 * U_left.card at hL₂_le_2U
  change 2 * U_left.card < L₂.card + 2 * Δ at h2U_lt
  have hUr_bound : L₂.card < 2 * U_right.card + 2 * Δ := by omega
  have hUr_ne : U_right.Nonempty := Finset.card_pos.mp (by omega)
  have hY_bound : L₂.card ≤ 2 * Δ * Y_left.card := by
    calc L₂.card ≤ 2 * U_left.card := hL₂_le_2U
      _ ≤ 2 * (Y_left.card * Δ) := Nat.mul_le_mul_left 2 hUl_le
      _ = 2 * Δ * Y_left.card := by ring
  have hcomp_YU : IsCompletePair G Y_left U_right := hcomp_sdiff Y_left hYL₁
  have hcl_sum : subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G U_co :=
    subCliqueNum_add_le_of_isCompletePair G
      (hYL₁.trans (bfsLayer_subset Gᶜ U_co {r_star} 1))
      (hUr_L₂.trans (bfsLayer_subset Gᶜ U_co {r_star} 2)) hcomp_YU
  exact ⟨Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset hUl_L₂, hL₂_le_2U, hUr_bound, hUr_ne, hY_bound,
    hcomp_YU, hcl_sum⟩

/-- **Universal Active-Node Sublinear Co-Degree Lock & Peeling Thresholds**:
Across **every** active node `W` (`32 ≤ K₀`, `2097152 ≤ M₁`, `0 < c ≤ 1 / 4`,
`(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`, `M₁ ≤ W.card`, `256 ≤ a`,
`(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c`, `1 ≤ D_star`,
`W.card ≤ 2 * (D_star + 1) * subCliqueNum G W`) — **independent** of whether
`512 * D_star ≤ W.card` or `W.card < 512 * D_star` — **either**:
1. **Immediate Polynomial Clique Closure**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`, **or**
2. **High Median Non-Degree & Universal Residual-Peeling Bounds**:
   * `(W.card : ℝ) ^ (1 - c) < 4 * (D_star : ℝ)`,
   * `W.card ^ 3 < 256 * D_star ^ 4`,
   * `64 * a ^ 2 * W.card < D_star ^ 2`,
   * `4096 * a ^ 2 < D_star`, and
   * `8 * a < 3 * D_star`. -/
theorem activeNode_cliqueClosure_or_highDstar_and_peelingBounds
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Finset V} {K₀ M₁ a D_star : ℕ} {c E : ℝ}
    (hK₀ : 32 ≤ K₀) (hM₁ : 2097152 ≤ M₁)
    (hc_pos : 0 < c) (hc_le4 : c ≤ 1 / 4)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hW_M₁ : M₁ ≤ W.card) (ha_256 : 256 ≤ a)
    (hW_act : (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c)
    (hD_pos : 1 ≤ D_star)
    (hW_cl : W.card ≤ 2 * (D_star + 1) * subCliqueNum G W) :
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
    ((W.card : ℝ) ^ (1 - c) < 4 * (D_star : ℝ) ∧
     W.card ^ 3 < 256 * D_star ^ 4 ∧
     64 * a ^ 2 * W.card < D_star ^ 2 ∧
     4096 * a ^ 2 < D_star ∧
     8 * a < 3 * D_star) := by
  have hW_2M : 2097152 ≤ W.card := hM₁.trans hW_M₁
  have hW_pos : 1 ≤ W.card := by omega
  have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_pos
  by_cases hD_small : 4 * (D_star : ℝ) ≤ (W.card : ℝ) ^ (1 - c)
  · left
    have hW_4D : W.card ≤ (4 * D_star) * subCliqueNum G W :=
      hW_cl.trans (Nat.mul_le_mul_right _ (by omega))
    have hW_r : (W.card : ℝ) ≤ (4 * (D_star : ℝ)) * (subCliqueNum G W : ℝ) := by
      exact_mod_cast hW_4D
    have h1 : (W.card : ℝ) ≤ (W.card : ℝ) ^ (1 - c) * (subCliqueNum G W : ℝ) :=
      hW_r.trans (mul_le_mul_of_nonneg_right hD_small (Nat.cast_nonneg _))
    have hsplit : (W.card : ℝ) = (W.card : ℝ) ^ (1 - c) * (W.card : ℝ) ^ c := by
      rw [← Real.rpow_add hW_pos_r, sub_add_cancel, Real.rpow_one]
    have hpow_pos : 0 < (W.card : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos hW_pos_r (1 - c)
    have h2 : (W.card : ℝ) ^ (1 - c) * (W.card : ℝ) ^ c ≤
        (W.card : ℝ) ^ (1 - c) * (subCliqueNum G W : ℝ) := by
      calc (W.card : ℝ) ^ (1 - c) * (W.card : ℝ) ^ c
          = (W.card : ℝ) := hsplit.symm
        _ ≤ (W.card : ℝ) ^ (1 - c) * (subCliqueNum G W : ℝ) := h1
    exact le_of_mul_le_mul_left h2 hpow_pos
  · right
    have hD_large : (W.card : ℝ) ^ (1 - c) < 4 * (D_star : ℝ) := not_le.mp hD_small
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h5c_le_E : 5 * c ≤ E := by
      have h32_le_K₀ : (32 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
      have hlog32 : 5 * Real.log 2 ≤ Real.log (K₀ : ℝ) := by
        have heq : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
        have h1 : Real.log 32 = 5 * Real.log 2 := by rw [heq, Real.log_pow]; norm_num
        rw [← h1]; exact Real.log_le_log (by norm_num) h32_le_K₀
      calc 5 * c = (c * (5 * Real.log 2)) / Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog32 hc_pos.le) hlog2_pos.le
        _ ≤ E := hE_pure
    have ha_ge1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
    have ha_rpow_le : (a : ℝ) ^ (5 * c) ≤ (a : ℝ) ^ E :=
      Real.rpow_le_rpow_of_exponent_le ha_ge1_r h5c_le_E
    have hprod_rpow : ((M₁ * a ^ 5 : ℕ) : ℝ) ^ c < (W.card : ℝ) ^ c := by
      have hcast : ((M₁ * a ^ 5 : ℕ) : ℝ) ^ c = (M₁ : ℝ) ^ c * (a : ℝ) ^ (5 * c) := by
        push_cast
        rw [Real.mul_rpow (Nat.cast_nonneg M₁) (by positivity),
          ← Real.rpow_natCast (a : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg a)]
        ring_nf
      rw [hcast]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha_rpow_le (by positivity)) hW_act
    have hMa5_lt_W : M₁ * a ^ 5 < W.card := by
      have hlt_r : ((M₁ * a ^ 5 : ℕ) : ℝ) < (W.card : ℝ) :=
        (Real.rpow_lt_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc_pos).mp hprod_rpow
      exact_mod_cast hlt_r
    have h34_lt : (W.card : ℝ) ^ (3 / 4 : ℝ) < 4 * (D_star : ℝ) := by
      have hW_ge1_r : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_pos
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hW_ge1_r (by linarith)) hD_large
    have hW3_lt_256D4 : W.card ^ 3 < 256 * D_star ^ 4 := by
      have hpow4 : ((W.card : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (4 * (D_star : ℝ)) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ h34_lt (by positivity) (by decide)
      have hlhs : ((W.card : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = ((W.card ^ 3 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast ((W.card : ℝ) ^ (3 / 4 : ℝ)) 4,
          ← Real.rpow_mul (Nat.cast_nonneg W.card)]
        have hexp : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        push_cast; rfl
      have hrhs : (4 * (D_star : ℝ)) ^ (4 : ℕ) = ((256 * D_star ^ 4 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hlhs, hrhs] at hpow4
      exact_mod_cast hpow4
    have h16384_sq_lt_W : (16384 * a ^ 2) ^ 2 < W.card := by
      have h1 : (16384 * a ^ 2) ^ 2 < (2097152 * 256) * a ^ 4 := by
        have ha4_pos : 1 ≤ a ^ 4 := Nat.one_le_pow 4 a (by omega)
        have hstep : (16384 * a ^ 2) ^ 2 = 268435456 * a ^ 4 := by ring
        rw [hstep]
        omega
      have h2 : (2097152 * 256) * a ^ 4 ≤ M₁ * a ^ 5 := by
        calc (2097152 * 256) * a ^ 4
            ≤ (M₁ * a) * a ^ 4 := Nat.mul_le_mul_right (a ^ 4) (Nat.mul_le_mul hM₁ ha_256)
          _ = M₁ * a ^ 5 := by ring
      exact lt_trans (lt_of_lt_of_le h1 h2) hMa5_lt_W
    have h64_W_lt_D2 : 64 * a ^ 2 * W.card < D_star ^ 2 := by
      have h1024_sq_lt : (1024 * a ^ 2) ^ 2 < W.card :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) 2) h16384_sq_lt_W
      have hW2_pos : 1 ≤ W.card ^ 2 := Nat.one_le_pow 2 W.card hW_pos
      have hsq_lt : (1024 * a ^ 2 * W.card) ^ 2 < (16 * D_star ^ 2) ^ 2 := by
        calc (1024 * a ^ 2 * W.card) ^ 2
            = (1024 * a ^ 2) ^ 2 * W.card ^ 2 := by ring
          _ < W.card * W.card ^ 2 := Nat.mul_lt_mul_of_pos_right h1024_sq_lt hW2_pos
          _ = W.card ^ 3 := by ring
          _ < 256 * D_star ^ 4 := hW3_lt_256D4
          _ = (16 * D_star ^ 2) ^ 2 := by ring
      have hlt16 : 16 * (64 * a ^ 2 * W.card) < 16 * D_star ^ 2 := by
        have hlt_raw : 1024 * a ^ 2 * W.card < 16 * D_star ^ 2 := by nlinarith
        linarith
      exact Nat.lt_of_mul_lt_mul_left hlt16
    have h4096_lt_D : 4096 * a ^ 2 < D_star := by
      have hpow4_lt : ((16384 * a ^ 2) ^ 2) ^ 2 < ((4 * D_star) ^ 2) ^ 2 := by
        calc ((16384 * a ^ 2) ^ 2) ^ 2
            < W.card ^ 2 := Nat.pow_lt_pow_left h16384_sq_lt_W (by decide)
          _ ≤ W.card ^ 3 := Nat.pow_le_pow_right hW_pos (by decide)
          _ < 256 * D_star ^ 4 := hW3_lt_256D4
          _ = ((4 * D_star) ^ 2) ^ 2 := by ring
      have hsq_lt4 : (16384 * a ^ 2) ^ 2 < (4 * D_star) ^ 2 := by nlinarith
      have hlt4 : 4 * (4096 * a ^ 2) < 4 * D_star := by
        have hraw : 16384 * a ^ 2 < 4 * D_star := by nlinarith
        linarith
      exact Nat.lt_of_mul_lt_mul_left hlt4
    have h8a_lt_3D : 8 * a < 3 * D_star := by
      have ha_le_a2 : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
      omega
    exact ⟨hD_large, hW3_lt_256D4, h64_W_lt_D2, h4096_lt_D, h8a_lt_3D⟩

/-- **Master Midpoint-Complete-Split, Universal High-`D_star` Lock & Turán-Sliver Closure for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Upgrades `hasErdosHajnalProperty_cycleGraph_six_of_turanSliver_and_singleLayerFibers_closure`
across every surviving active node `W` (`32 ≤ K₀`, `(4 * 2 ^ 256) ^ 2 ≤ M₁`, `0 < c ≤ 1 / 512`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`, `(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`):
* **Universal Sublinear Co-Degree Lock & Residual-Peeling Bounds Across Both Regimes**:
  every surviving active node `W` obeys `(W.card : ℝ) ^ (1 - c) < 4 * (D_star : ℝ)`,
  `W.card ^ 3 < 256 * D_star ^ 4`, `64 * a ^ 2 * W.card < D_star ^ 2`, and `4096 * a ^ 2 < D_star`
  in addition to the Turán polynomial sliver `W.card < 1024 * r_T ^ 3 * D_star` and
  `(W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c) < 128000 * (D_star : ℝ)`.
* **Regime I (`512 * D_star ≤ W.card`)**: runs dual `Hᶜ`-BFS on the `4 * D_star`-bounded
  quarter-core `U_co ⊆ P_star` (`∀ u ∈ U_co, nondeg_{U_co}(u) ≤ 4 * D_star`,
  `|L_1^{Hᶜ}(r_star)| ≤ 4 * D_star`, `|L_2^{Hᶜ}(r_star)| ≤ 16 * D_star ^ 2`), enforces
  `K₀ * (iteratedBall Hᶜ U_co {r_star} 1).card < W.card` on the outer complete-split branch, and
  splits single-co-layer `L_2^{Hᶜ}(r_star)` (`3 * W.card < 256 * D_star ^ 2`) via midpoint
  complete-pair peeling into `Y_left ⊆ bfsLayer Hᶜ U_co {r_star} 1` and
  `U_left ∪ U_right = bfsLayer Hᶜ U_co {r_star} 2` with `W.card < 12 * U_right.card`,
  `3 * W.card < 128 * D_star * Y_left.card`, `12 ≤ Y_left.card`,
  **`K₀ * Y_left.card < W.card`**, **`IsCompletePair H Y_left U_right`**,
  **`subCliqueNum H Y_left + subCliqueNum H U_right ≤ subCliqueNum H W`**, and
  **`15 * a < 16 * subIndepNum H U_right`** (closing `(15 / 16)`-drops on `U_right` directly!).
* **Regime II (`W.card < 512 * D_star`)**: preserves the `> |W| / 4096` anchored multi-slice
  rebuilding/chain-drop packing on `S_star` together with `(15 / 16)`-persistent single-layer
  `bfsLayer H U' {u₀} 2`, outer split, cross-`2`-ball rebuilding, or `> 1 / 128` dense pivot. -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_midpointCoL2_and_turanSliver_closure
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
              ∃ (U_co C_co P_clq : Finset (Fin m)) (r_star : Fin m),
                C_co ⊆ U_co ∧ U_co ⊆ P_star ∧
                W.card < 4 * U_co.card ∧ 7 * U_co.card < 8 * C_co.card ∧
                (∀ u ∈ U_co, (U_co.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card ≤ 4 * D_star) ∧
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
                (bfsLayer Hᶜ U_co {r_star} 1).card ≤ 4 * D_star ∧
                (bfsLayer Hᶜ U_co {r_star} 2).card ≤ 16 * D_star ^ 2 ∧
                ((W.card < 32 * (U_co \ iteratedBall Hᶜ U_co {r_star} 2).card ∧
                  K₀ * (iteratedBall Hᶜ U_co {r_star} 1).card < W.card ∧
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
                  3 * W.card < 256 * D_star ^ 2 ∧
                  1 + subCliqueNum H (bfsLayer Hᶜ U_co {r_star} 2) ≤ subCliqueNum H W ∧
                  15 * a < 16 * subIndepNum H (bfsLayer Hᶜ U_co {r_star} 2) ∧
                  ∃ (Y_left U_left U_right : Finset (Fin m)),
                    Y_left ⊆ bfsLayer Hᶜ U_co {r_star} 1 ∧
                    U_left ⊆ bfsLayer Hᶜ U_co {r_star} 2 ∧
                    U_right ⊆ bfsLayer Hᶜ U_co {r_star} 2 ∧
                    Disjoint U_left U_right ∧
                    U_left ∪ U_right = bfsLayer Hᶜ U_co {r_star} 2 ∧
                    3 * W.card < 32 * U_left.card ∧
                    W.card < 12 * U_right.card ∧
                    3 * W.card < 128 * D_star * Y_left.card ∧
                    12 ≤ Y_left.card ∧
                    K₀ * Y_left.card < W.card ∧
                    IsCompletePair H Y_left U_right ∧
                    subCliqueNum H Y_left + subCliqueNum H U_right ≤ subCliqueNum H W ∧
                    15 * a < 16 * subIndepNum H U_right))) ∨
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
  have hc_le4 : c ≤ 1 / 4 := by linarith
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
  refine hasErdosHajnalProperty_cycleGraph_six_of_turanSliver_and_singleLayerFibers_closure
    hK hK₀ hM₁ hc_pos hc_le hKc_le2 hE_pivot hE_pure ?_
  intro _δ m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ a ha_big hW_act hloc_pure _k _r_T D_star T P_star S_star J
    hD_pos h2r_T hPW hP_half hW_cl hEnon_P hT2_sliver hW_1024_r3 hsliver_rpow
    hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hregimes
  have ha_pos : 1 ≤ a := by omega
  have hW64 : 64 ≤ W.card := le_trans (by decide : 64 ≤ 2097152) (hM₁_2M.trans hW_M₁)
  -- Universal sublinear co-degree lock across BOTH regimes!
  rcases activeNode_cliqueClosure_or_highDstar_and_peelingBounds H hK₀ hM₁_2M hc_pos hc_le4
      hE_pure hW_M₁ ha_big hW_act hD_pos hW_cl with
    hclq_now | ⟨hD_large, hW3_lt_256D4, h64_W_lt_D2, h4096_lt_D, _⟩
  · exact Or.inl hclq_now
  · rcases hregimes with
      ⟨h512, _⟩ |
      ⟨hlt512, _h4096_old, hmulti, hprimal_or_dense⟩
    · -- Regime I (`512 * D_star ≤ W.card`): re-run dual `Hᶜ`-BFS on `4 * D_star`-bounded `P_good`!
      rcases coGood_dualBfs_completePair_or_boundedCoLayers H hW64 hD_pos hPW hP_half hEnon_P h512 with
        ⟨A, B, hAP, hBP, hA32, hB32, hcomp32⟩ |
        ⟨U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_4D, hU_32, hC_comp,
          hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl, hL1_le, hL2_le⟩
      · exfalso
        exact hloc_pure ⟨A, B, hAP.trans hPW, hBP.trans hPW,
          hA32.trans (Nat.mul_le_mul_right A.card hK₀),
          hB32.trans (Nat.mul_le_mul_right B.card hK₀),
          Or.inl hcomp32⟩
      · have hr_U : r_star ∈ U_co := hC_U (hP_C hr_P)
        have hU_W : U_co ⊆ W := hU_P.trans hPW
        have h8B1_co : 8 * (iteratedBall Hᶜ U_co {r_star} 1).card < U_co.card :=
          card_coBallOne_mul_eight_lt_of_coBoundedDeg H hr_U (by omega) (hU_32 r_star hr_U)
        rcases coBfs_coRadiusThree_collapses_to_singleCoLayerTwo_or_outerCompleteSplit
            H (by omega) hU_W hW_lt_4U hr_U h8B1_co with
          ⟨Y, hYW, hY_ne, hW32Y, hY_drop16⟩ |
          ⟨hW32_out, hcomp_out, hcl_add_out, hcl1_out, h15_out⟩ |
          ⟨h8out_co, h3_4_L2co⟩
        · right; right
          exact hclose_drop128 H hYW hY_ne (by omega) hY_drop16 ha_pos
        · -- Outer complete split: `hloc_pure` forces `K₀ * |B_1| < |W|`!
          have hKB1_lt : K₀ * (iteratedBall Hᶜ U_co {r_star} 1).card < W.card := by
            by_contra hge
            have hle_B1 : W.card ≤ K₀ * (iteratedBall Hᶜ U_co {r_star} 1).card := not_lt.mp hge
            have hle_out : W.card ≤ K₀ * (U_co \ iteratedBall Hᶜ U_co {r_star} 2).card :=
              hW32_out.le.trans (Nat.mul_le_mul_right _ hK₀)
            exact hloc_pure ⟨iteratedBall Hᶜ U_co {r_star} 1,
              U_co \ iteratedBall Hᶜ U_co {r_star} 2,
              (iteratedBall_subset Hᶜ U_co {r_star} 1).trans hU_W,
              Finset.sdiff_subset.trans hU_W,
              hle_B1, hle_out, Or.inl hcomp_out⟩
          exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
            W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
            hD_pos h2r_T hPW hP_half hW_cl hEnon_P
            hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
            hT2_sliver hW_1024_r3 hsliver_rpow
            hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
            (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8,
              hU_4D, hU_32, hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1,
              hC_cov2, hC_le_cl, hL1_le, hL2_le,
              Or.inl ⟨hW32_out, hKB1_lt, hcomp_out, hcl_add_out, hcl1_out, h15_out⟩⟩)
        · -- Single co-layer `L_2^{Hᶜ}(r_star)`: check `(15 / 16)`-drop on `L_2` and on `U_right`!
          let L2_co := bfsLayer Hᶜ U_co {r_star} 2
          have hL2co_W : L2_co ⊆ W := (bfsLayer_subset Hᶜ U_co {r_star} 2).trans hU_W
          have hW6_L2co : W.card < 6 * L2_co.card := by
            change 3 * U_co.card < 4 * L2_co.card at h3_4_L2co; omega
          by_cases hL2co_drop : 16 * subIndepNum H L2_co ≤ 15 * a
          · right; right
            exact hclose_drop128 H hL2co_W (Finset.card_pos.mp (by omega)) (by omega) hL2co_drop ha_pos
          · push Not at hL2co_drop
            obtain ⟨_, hcl_L2co_U, _, _⟩ := coBfs_layerTwo_subset_neighbors_and_cliqueStep H hr_U
            have hcl_L2co_W : 1 + subCliqueNum H L2_co ≤ subCliqueNum H W :=
              hcl_L2co_U.trans (subCliqueNum_mono hU_W)
            obtain ⟨hquad, Y_left, U_left, U_right, hYL1, hUl_L2, hUr_L2, hdisj_lr, hunion_lr,
              h3W_32Ul, hW_12Ur, h3W_128DY, h12_Y, hcomp_YU, hcl_sum_U⟩ :=
              coBfs_layerTwo_midpoint_completeSplit H (by omega) hD_pos h512 hW_lt_4U hr_U
                hU_4D h3_4_L2co
            have hUr_W : U_right ⊆ W := hUr_L2.trans hL2co_W
            have hYL_W : Y_left ⊆ W :=
              (hYL1.trans (bfsLayer_subset Hᶜ U_co {r_star} 1)).trans hU_W
            have hcl_sum_W : subCliqueNum H Y_left + subCliqueNum H U_right ≤ subCliqueNum H W :=
              hcl_sum_U.trans (subCliqueNum_mono hU_W)
            by_cases hUr_drop : 16 * subIndepNum H U_right ≤ 15 * a
            · right; right
              exact hclose_drop128 H hUr_W (Finset.card_pos.mp (by omega)) (by omega) hUr_drop ha_pos
            · push Not at hUr_drop
              have hKY_lt : K₀ * Y_left.card < W.card := by
                by_contra hge
                have hle_Y : W.card ≤ K₀ * Y_left.card := not_lt.mp hge
                have hle_Ur : W.card ≤ K₀ * U_right.card :=
                  hW_12Ur.le.trans (Nat.mul_le_mul_right _ (by omega : 12 ≤ K₀))
                exact hloc_pure ⟨Y_left, U_right, hYL_W, hUr_W, hle_Y, hle_Ur, Or.inl hcomp_YU⟩
              exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                hD_pos h2r_T hPW hP_half hW_cl hEnon_P
                hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
                hT2_sliver hW_1024_r3 hsliver_rpow
                hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8,
                  hU_4D, hU_32, hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1,
                  hC_cov2, hC_le_cl, hL1_le, hL2_le,
                  Or.inr ⟨h8B1_co, h8out_co, h3_4_L2co, hquad, hcl_L2co_W, hL2co_drop,
                    Y_left, U_left, U_right, hYL1, hUl_L2, hUr_L2, hdisj_lr, hunion_lr,
                    h3W_32Ul, hW_12Ur, h3W_128DY, h12_Y, hKY_lt, hcomp_YU, hcl_sum_W,
                    hUr_drop⟩⟩)
    · -- Regime II (`W.card < 512 * D_star`): forward enriched with universal high-`D_star` bounds!
      exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
        W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
        hD_pos h2r_T hPW hP_half hW_cl hEnon_P
        hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
        hT2_sliver hW_1024_r3 hsliver_rpow
        hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
        (Or.inr ⟨hlt512, hmulti, hprimal_or_dense⟩)

end ClassicalMidpointMasterSection

/-! ### Concrete Non-Vacuity Witness on `Fin 21`: `C_6`-Free Co-Bipartite Single-Co-Layer Midpoint Complete Split -/

private def isLeft21 (x : Fin 21) : Bool :=
  (1 ≤ x.1) && (x.1 ≤ 4)

private def nonEdge21 (u v : Fin 21) : Bool :=
  ((u.1 == 0) && isLeft21 v) ||
  ((v.1 == 0) && isLeft21 u) ||
  (isLeft21 u && (5 ≤ v.1) && ((v.1 - 5) / 4 + 1 == u.1)) ||
  (isLeft21 v && (5 ≤ u.1) && ((u.1 - 5) / 4 + 1 == v.1))

private def coCrown21Adj (u v : Fin 21) : Bool :=
  (u != v) && !nonEdge21 u v

private def coCrown21Graph : SimpleGraph (Fin 21) where
  Adj u v := coCrown21Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableCoCrown21Adj : DecidableRel coCrown21Graph.Adj :=
  fun u v => by change Decidable (coCrown21Adj u v = true); infer_instance

private theorem coCrown21_no_three_indep :
    ∀ a b c : Fin 21, a ≠ b → a ≠ c → b ≠ c →
      coCrown21Graph.Adj a b ∨ coCrown21Graph.Adj a c ∨ coCrown21Graph.Adj b c := by
  decide

private theorem coCrown21_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) coCrown21Graph := by
  refine ⟨fun emb => ?_⟩
  have h02 : emb 0 ≠ emb 2 := fun h => (by decide : (0 : Fin 6) ≠ 2) (emb.injective h)
  have h04 : emb 0 ≠ emb 4 := fun h => (by decide : (0 : Fin 6) ≠ 4) (emb.injective h)
  have h24 : emb 2 ≠ emb 4 := fun h => (by decide : (2 : Fin 6) ≠ 4) (emb.injective h)
  rcases coCrown21_no_three_indep (emb 0) (emb 2) (emb 4) h02 h04 h24 with h | h | h
  · exact (by decide : ¬ (cycleGraph 6).Adj 0 2) (emb.map_rel_iff.mp h)
  · exact (by decide : ¬ (cycleGraph 6).Adj 0 4) (emb.map_rel_iff.mp h)
  · exact (by decide : ¬ (cycleGraph 6).Adj 2 4) (emb.map_rel_iff.mp h)

/-- **Co-Bipartite Single-Co-Layer `L_2^{Gᶜ}` Midpoint Complete-Split Non-Vacuity Witness on `Fin 21`**:
Certifies a `21`-vertex `InducedFree (cycleGraph 6)` co-bipartite graph `G` with pointwise
non-degree `≤ 5`, `bfsLayer Gᶜ univ {0} 1 = {1, 2, 3, 4}`, `|bfsLayer Gᶜ univ {0} 2| = 16`
(`3 * 21 < 4 * 16`), and an explicit midpoint complete split `(Y_left, U_left, U_right)` produced by
`coBfs_layerTwo_midpoint_completeSplit_of_stepBound` satisfying `IsCompletePair G Y_left U_right`
and `subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G univ`. -/
theorem coLayerTwo_midpoint_completeSplit_witness :
    ∃ (G : SimpleGraph (Fin 21)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      (∀ u ∈ (Finset.univ : Finset (Fin 21)),
        ((Finset.univ : Finset (Fin 21)).filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 5) ∧
      bfsLayer Gᶜ Finset.univ {0} 1 = {1, 2, 3, 4} ∧
      (bfsLayer Gᶜ Finset.univ {0} 2).card = 16 ∧
      3 * (Finset.univ : Finset (Fin 21)).card < 4 * (bfsLayer Gᶜ Finset.univ {0} 2).card ∧
      ∃ (Y_left U_left U_right : Finset (Fin 21)),
        Y_left ⊆ bfsLayer Gᶜ Finset.univ {0} 1 ∧
        U_left ⊆ bfsLayer Gᶜ Finset.univ {0} 2 ∧
        U_right ⊆ bfsLayer Gᶜ Finset.univ {0} 2 ∧
        Disjoint U_left U_right ∧
        U_left ∪ U_right = bfsLayer Gᶜ Finset.univ {0} 2 ∧
        (bfsLayer Gᶜ Finset.univ {0} 2).card ≤ 2 * U_left.card ∧
        U_right.Nonempty ∧
        IsCompletePair G Y_left U_right ∧
        subCliqueNum G Y_left + subCliqueNum G U_right ≤ subCliqueNum G Finset.univ := by
  have hdeg5 : ∀ u ∈ (Finset.univ : Finset (Fin 21)),
      ((Finset.univ : Finset (Fin 21)).filter
        (fun w => u ≠ w ∧ ¬ coCrown21Graph.Adj u w)).card ≤ 5 := by decide
  have h2Δ : 2 * 5 < (bfsLayer coCrown21Graphᶜ Finset.univ {(0 : Fin 21)} 2).card := by decide
  obtain ⟨Y_left, U_left, U_right, hYL1, hUl, hUr, hdisj, hunion, hmid, _, hUr_ne, _, hcomp, hcl⟩ :=
    coBfs_layerTwo_midpoint_completeSplit_of_stepBound coCrown21Graph (by decide : 1 ≤ 5)
      (Finset.mem_univ (0 : Fin 21)) hdeg5 h2Δ
  exact ⟨coCrown21Graph, instDecidableCoCrown21Adj, coCrown21_inducedFree_cycleGraph_six,
    hdeg5, by decide, by decide, by decide,
    Y_left, U_left, U_right, hYL1, hUl, hUr, hdisj, hunion, hmid, hUr_ne, hcomp, hcl⟩

end TruthMines.ErdosHajnal
