/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6CrossHalfNonEdgeStarAndBridgePair

/-!
# `L_1`-Clique Cover of Bridge Common Fibers, Independent-Triple `C_6`-Crown Complete-Pair Extraction, and Primal Third-Hub Dichotomy for Single-Forbidden `C_6`

This module attacks the surviving common-fiber branch `a < 8 * subIndepNum G F_{12}` of
`primal_secondBridgeHub_dichotomy_of_inducedFree_cycleGraph_six` on primal single-layer `L_2(u₀)`:

1. **`L_1`-Clique Neighborhood Cover & `1 / ω(Y_left)` Parent Pinning on Bridge Independent Sets**
   (`primal_bridgeIndep_l1CliqueCover_and_parentPinning_of_inducedFree_cycleGraph_six`):
   * For any right-half vertex `z_R ∈ U_right` (`u₀ ∈ U'`, `Y_left ⊆ bfsLayer G U' {u₀} 1`,
     `U_left, U_right ⊆ bfsLayer G U' {u₀} 2`, `IsAnticompletePair G Y_left U_right`,
     `∀ z ∈ U_left, ∃ y ∈ Y_left, G.Adj y z`) and any nonempty independent subset
     `I_F ⊆ U_left.filter (G.Adj z_R)` in an `InducedFree (cycleGraph 6)` graph `G`, peeling
     cardinality-maximal neighborhoods `N_{I_F}(y)` extracts a **clique `C_Y ⊆ Y_left`** covering
     all of `I_F` (`I_F ⊆ C_Y.biUnion (fun y => I_F.filter (G.Adj y))`), and pins a single parent
     `y_star ∈ C_Y ⊆ Y_left` satisfying
     **`I_F.card ≤ subCliqueNum G Y_left * (I_F.filter (fun z => G.Adj y_star z)).card`**.
2. **Independent-Triple Bridge-Hub `C_6`-Crown Complete-Pair vs. `+2` Clique-Jump Dichotomy**
   (`indepTriple_bridgeHubs_crownCompletePair_or_twoPlusClique_of_inducedFree_cycleGraph_six`):
   * For any pairwise non-adjacent triple `z_1, z_2, z_3 ∈ W` (`z_1 ≠ z_2`, `z_2 ≠ z_3`,
     `z_1 ≠ z_3`, `¬ G.Adj z_1 z_2`, `¬ G.Adj z_2 z_3`, `¬ G.Adj z_1 z_3`) and `U_L ⊆ W`
     (`1 ≤ a`, `subIndepNum G W ≤ a`) whose pairwise common fibers `F_{12}, F_{23}, F_{13}` all
     satisfy `a < 8 * subIndepNum G F_{ij}`:
     - **either** the triple-shared fiber `F_{123}` retains `a < 16 * subIndepNum G F_{123}`,
     - **or** `16 * subIndepNum G F_{123} ≤ a`, all three exclusive double fibers `D_{12}, D_{23}, D_{13}`
       satisfy `a < 16 * subIndepNum G D_{ij}`, every `x ∈ D_{12}` forces
       **`IsCompletePair G (D_{23}.filter (fun y => ¬ G.Adj x y)) (D_{13}.filter (fun w => ¬ G.Adj x w))`**
       and `+2` clique jumps `2 + subCliqueNum G (D_{23}.filter (G.Adj x)) ≤ subCliqueNum G W`,
       `2 + subCliqueNum G (D_{13}.filter (G.Adj x)) ≤ subCliqueNum G W`, and across independent
       `(a / 16 + 1)`-subsets this yields either an `((a / 16 + 2) / 2) × ((a / 16 + 2) / 2)`
       independent complete pair or a `+2` clique-jump hub retaining `≥ (a / 16 + 2) / 2`
       independent neighbors!
3. **Concrete `Fin 12` Independent-Triple `C_6`-Crown Complete-Pair Witness**
   (`tripleHub_crownCompletePair12_witness`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalTripleHubCrownSection

open Classical

private theorem subIndepNum_union_le_sum
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    subIndepNum G (A ∪ B) ≤ subIndepNum G A + subIndepNum G B := by
  obtain ⟨I, hI_sub, hI_ind, hI_card⟩ := exists_isIndepSet_card_eq_subIndepNum G (A ∪ B)
  rw [← hI_card]
  have hcov : I ⊆ (I ∩ A) ∪ (I ∩ B) := by
    intro x hx
    rcases Finset.mem_union.mp (hI_sub hx) with hxA | hxB
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxB⟩)
  have hleA : (I ∩ A).card ≤ subIndepNum G A :=
    card_le_subIndepNum_of_subset Finset.inter_subset_right (hI_ind.mono Finset.inter_subset_left)
  have hleB : (I ∩ B).card ≤ subIndepNum G B :=
    card_le_subIndepNum_of_subset Finset.inter_subset_right (hI_ind.mono Finset.inter_subset_left)
  exact ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans (add_le_add hleA hleB)

/-- **`L_1`-Clique Neighborhood Cover & `1 / ω(Y_left)` Parent Pinning on Bridge Independent Sets**:
Let `u₀ ∈ U'`, `Y_left ⊆ bfsLayer G U' {u₀} 1`, `U_left, U_right ⊆ bfsLayer G U' {u₀} 2`,
`IsAnticompletePair G Y_left U_right`, `∀ z ∈ U_left, ∃ y ∈ Y_left, G.Adj y z`, `z_R ∈ U_right`,
and let `I_F ⊆ U_left.filter (fun z => G.Adj z_R z)` be any nonempty independent set in an
`InducedFree (cycleGraph 6)` graph `G`. Then there exists a nonempty clique `C_Y ⊆ Y_left`
(`C_Y.card ≤ subCliqueNum G Y_left`) covering `I_F`
(`I_F ⊆ C_Y.biUnion (fun y => I_F.filter (fun z => G.Adj y z))`), and a single parent
`y_star ∈ C_Y` satisfying
`I_F.card ≤ subCliqueNum G Y_left * (I_F.filter (fun z => G.Adj y_star z)).card`. -/
theorem primal_bridgeIndep_l1CliqueCover_and_parentPinning_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U' Y_left U_left U_right I_F : Finset V} {u₀ z_R : V}
    (hu₀ : u₀ ∈ U')
    (hYL₁ : Y_left ⊆ bfsLayer G U' {u₀} 1)
    (hUl_L₂ : U_left ⊆ bfsLayer G U' {u₀} 2)
    (hUr_L₂ : U_right ⊆ bfsLayer G U' {u₀} 2)
    (hanti : IsAnticompletePair G Y_left U_right)
    (hUl_cov : ∀ z ∈ U_left, ∃ y ∈ Y_left, G.Adj y z)
    (hzR_Ur : z_R ∈ U_right)
    (hIF_sub : I_F ⊆ U_left.filter (fun z => G.Adj z_R z))
    (hIF_ne : I_F.Nonempty)
    (hIF_ind : G.IsIndepSet (I_F : Set V)) :
    ∃ (C_Y : Finset V) (y_star : V),
      C_Y ⊆ Y_left ∧
      C_Y.Nonempty ∧
      G.IsClique (C_Y : Set V) ∧
      C_Y.card ≤ subCliqueNum G Y_left ∧
      I_F ⊆ C_Y.biUnion (fun y => I_F.filter (fun z => G.Adj y z)) ∧
      y_star ∈ C_Y ∧
      I_F.card ≤ subCliqueNum G Y_left * (I_F.filter (fun z => G.Adj y_star z)).card := by
  have hu₀_B0 : u₀ ∈ iteratedBall G U' {u₀} 0 :=
    Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u₀, hu₀⟩
  have hL1_adj : ∀ y ∈ bfsLayer G U' {u₀} 1, G.Adj u₀ y := by
    intro y hy
    obtain ⟨hyB1, hy_notB0⟩ := Finset.mem_sdiff.mp hy
    rcases Finset.mem_union.mp hyB1 with hy0 | hyN
    · exact (hy_notB0 hy0).elim
    · obtain ⟨_, u, hu0, hadj⟩ := Finset.mem_filter.mp hyN
      have hu_eq : u = u₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hu0).1
      subst hu_eq; exact hadj
  have hL2_nadj : ∀ z ∈ bfsLayer G U' {u₀} 2, ¬ G.Adj u₀ z := by
    intro z hz hadj
    exact (Finset.mem_sdiff.mp hz).2
      (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨bfsLayer_subset G U' {u₀} 2 hz, u₀, hu₀_B0, hadj⟩))
  let N_I : V → Finset V := fun y => I_F.filter (fun z => G.Adj y z)
  have hincomp_adj :
      ∀ y₁ ∈ Y_left, ∀ y₂ ∈ Y_left, ¬ (N_I y₁ ⊆ N_I y₂) → ¬ (N_I y₂ ⊆ N_I y₁) → G.Adj y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂ hnot12 hnot21
    by_contra hny₁y₂
    rw [Finset.not_subset] at hnot12 hnot21
    obtain ⟨z₁, hz₁_in, hz₁_out⟩ := hnot12
    obtain ⟨z₂, hz₂_in, hz₂_out⟩ := hnot21
    obtain ⟨hz₁_IF, hy₁z₁⟩ := Finset.mem_filter.mp hz₁_in
    obtain ⟨hz₂_IF, hy₂z₂⟩ := Finset.mem_filter.mp hz₂_in
    have hny₂z₁ : ¬ G.Adj y₂ z₁ := fun h => hz₁_out (Finset.mem_filter.mpr ⟨hz₁_IF, h⟩)
    have hny₁z₂ : ¬ G.Adj y₁ z₂ := fun h => hz₂_out (Finset.mem_filter.mpr ⟨hz₂_IF, h⟩)
    have hz₁_ne_z₂ : z₁ ≠ z₂ := fun h => by subst h; exact hny₁z₂ hy₁z₁
    have hnz₁z₂ : ¬ G.Adj z₁ z₂ := hIF_ind hz₁_IF hz₂_IF hz₁_ne_z₂
    obtain ⟨hz₁_Ul, hzRz₁⟩ := Finset.mem_filter.mp (hIF_sub hz₁_IF)
    obtain ⟨hz₂_Ul, hzRz₂⟩ := Finset.mem_filter.mp (hIF_sub hz₂_IF)
    have hu₀y₁ : G.Adj u₀ y₁ := hL1_adj y₁ (hYL₁ hy₁)
    have hu₀y₂ : G.Adj u₀ y₂ := hL1_adj y₂ (hYL₁ hy₂)
    have hnu₀z₁ : ¬ G.Adj u₀ z₁ := hL2_nadj z₁ (hUl_L₂ hz₁_Ul)
    have hnu₀z₂ : ¬ G.Adj u₀ z₂ := hL2_nadj z₂ (hUl_L₂ hz₂_Ul)
    have hnu₀zR : ¬ G.Adj u₀ z_R := hL2_nadj z_R (hUr_L₂ hzR_Ur)
    have hny₁zR : ¬ G.Adj y₁ z_R := hanti.2 y₁ hy₁ z_R hzR_Ur
    have hny₂zR : ¬ G.Adj y₂ z_R := hanti.2 y₂ hy₂ z_R hzR_Ur
    let v : Fin 6 → V
      | ⟨0, _⟩ => u₀
      | ⟨1, _⟩ => y₁
      | ⟨2, _⟩ => z₁
      | ⟨3, _⟩ => z_R
      | ⟨4, _⟩ => z₂
      | ⟨5, _⟩ => y₂
    refine no_adjIff_hom_of_inducedFree_cycleGraph_six hfree v (fun i j => ?_)
    fin_cases i <;> fin_cases j
    all_goals
      dsimp only [v]
      first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true hu₀y₁ (by decide)
      | exact iff_of_true hu₀y₁.symm (by decide)
      | exact iff_of_true hy₁z₁ (by decide)
      | exact iff_of_true hy₁z₁.symm (by decide)
      | exact iff_of_true hzRz₁ (by decide)
      | exact iff_of_true hzRz₁.symm (by decide)
      | exact iff_of_true hzRz₂ (by decide)
      | exact iff_of_true hzRz₂.symm (by decide)
      | exact iff_of_true hy₂z₂ (by decide)
      | exact iff_of_true hy₂z₂.symm (by decide)
      | exact iff_of_true hu₀y₂ (by decide)
      | exact iff_of_true hu₀y₂.symm (by decide)
      | exact iff_of_false hnu₀z₁ (by decide)
      | exact iff_of_false (fun h => hnu₀z₁ h.symm) (by decide)
      | exact iff_of_false hnu₀zR (by decide)
      | exact iff_of_false (fun h => hnu₀zR h.symm) (by decide)
      | exact iff_of_false hnu₀z₂ (by decide)
      | exact iff_of_false (fun h => hnu₀z₂ h.symm) (by decide)
      | exact iff_of_false hny₁zR (by decide)
      | exact iff_of_false (fun h => hny₁zR h.symm) (by decide)
      | exact iff_of_false hny₁z₂ (by decide)
      | exact iff_of_false (fun h => hny₁z₂ h.symm) (by decide)
      | exact iff_of_false hny₁y₂ (by decide)
      | exact iff_of_false (fun h => hny₁y₂ h.symm) (by decide)
      | exact iff_of_false hnz₁z₂ (by decide)
      | exact iff_of_false (fun h => hnz₁z₂ h.symm) (by decide)
      | exact iff_of_false hny₂z₁ (by decide)
      | exact iff_of_false (fun h => hny₂z₁ h.symm) (by decide)
      | exact iff_of_false hny₂zR (by decide)
      | exact iff_of_false (fun h => hny₂zR h.symm) (by decide)
  have hpeel : ∀ (n : ℕ) (R : Finset V), R.card = n → R ⊆ Y_left →
      ∃ C_R ⊆ R, G.IsClique (C_R : Set V) ∧ R.biUnion N_I ⊆ C_R.biUnion N_I := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hRn hRY
      by_cases hR_ne : R.Nonempty
      · obtain ⟨y_m, hym_R, hym_max⟩ :=
          Finset.exists_max_image R (fun y => (N_I y).card) hR_ne
        let R' := R.filter (fun y => ¬ (N_I y ⊆ N_I y_m))
        have hR'_R : R' ⊆ R := Finset.filter_subset _ R
        have hym_not_R' : y_m ∉ R' :=
          fun h => (Finset.mem_filter.mp h).2 (Finset.Subset.refl _)
        have hR'_lt : R'.card < n := by
          rw [← hRn]
          exact Finset.card_lt_card ⟨hR'_R, fun hsub => hym_not_R' (hsub hym_R)⟩
        obtain ⟨C', hC'_R', hC'_clq, hC'_cov⟩ := ih R'.card hR'_lt R' rfl (hR'_R.trans hRY)
        have hadj_ym : ∀ y ∈ R', G.Adj y_m y := by
          intro y hyR'
          obtain ⟨hyR, hnot_sub⟩ := Finset.mem_filter.mp hyR'
          have hnot_sup : ¬ (N_I y_m ⊆ N_I y) := fun hsup =>
            hnot_sub (Finset.eq_of_subset_of_card_le hsup (hym_max y hyR)).symm.subset
          exact hincomp_adj y_m (hRY hym_R) y (hRY hyR) hnot_sup hnot_sub
        let C_R := insert y_m C'
        have hCR_R : C_R ⊆ R := Finset.insert_subset_iff.mpr ⟨hym_R, hC'_R'.trans hR'_R⟩
        have hCR_clq : G.IsClique (C_R : Set V) := by
          intro a ha b hb hne
          rcases Finset.mem_insert.mp ha with rfl | haC <;>
            rcases Finset.mem_insert.mp hb with rfl | hbC
          · exact (hne rfl).elim
          · exact hadj_ym b (hC'_R' hbC)
          · exact (hadj_ym a (hC'_R' haC)).symm
          · exact hC'_clq haC hbC hne
        have hCR_cov : R.biUnion N_I ⊆ C_R.biUnion N_I := by
          intro z hz
          obtain ⟨y, hyR, hzNy⟩ := Finset.mem_biUnion.mp hz
          by_cases hsub : N_I y ⊆ N_I y_m
          · exact Finset.mem_biUnion.mpr ⟨y_m, Finset.mem_insert_self y_m C', hsub hzNy⟩
          · have hyR' : y ∈ R' := Finset.mem_filter.mpr ⟨hyR, hsub⟩
            have hzC' : z ∈ C'.biUnion N_I := hC'_cov (Finset.mem_biUnion.mpr ⟨y, hyR', hzNy⟩)
            obtain ⟨y', hy'C', hzNy'⟩ := Finset.mem_biUnion.mp hzC'
            exact Finset.mem_biUnion.mpr ⟨y', Finset.mem_insert_of_mem hy'C', hzNy'⟩
        exact ⟨C_R, hCR_R, hCR_clq, hCR_cov⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hR_ne]
        exact ⟨∅, Finset.Subset.refl _, by simp, Finset.Subset.refl _⟩
  obtain ⟨C_Y, hCY_Y, hCY_clq, hCY_cov⟩ := hpeel Y_left.card Y_left rfl (Finset.Subset.refl _)
  have hIF_Y : I_F ⊆ Y_left.biUnion N_I := by
    intro z hz
    obtain ⟨y, hyY, hadj⟩ := hUl_cov z (Finset.mem_filter.mp (hIF_sub hz)).1
    exact Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨hz, hadj⟩⟩
  have hIF_CY : I_F ⊆ C_Y.biUnion N_I := hIF_Y.trans hCY_cov
  have hCY_ne : C_Y.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hIF_ne
    obtain ⟨y₀, hy₀, _⟩ := Finset.mem_biUnion.mp (hIF_CY hz₀)
    exact ⟨y₀, hy₀⟩
  have hCY_le : C_Y.card ≤ subCliqueNum G Y_left :=
    card_le_subCliqueNum_of_subset hCY_Y hCY_clq
  obtain ⟨y_star, hys_CY, hys_max⟩ :=
    Finset.exists_max_image C_Y (fun y => (N_I y).card) hCY_ne
  have hpin : I_F.card ≤ subCliqueNum G Y_left * (N_I y_star).card := by
    calc I_F.card
        ≤ (C_Y.biUnion N_I).card := Finset.card_le_card hIF_CY
      _ ≤ ∑ y ∈ C_Y, (N_I y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ C_Y, (N_I y_star).card := Finset.sum_le_sum (fun y hy => hys_max y hy)
      _ = C_Y.card * (N_I y_star).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ subCliqueNum G Y_left * (N_I y_star).card := Nat.mul_le_mul_right _ hCY_le
  exact ⟨C_Y, y_star, hCY_Y, hCY_ne, hCY_clq, hCY_le, hIF_CY, hys_CY, hpin⟩

/-! ## Part 2: Independent-Triple Bridge-Hub `C_6`-Crown Complete-Pair vs. `+2` Clique-Jump Dichotomy -/

/-- **Independent-Triple Bridge-Hub `C_6`-Crown Complete-Pair vs. `+2` Clique-Jump Dichotomy**:
Let `z_1, z_2, z_3 ∈ W` satisfy `¬ G.Adj z_1 z_2`, `¬ G.Adj z_2 z_3`, `¬ G.Adj z_1 z_3` and
`U_L ⊆ W` (`1 ≤ a`, `subIndepNum G W ≤ a`) in an `InducedFree (cycleGraph 6)` graph `G`. Suppose all
three pairwise common fibers
`F_{12} := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x)`,
`F_{23} := U_L.filter (fun x => G.Adj z_2 x ∧ G.Adj z_3 x)`, and
`F_{13} := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_3 x)`
satisfy `a < 8 * subIndepNum G F_{ij}`. Defining the triple-shared fiber
`F_{123} := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x ∧ G.Adj z_3 x)` and exclusive double
fibers
`D_{12} := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x ∧ ¬ G.Adj z_3 x)`,
`D_{23} := U_L.filter (fun x => G.Adj z_2 x ∧ G.Adj z_3 x ∧ ¬ G.Adj z_1 x)`,
`D_{13} := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_3 x ∧ ¬ G.Adj z_2 x)`,
**either**:
1. **`(> a / 16)`-Independent Triple-Shared Fiber**: `a < 16 * subIndepNum G F_{123}`, **or**
2. **`C_6`-Crown Non-Neighbor Complete Pair & `+2` Clique-Jump Dichotomy**:
   * `16 * subIndepNum G F_{123} ≤ a`, `a < 16 * subIndepNum G D_{12}`,
     `a < 16 * subIndepNum G D_{23}`, `a < 16 * subIndepNum G D_{13}`,
   * For **every** `x ∈ D_{12}`,
     **`IsCompletePair G (D_{23}.filter (fun y => ¬ G.Adj x y)) (D_{13}.filter (fun w => ¬ G.Adj x w))`**,
     `2 + subCliqueNum G (D_{23}.filter (fun y => G.Adj x y)) ≤ subCliqueNum G W`, and
     `2 + subCliqueNum G (D_{13}.filter (fun w => G.Adj x w)) ≤ subCliqueNum G W`, and
   * Setting `s_half := (a / 16 + 2) / 2` (`1 ≤ s_half`), **either** there exist independent sets
     `A_{23} ⊆ D_{23}`, `B_{13} ⊆ D_{13}` with `s_half ≤ A_{23}.card`, `s_half ≤ B_{13}.card`, and
     `IsCompletePair G A_{23} B_{13}`, **or** there exists `x ∈ D_{12}` such that
     `(s_half ≤ subIndepNum G (D_{23}.filter (fun y => G.Adj x y)) ∨ s_half ≤ subIndepNum G (D_{13}.filter (fun w => G.Adj x w)))`. -/
theorem indepTriple_bridgeHubs_crownCompletePair_or_twoPlusClique_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_L : Finset V} {z_1 z_2 z_3 : V} {a : ℕ}
    (_ha_pos : 1 ≤ a)
    (_hW_ind : subIndepNum G W ≤ a)
    (hUL_W : U_L ⊆ W)
    (hz1_W : z_1 ∈ W) (hz2_W : z_2 ∈ W) (_hz3_W : z_3 ∈ W)
    (hn12 : ¬ G.Adj z_1 z_2) (hn23 : ¬ G.Adj z_2 z_3) (hn13 : ¬ G.Adj z_1 z_3)
    (hF12 : a < 8 * subIndepNum G (U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x)))
    (hF23 : a < 8 * subIndepNum G (U_L.filter (fun x => G.Adj z_2 x ∧ G.Adj z_3 x)))
    (hF13 : a < 8 * subIndepNum G (U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_3 x))) :
    let F_123 := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x ∧ G.Adj z_3 x)
    let D_12 := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x ∧ ¬ G.Adj z_3 x)
    let D_23 := U_L.filter (fun x => G.Adj z_2 x ∧ G.Adj z_3 x ∧ ¬ G.Adj z_1 x)
    let D_13 := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_3 x ∧ ¬ G.Adj z_2 x)
    (a < 16 * subIndepNum G F_123) ∨
    (16 * subIndepNum G F_123 ≤ a ∧
      a < 16 * subIndepNum G D_12 ∧
      a < 16 * subIndepNum G D_23 ∧
      a < 16 * subIndepNum G D_13 ∧
      (∀ x ∈ D_12,
        IsCompletePair G (D_23.filter (fun y => ¬ G.Adj x y))
          (D_13.filter (fun w => ¬ G.Adj x w)) ∧
        2 + subCliqueNum G (D_23.filter (fun y => G.Adj x y)) ≤ subCliqueNum G W ∧
        2 + subCliqueNum G (D_13.filter (fun w => G.Adj x w)) ≤ subCliqueNum G W) ∧
      ((∃ A_23 ⊆ D_23, ∃ B_13 ⊆ D_13,
          G.IsIndepSet (A_23 : Set V) ∧
          G.IsIndepSet (B_13 : Set V) ∧
          (a / 16 + 2) / 2 ≤ A_23.card ∧
          (a / 16 + 2) / 2 ≤ B_13.card ∧
          IsCompletePair G A_23 B_13) ∨
       (∃ x ∈ D_12,
          (a / 16 + 2) / 2 ≤ subIndepNum G (D_23.filter (fun y => G.Adj x y)) ∨
          (a / 16 + 2) / 2 ≤ subIndepNum G (D_13.filter (fun w => G.Adj x w))))) := by
  let F_12 := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x)
  let F_23 := U_L.filter (fun x => G.Adj z_2 x ∧ G.Adj z_3 x)
  let F_13 := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_3 x)
  let F_123 := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x ∧ G.Adj z_3 x)
  let D_12 := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_2 x ∧ ¬ G.Adj z_3 x)
  let D_23 := U_L.filter (fun x => G.Adj z_2 x ∧ G.Adj z_3 x ∧ ¬ G.Adj z_1 x)
  let D_13 := U_L.filter (fun x => G.Adj z_1 x ∧ G.Adj z_3 x ∧ ¬ G.Adj z_2 x)
  by_cases h123 : a < 16 * subIndepNum G F_123
  · exact Or.inl h123
  · right
    have h123_le : 16 * subIndepNum G F_123 ≤ a := Nat.le_of_not_lt h123
    have h12_eq : F_12 = F_123 ∪ D_12 := by
      ext x; simp only [F_12, F_123, D_12, Finset.mem_union, Finset.mem_filter]; tauto
    have h23_eq : F_23 = F_123 ∪ D_23 := by
      ext x; simp only [F_23, F_123, D_23, Finset.mem_union, Finset.mem_filter]; tauto
    have h13_eq : F_13 = F_123 ∪ D_13 := by
      ext x; simp only [F_13, F_123, D_13, Finset.mem_union, Finset.mem_filter]; tauto
    have hs12 := subIndepNum_union_le_sum G F_123 D_12
    have hs23 := subIndepNum_union_le_sum G F_123 D_23
    have hs13 := subIndepNum_union_le_sum G F_123 D_13
    rw [← h12_eq] at hs12; rw [← h23_eq] at hs23; rw [← h13_eq] at hs13
    change a < 8 * subIndepNum G F_12 at hF12
    change a < 8 * subIndepNum G F_23 at hF23
    change a < 8 * subIndepNum G F_13 at hF13
    have hD12_gt : a < 16 * subIndepNum G D_12 := by omega
    have hD23_gt : a < 16 * subIndepNum G D_23 := by omega
    have hD13_gt : a < 16 * subIndepNum G D_13 := by omega
    have hdisj_23_13 : Disjoint D_23 D_13 := by
      refine Finset.disjoint_left.mpr (fun y hy23 hy13 => ?_)
      exact (Finset.mem_filter.mp hy23).2.2.2 (Finset.mem_filter.mp hy13).2.1
    have hclq_two : ∀ {z : V} {S : Finset V},
        z ∈ W → ∀ x ∈ W, G.Adj z x →
        S ⊆ W → (∀ u ∈ S, G.Adj z u ∧ G.Adj x u) →
        2 + subCliqueNum G S ≤ subCliqueNum G W := by
      intro z S hzW x hxW hzx hSW hall
      obtain ⟨C, hCS, hC_clq, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G S
      have hz_not_C : z ∉ C := fun h => G.loopless.irrefl z (hall z (hCS h)).1
      have hx_not_C : x ∉ C := fun h => G.loopless.irrefl x (hall x (hCS h)).2
      have hzx_ne : z ≠ x := fun h => by subst h; exact G.loopless.irrefl z hzx
      have hz_not_xC : z ∉ insert x C := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hzx_ne, hz_not_C⟩
      let C2 := insert z (insert x C)
      have hC2_W : C2 ⊆ W :=
        Finset.insert_subset_iff.mpr ⟨hzW, Finset.insert_subset_iff.mpr ⟨hxW, hCS.trans hSW⟩⟩
      have hC2_clq : G.IsClique (C2 : Set V) := by
        intro u hu v hv hne
        rcases Finset.mem_insert.mp hu with rfl | hu1 <;>
          rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact (hne rfl).elim
        · rcases Finset.mem_insert.mp hv1 with rfl | hvC
          · exact hzx
          · exact (hall v (hCS hvC)).1
        · rcases Finset.mem_insert.mp hu1 with rfl | huC
          · exact hzx.symm
          · exact (hall u (hCS huC)).1.symm
        · rcases Finset.mem_insert.mp hu1 with rfl | huC <;>
            rcases Finset.mem_insert.mp hv1 with rfl | hvC
          · exact (hne rfl).elim
          · exact (hall v (hCS hvC)).2
          · exact (hall u (hCS huC)).2.symm
          · exact hC_clq huC hvC hne
      have hle := card_le_subCliqueNum_of_subset hC2_W hC2_clq
      rw [Finset.card_insert_of_notMem hz_not_xC, Finset.card_insert_of_notMem hx_not_C,
        hC_card] at hle
      omega
    have hcrown_all : ∀ x ∈ D_12,
        IsCompletePair G (D_23.filter (fun y => ¬ G.Adj x y))
          (D_13.filter (fun w => ¬ G.Adj x w)) ∧
        2 + subCliqueNum G (D_23.filter (fun y => G.Adj x y)) ≤ subCliqueNum G W ∧
        2 + subCliqueNum G (D_13.filter (fun w => G.Adj x w)) ≤ subCliqueNum G W := by
      intro x hx
      obtain ⟨hxUL, hz1x, hz2x, hnz3x⟩ := Finset.mem_filter.mp hx
      have hxW : x ∈ W := hUL_W hxUL
      have hcp : IsCompletePair G (D_23.filter (fun y => ¬ G.Adj x y))
          (D_13.filter (fun w => ¬ G.Adj x w)) := by
        refine ⟨hdisj_23_13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
          fun y hy w hw => ?_⟩
        by_contra hnyw
        obtain ⟨hyD, hnxy⟩ := Finset.mem_filter.mp hy
        obtain ⟨hwD, hnxw⟩ := Finset.mem_filter.mp hw
        obtain ⟨_, hz2y, hz3y, hnz1y⟩ := Finset.mem_filter.mp hyD
        obtain ⟨_, hz1w, hz3w, hnz2w⟩ := Finset.mem_filter.mp hwD
        let v : Fin 6 → V
          | ⟨0, _⟩ => z_1
          | ⟨1, _⟩ => x
          | ⟨2, _⟩ => z_2
          | ⟨3, _⟩ => y
          | ⟨4, _⟩ => z_3
          | ⟨5, _⟩ => w
        refine no_adjIff_hom_of_inducedFree_cycleGraph_six hfree v (fun i j => ?_)
        fin_cases i <;> fin_cases j
        all_goals
          dsimp only [v]
          first
          | exact iff_of_false (G.loopless.irrefl _) (by decide)
          | exact iff_of_true hz1x (by decide)
          | exact iff_of_true hz1x.symm (by decide)
          | exact iff_of_true hz2x (by decide)
          | exact iff_of_true hz2x.symm (by decide)
          | exact iff_of_true hz2y (by decide)
          | exact iff_of_true hz2y.symm (by decide)
          | exact iff_of_true hz3y (by decide)
          | exact iff_of_true hz3y.symm (by decide)
          | exact iff_of_true hz3w (by decide)
          | exact iff_of_true hz3w.symm (by decide)
          | exact iff_of_true hz1w (by decide)
          | exact iff_of_true hz1w.symm (by decide)
          | exact iff_of_false hn12 (by decide)
          | exact iff_of_false (fun h => hn12 h.symm) (by decide)
          | exact iff_of_false hnz1y (by decide)
          | exact iff_of_false (fun h => hnz1y h.symm) (by decide)
          | exact iff_of_false hn13 (by decide)
          | exact iff_of_false (fun h => hn13 h.symm) (by decide)
          | exact iff_of_false hnxy (by decide)
          | exact iff_of_false (fun h => hnxy h.symm) (by decide)
          | exact iff_of_false hnz3x (by decide)
          | exact iff_of_false (fun h => hnz3x h.symm) (by decide)
          | exact iff_of_false hnxw (by decide)
          | exact iff_of_false (fun h => hnxw h.symm) (by decide)
          | exact iff_of_false hn23 (by decide)
          | exact iff_of_false (fun h => hn23 h.symm) (by decide)
          | exact iff_of_false hnz2w (by decide)
          | exact iff_of_false (fun h => hnz2w h.symm) (by decide)
          | exact iff_of_false hnyw (by decide)
          | exact iff_of_false (fun h => hnyw h.symm) (by decide)
      have hcl23 : 2 + subCliqueNum G (D_23.filter (fun y => G.Adj x y)) ≤ subCliqueNum G W := by
        refine hclq_two hz2_W x hxW hz2x
          ((Finset.filter_subset _ D_23).trans ((Finset.filter_subset _ U_L).trans hUL_W))
          (fun u hu => ?_)
        obtain ⟨huD, hxu⟩ := Finset.mem_filter.mp hu
        exact ⟨(Finset.mem_filter.mp huD).2.1, hxu⟩
      have hcl13 : 2 + subCliqueNum G (D_13.filter (fun w => G.Adj x w)) ≤ subCliqueNum G W := by
        refine hclq_two hz1_W x hxW hz1x
          ((Finset.filter_subset _ D_13).trans ((Finset.filter_subset _ U_L).trans hUL_W))
          (fun u hu => ?_)
        obtain ⟨huD, hxu⟩ := Finset.mem_filter.mp hu
        exact ⟨(Finset.mem_filter.mp huD).2.1, hxu⟩
      exact ⟨hcp, hcl23, hcl13⟩
    -- Pick `x₀ ∈ D_12` and `(a / 16 + 1)`-independent sets `I_23 ⊆ D_23`, `I_13 ⊆ D_13`!
    let s := a / 16 + 1
    let s_half := (a / 16 + 2) / 2
    have hD12_ne : D_12.Nonempty := by
      obtain ⟨I, hI_D, _, hI_c⟩ := exists_isIndepSet_card_eq_subIndepNum G D_12
      have hI_pos : 1 ≤ I.card := by omega
      exact (Finset.card_pos.mp hI_pos).mono hI_D
    obtain ⟨x₀, hx₀⟩ := hD12_ne
    obtain ⟨I23_full, hI23_D, hI23_ind_f, hI23_cf⟩ := exists_isIndepSet_card_eq_subIndepNum G D_23
    obtain ⟨I_23, hI23_sub, hI23_c⟩ :=
      Finset.exists_subset_card_eq (n := s) (by rw [hI23_cf]; dsimp only [s]; omega)
    have hI23_D' : I_23 ⊆ D_23 := hI23_sub.trans hI23_D
    have hI23_ind : G.IsIndepSet (I_23 : Set V) := hI23_ind_f.mono hI23_sub
    obtain ⟨I13_full, hI13_D, hI13_ind_f, hI13_cf⟩ := exists_isIndepSet_card_eq_subIndepNum G D_13
    obtain ⟨I_13, hI13_sub, hI13_c⟩ :=
      Finset.exists_subset_card_eq (n := s) (by rw [hI13_cf]; dsimp only [s]; omega)
    have hI13_D' : I_13 ⊆ D_13 := hI13_sub.trans hI13_D
    have hI13_ind : G.IsIndepSet (I_13 : Set V) := hI13_ind_f.mono hI13_sub
    let A_non := I_23.filter (fun y => ¬ G.Adj x₀ y)
    let A_adj := I_23.filter (fun y => G.Adj x₀ y)
    let B_non := I_13.filter (fun w => ¬ G.Adj x₀ w)
    let B_adj := I_13.filter (fun w => G.Adj x₀ w)
    have hpart23 : A_adj.card + A_non.card = s := by
      rw [← hI23_c]; exact Finset.card_filter_add_card_filter_not _
    have hpart13 : B_adj.card + B_non.card = s := by
      rw [← hI13_c]; exact Finset.card_filter_add_card_filter_not _
    refine ⟨h123_le, hD12_gt, hD23_gt, hD13_gt, hcrown_all, ?_⟩
    by_cases hboth_non : s_half ≤ A_non.card ∧ s_half ≤ B_non.card
    · left
      have hcp_x₀ := (hcrown_all x₀ hx₀).1
      have hAnon_sub : A_non ⊆ D_23.filter (fun y => ¬ G.Adj x₀ y) :=
        Finset.filter_subset_filter _ hI23_D'
      have hBnon_sub : B_non ⊆ D_13.filter (fun w => ¬ G.Adj x₀ w) :=
        Finset.filter_subset_filter _ hI13_D'
      have hcp_AB : IsCompletePair G A_non B_non :=
        ⟨hcp_x₀.1.mono hAnon_sub hBnon_sub,
         fun y hy w hw => hcp_x₀.2 y (hAnon_sub hy) w (hBnon_sub hw)⟩
      exact ⟨A_non, (Finset.filter_subset _ I_23).trans hI23_D',
        B_non, (Finset.filter_subset _ I_13).trans hI13_D',
        hI23_ind.mono (Finset.filter_subset _ I_23),
        hI13_ind.mono (Finset.filter_subset _ I_13),
        hboth_non.1, hboth_non.2, hcp_AB⟩
    · right
      refine ⟨x₀, hx₀, ?_⟩
      by_cases hA_lt : A_non.card < s_half
      · left
        have hsh_le : s_half ≤ A_adj.card := by
          dsimp only [s, s_half] at hpart23 hA_lt ⊢
          omega
        have hsub : A_adj ⊆ D_23.filter (fun y => G.Adj x₀ y) :=
          Finset.filter_subset_filter _ hI23_D'
        exact hsh_le.trans
          (card_le_subIndepNum_of_subset hsub (hI23_ind.mono (Finset.filter_subset _ I_23)))
      · right
        have hB_lt : B_non.card < s_half := by
          have hA_ge : s_half ≤ A_non.card := Nat.le_of_not_lt hA_lt
          by_contra hB_ge
          exact hboth_non ⟨hA_ge, Nat.le_of_not_lt hB_ge⟩
        have hsh_le : s_half ≤ B_adj.card := by
          dsimp only [s, s_half] at hpart13 hB_lt ⊢
          omega
        have hsub : B_adj ⊆ D_13.filter (fun w => G.Adj x₀ w) :=
          Finset.filter_subset_filter _ hI13_D'
        exact hsh_le.trans
          (card_le_subIndepNum_of_subset hsub (hI13_ind.mono (Finset.filter_subset _ I_13)))

end ClassicalTripleHubCrownSection

/-! ## Part 3: Concrete `Fin 12` Independent-Triple `C_6`-Crown Complete-Pair Witness -/

private def crown12Class (u : Fin 12) : Fin 6 :=
  if u.1 = 0 then ⟨0, by decide⟩
  else if u.1 = 1 then ⟨1, by decide⟩
  else if u.1 = 2 then ⟨2, by decide⟩
  else if u.1 ≤ 5 then ⟨3, by decide⟩
  else if u.1 ≤ 8 then ⟨4, by decide⟩
  else ⟨5, by decide⟩

private def crown12TemplateAdj (a b : Fin 6) : Bool :=
  (a.1 == 0 && (b.1 == 3 || b.1 == 5)) || (b.1 == 0 && (a.1 == 3 || a.1 == 5)) ||
  (a.1 == 1 && (b.1 == 3 || b.1 == 4)) || (b.1 == 1 && (a.1 == 3 || a.1 == 4)) ||
  (a.1 == 2 && (b.1 == 4 || b.1 == 5)) || (b.1 == 2 && (a.1 == 4 || a.1 == 5)) ||
  (a.1 == 4 && b.1 == 5) || (a.1 == 5 && b.1 == 4)

private def crown12Graph : SimpleGraph (Fin 12) where
  Adj u v := crown12TemplateAdj (crown12Class u) (crown12Class v) = true
  symm := by
    have h : ∀ u v : Fin 12,
        crown12TemplateAdj (crown12Class u) (crown12Class v) = true →
        crown12TemplateAdj (crown12Class v) (crown12Class u) = true := by decide
    exact ⟨fun _ _ huv => h _ _ huv⟩
  loopless := by
    have h : ∀ u : Fin 12,
        ¬ (crown12TemplateAdj (crown12Class u) (crown12Class u) = true) := by decide
    exact ⟨h⟩

private instance instDecidableCrown12Adj : DecidableRel crown12Graph.Adj :=
  fun u v => by
    change Decidable (crown12TemplateAdj (crown12Class u) (crown12Class v) = true)
    infer_instance

/-- **Concrete `Fin 12` Independent-Triple Bridge-Hub `C_6`-Crown Complete-Pair Witness**:
Certifies a `12`-vertex `InducedFree (cycleGraph 6)` graph (`subIndepNum G univ = 6`) with
independent hubs `{0, 1, 2}` and left half `U_L = {3, ..., 11}` where all three pairwise common
fibers `F_{12} = {3, 4, 5}`, `F_{23} = {6, 7, 8}`, `F_{13} = {9, 10, 11}` satisfy
`6 < 8 * subIndepNum G F_{ij} = 24` and `F_{123} = ∅`, forcing the `3 × 3` complete pair
`D_{23} ⋈ D_{13}`. -/
theorem tripleHub_crownCompletePair12_witness :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      ¬ G.Adj 0 1 ∧ ¬ G.Adj 1 2 ∧ ¬ G.Adj 0 2 ∧
      subIndepNum G Finset.univ = 6 ∧
      let U_L := (Finset.univ : Finset (Fin 12)).filter (fun x => 3 ≤ x.1)
      let D_23 := U_L.filter (fun x => G.Adj 1 x ∧ G.Adj 2 x ∧ ¬ G.Adj 0 x)
      let D_13 := U_L.filter (fun x => G.Adj 0 x ∧ G.Adj 2 x ∧ ¬ G.Adj 1 x)
      IsCompletePair G D_23 D_13 ∧ D_23.card = 3 ∧ D_13.card = 3 := by
  -- Twin classes factor any `cycleGraph 6` embedding through `Fin 6`, which has 7 edges ≠ 6!
  have htwin_free : ∀ i j : Fin 6,
      (∀ k : Fin 6, (cycleGraph 6).Adj i k ↔ (cycleGraph 6).Adj j k) → i = j := by decide
  have hno_c6_template : ∀ f : Fin 6 → Fin 6, Function.Injective f →
      ¬ (∀ i j : Fin 6, (crown12TemplateAdj (f i) (f j) = true) ↔ (cycleGraph 6).Adj i j) := by
    intro f hf hiff
    -- Every bijective map `Fin 6 → Fin 6` preserves the number of ordered adjacent pairs (`14 ≠ 12`)!
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hf
    let pairs_C6 := ((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).filter
      (fun p => (cycleGraph 6).Adj p.1 p.2)
    let pairs_T6 := ((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).filter
      (fun p => crown12TemplateAdj p.1 p.2 = true)
    let map2 : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => (f p.1, f p.2)
    have hinj2 : Set.InjOn map2 (pairs_C6 : Set (Fin 6 × Fin 6)) := by
      intro p _ q _ heq
      exact Prod.ext (hf (congrArg Prod.fst heq)) (hf (congrArg Prod.snd heq))
    have himg : pairs_C6.image map2 = pairs_T6 := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, pairs_C6, pairs_T6, map2]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (hiff p.1 p.2).mpr hp
      · intro hq
        obtain ⟨i, hi⟩ := hsurj q.1
        obtain ⟨j, hj⟩ := hsurj q.2
        refine ⟨(i, j), (hiff i j).mp ?_, Prod.ext hi hj⟩
        simpa [hi, hj] using hq
    have hc1 : pairs_C6.card = 12 := by decide
    have hc2 : pairs_T6.card = 14 := by decide
    have heq_c : pairs_C6.card = pairs_T6.card := by
      rw [← himg, Finset.card_image_of_injOn hinj2]
    omega
  have hfree : InducedFree (cycleGraph 6) crown12Graph := by
    refine ⟨fun emb => ?_⟩
    let f : Fin 6 → Fin 6 := fun i => crown12Class (emb i)
    have hiff : ∀ i j : Fin 6,
        (crown12TemplateAdj (f i) (f j) = true) ↔ (cycleGraph 6).Adj i j :=
      fun i j => emb.map_rel_iff
    have hfinj : Function.Injective f := by
      intro i j hij
      refine htwin_free i j (fun k => ?_)
      rw [← hiff i k, ← hiff j k, hij]
    exact hno_c6_template f hfinj hiff
  have hind_univ : subIndepNum crown12Graph Finset.univ = 6 := by
    apply le_antisymm
    · obtain ⟨I, _, hI_ind, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum crown12Graph Finset.univ
      rw [← hI_card]
      by_cases hhit23 : ∃ y ∈ I, 6 ≤ y.1 ∧ y.1 ≤ 8
      · obtain ⟨y₀, hy₀I, hy₀23⟩ := hhit23
        have hout : ∀ u ∈ I, ¬ (u.1 = 1 ∨ u.1 = 2 ∨ 9 ≤ u.1) := by
          intro u hu hbad
          have hadj_y : ∀ y u : Fin 12, (6 ≤ y.1 ∧ y.1 ≤ 8) →
              (u.1 = 1 ∨ u.1 = 2 ∨ 9 ≤ u.1) → crown12Graph.Adj y u := by decide
          have hyu := hadj_y y₀ u hy₀23 hbad
          exact hI_ind hy₀I hu (fun h => by subst h; exact crown12Graph.loopless.irrefl _ hyu) hyu
        by_cases h0 : (0 : Fin 12) ∈ I
        · have hsub4 : I ⊆ Finset.univ.filter (fun u : Fin 12 => u.1 = 0 ∨ (6 ≤ u.1 ∧ u.1 ≤ 8)) := by
            intro u hu
            have h0_n : ¬ (3 ≤ u.1 ∧ u.1 ≤ 5) := by
              intro h35
              have hadj0 : ∀ u : Fin 12, 3 ≤ u.1 ∧ u.1 ≤ 5 → crown12Graph.Adj 0 u := by decide
              have h0u := hadj0 u h35
              exact hI_ind h0 hu (fun h => by subst h; exact crown12Graph.loopless.irrefl 0 h0u) h0u
            have hu_out := hout u hu
            have hmem : ∀ u : Fin 12, ¬ (u.1 = 1 ∨ u.1 = 2 ∨ 9 ≤ u.1) →
                ¬ (3 ≤ u.1 ∧ u.1 ≤ 5) →
                u ∈ Finset.univ.filter (fun w : Fin 12 => w.1 = 0 ∨ (6 ≤ w.1 ∧ w.1 ≤ 8)) := by
              decide
            exact hmem u hu_out h0_n
          have hc4 :
              (Finset.univ.filter (fun u : Fin 12 => u.1 = 0 ∨ (6 ≤ u.1 ∧ u.1 ≤ 8))).card ≤ 6 := by
            decide
          exact (Finset.card_le_card hsub4).trans hc4
        · have hsub6 : I ⊆ Finset.univ.filter (fun u : Fin 12 => 3 ≤ u.1 ∧ u.1 ≤ 8) := by
            intro u hu
            have hu_ne0 : u ≠ 0 := fun h => h0 (h ▸ hu)
            have hu_out := hout u hu
            have hmem : ∀ u : Fin 12, u ≠ 0 → ¬ (u.1 = 1 ∨ u.1 = 2 ∨ 9 ≤ u.1) →
                u ∈ Finset.univ.filter (fun w : Fin 12 => 3 ≤ w.1 ∧ w.1 ≤ 8) := by decide
            exact hmem u hu_ne0 hu_out
          have hc6 : (Finset.univ.filter (fun u : Fin 12 => 3 ≤ u.1 ∧ u.1 ≤ 8)).card = 6 := by
            decide
          exact (Finset.card_le_card hsub6).trans hc6.le
      · push Not at hhit23
        let clq6 : Fin 12 → Fin 6 := fun u =>
          if u.1 = 0 ∨ u.1 = 3 then ⟨0, by decide⟩
          else if u.1 = 1 ∨ u.1 = 4 then ⟨1, by decide⟩
          else if u.1 = 5 then ⟨2, by decide⟩
          else if u.1 = 2 ∨ u.1 = 9 then ⟨3, by decide⟩
          else if u.1 = 10 then ⟨4, by decide⟩
          else ⟨5, by decide⟩
        have hclq_adj : ∀ x y : Fin 12, (6 ≤ x.1 → 8 < x.1) → (6 ≤ y.1 → 8 < y.1) →
            x ≠ y → clq6 x = clq6 y → crown12Graph.Adj x y := by decide
        have hinj : Set.InjOn clq6 (I : Set (Fin 12)) := by
          intro x hx y hy hc
          by_contra hne
          exact hI_ind hx hy hne (hclq_adj x y (hhit23 x hx) (hhit23 y hy) hne hc)
        calc I.card = (I.image clq6).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 6 := by simp
    · let I6 : Finset (Fin 12) := Finset.univ.filter (fun u => 3 ≤ u.1 ∧ u.1 ≤ 8)
      have hind : crown12Graph.IsIndepSet (I6 : Set (Fin 12)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hle := card_le_subIndepNum_of_subset (Finset.subset_univ I6) hind
      have hc : I6.card = 6 := by decide
      omega
  let U_L := (Finset.univ : Finset (Fin 12)).filter (fun x => 3 ≤ x.1)
  let D_23 := U_L.filter (fun x => crown12Graph.Adj 1 x ∧ crown12Graph.Adj 2 x ∧ ¬ crown12Graph.Adj 0 x)
  let D_13 := U_L.filter (fun x => crown12Graph.Adj 0 x ∧ crown12Graph.Adj 2 x ∧ ¬ crown12Graph.Adj 1 x)
  have hcp : IsCompletePair crown12Graph D_23 D_13 := by
    refine ⟨by decide, fun y hy w hw => ?_⟩
    revert y w hy hw; decide
  exact ⟨crown12Graph, instDecidableCrown12Adj, hfree, by decide, by decide, by decide,
    hind_univ, hcp, by decide, by decide⟩

end TruthMines.ErdosHajnal
