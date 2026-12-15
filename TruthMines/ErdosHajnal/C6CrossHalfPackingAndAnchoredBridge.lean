/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6HighCoveragePackingAndTwoBallCoupling

/-!
# Cross-Half `((15 * a) / 16 + 1)`-Packings, Zero-`5`-Hole Canonical `(z_R, u₀)`-Anchored Primal Bridge Sperner/Mirsky Extraction, and Dual `+2` Clique-Jump Hub Forcing for Single-Forbidden `C_6`

This module attacks Wall 3 (upgrading forced cross-half edges and non-edges on single-layer
distance-`2` midpoint splits into multiplicative independence drops or anchored Sperner / `+2`
clique jumps):

1. **Universal `3 / 4`-Covering `((15 * a) / 16 + 1)`-Packings Across All Four Active Cross-Halves**
   (`activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure`):
   * Applies `greedy_highCoverage_indepDrop_or_disjoint_indepPacking` (`Q = 4`,
     `k = (15 * a) / 16 + 1`) to any active cross-half `U_act ⊆ W` satisfying
     `3 * W.card < 64 * U_act.card` (covering primal `U_left_act` `5 / 32`, primal `U_right_act`
     `9 / 64`, dual `U_left₀_act` `5 / 64`, and dual `U_right₀_act` `3 / 64`). Either the `1 / 4`
     residual closes `W` immediately under unchanged `hE_pivot` (`W.card < 86 * U_rem.card ≤ 128 * U_rem.card`),
     or `U_act` packs disjoint `((15 * a) / 16 + 1)`-independent blocks covering
     `3 * U_act.card < 4 * |⋃ J|` (`9 * W.card < 256 * |⋃ J|`).
2. **Bipartite Cross-Half `((7 * a) / 16 + 1)` Complete Pairs, Cross-Bridge Pivot Pinning, &
   Quadratic Non-Edge Dichotomy**
   (`crossHalf_nearMax15_completePair_or_quadraticNonedges_of_inducedFree_cycleGraph_six`,
   `bipartite_crossHalf_hubPinning_or_quadraticNonEdges_of_inducedFree_cycleGraph_six`):
   * Between any disjoint `((15 * a) / 16 + 1)`-independent blocks `J_L u, J_R v ⊆ W`, proves
     `(7 * a) / 8 + 1 ≤ bipEdges G (J_L u) (J_R v)` whenever `subIndepNum G W ≤ a`, and proves for
     **all** `a : ℕ` under `InducedFree (cycleGraph 6) G` that either `(J_L u, J_R v)` contains an
     exact `((7 * a) / 16 + 1) × ((7 * a) / 16 + 1)` complete pair or
     `((15 * a) / 16 + 1) ^ 2 < 36 * bipNonedges G (J_L u) (J_R v)`.
   * Across any `T_L × T_R` bipartite grid of disjoint `((15 * a) / 16 + 1)`-blocks (`1 ≤ D_q`),
     either pins a cross-bridge pivot `z_R ∈ U_right_act` whose left-half neighborhood
     `F_L := U_left_act.filter (fun z => G.Adj z_R z)` satisfies
     `49 * |⋃ J_L| < 256 * D_q * F_L.card` and `1 + subCliqueNum G F_L ≤ subCliqueNum G W`, or
     forces `(D_q - 1) * |⋃ J_L| * |⋃ J_R| < 36 * D_q * bipNonedges G (⋃ J_L) (⋃ J_R)`.
3. **Zero-`5`-Hole Canonical `(z_R, u₀)`-Anchored Primal Bridge Sperner/Mirsky Extraction & Dual
   `+2` Clique-Jump Hub Forcing**
   (`primal_crossBridge_canonicalNonEdge_sperner_and_mirsky_of_inducedFree_cycleGraph_six`,
   `dual_activeLeft_coSparse_closes_or_twoPlusClique_hub_of_inducedFree_cycleGraph_six`,
   `anchoredCrossBridge10_fiveHole_witness`):
   * Identifies the canonical non-edge `(z_R, u₀)` on `U_br := insert u₀ (insert z_R (Y_left ∪ F_L)) ⊆ U'`
     whose private neighborhoods are **identically `Y_left` and `F_L`**, unlocking Sperner chain-drops
     `subIndepNum G F_{≥ d₀} + d₀ ≤ subIndepNum G U'` and Mirsky clique bounds
     `F_+.card ≤ Δ * subCliqueNum G F_+` with **zero `5`-hole-free assumption** on `B_2({u₀})`
     (certified on a `Fin 10` BFS `2`-ball containing an induced `C_5`!).
   * On dual `U_left₀_act ⊆ U ⊆ W` (`4916 * D_star ≤ W.card`, `5 * W.card < 64 * U_left₀_act.card`,
     `∀ z ∈ U_left₀_act, G.Adj r_star z`), `< 1 / 48` co-sparsity holds automatically, either
     closing `W` via `(7 / 8)`-drop under unchanged `hE_pivot` or pinning `x_L ∈ U_left₀_act` with
     `45 * W.card < 65536 * N_L.card` (`W.card < 1457 * N_L.card`), `7 * a < 8 * subIndepNum G N_L`,
     and **`2 + subCliqueNum G N_L ≤ subCliqueNum G U`**.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Universal `3 / 4`-Covering `((15 * a) / 16 + 1)`-Packings & Cross-Half Bipartite Grid -/

section ClassicalCrossHalfAndBridgeSection

open Classical

/-- **Universal `3 / 4`-Covering `((15 * a) / 16 + 1)`-Independent Packing Across Any Active Cross-Half**:
For any active cross-half `U_act ⊆ W` satisfying `3 * W.card < 64 * U_act.card` (`1 ≤ W.card`,
`1 ≤ a`, `subIndepNum G W = a`, `0 < c`, `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`),
packing `((15 * a) / 16 + 1)`-independent sets at coverage ratio `Q = 4` yields **either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ U_rem ⊆ U_act, U_rem.Nonempty ∧ U_rem.card < W.card ∧ W.card < 86 * U_rem.card ∧ 16 * subIndepNum G U_rem ≤ 15 * a`
   closing `(W.card : ℝ) ^ c * (subIndepNum G U_rem : ℝ) ^ E ≤ (U_rem.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
2. **`3 / 4`-Covering Disjoint `((15 * a) / 16 + 1)`-Independent Packing Inside `U_act`**:
   `∃ (T : ℕ) (J : Fin T → Finset V)` (`1 ≤ T`) pairwise-disjoint inside `U_act` with
   `3 * U_act.card < 4 * (Finset.univ.biUnion J).card` and
   `9 * W.card < 256 * (Finset.univ.biUnion J).card`. -/
theorem activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_act : Finset V} {a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_pos : 1 ≤ W.card)
    (ha_pos : 1 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hU_W : U_act ⊆ W)
    (h3_64 : 3 * W.card < 64 * U_act.card) :
    (∃ U_rem ⊆ U_act, U_rem.Nonempty ∧ U_rem.card < W.card ∧ W.card < 86 * U_rem.card ∧
      16 * subIndepNum G U_rem ≤ 15 * a ∧
      (W.card : ℝ) ^ c * (subIndepNum G U_rem : ℝ) ^ E ≤
        (U_rem.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ (T : ℕ) (J : Fin T → Finset V),
      1 ≤ T ∧
      ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J ∧
      3 * U_act.card < 4 * (Finset.univ.biUnion J).card ∧
      9 * W.card < 256 * (Finset.univ.biUnion J).card ∧
      ∀ t : Fin T,
        J t ⊆ U_act ∧ G.IsIndepSet ((J t) : Set V) ∧
        (J t).card = (15 * a) / 16 + 1) := by
  have hU_pos : 1 ≤ U_act.card := by omega
  let k_15 := (15 * a) / 16 + 1
  rcases greedy_highCoverage_indepDrop_or_disjoint_indepPacking G hU_pos
      (Q := 4) (k := k_15) (by decide) (by dsimp only [k_15]; omega) with
    ⟨U_rem, hUrem_U, hUrem_ne, hU_4Urem, hUrem_ind⟩ |
    ⟨T, J, hT_pos, hJ_disj, h3U_4J, hJ_props⟩
  · left
    have hUrem_W : U_rem ⊆ W := hUrem_U.trans hU_W
    have h16_15 : 16 * subIndepNum G U_rem ≤ 15 * a := by
      change subIndepNum G U_rem ≤ (15 * a) / 16 + 1 - 1 at hUrem_ind
      omega
    have hlt_W : U_rem.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hUrem_W) (fun heq => ?_)
      have h_eq : U_rem = W := Finset.eq_of_subset_of_card_le hUrem_W heq.ge
      rw [h_eq, hW_ind] at h16_15; omega
    have hdropW : 16 * subIndepNum G U_rem ≤ 15 * subIndepNum G W := by rwa [hW_ind]
    have hE_128 : (c * Real.log (1 / (1 / 128 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
      have heq : (1 / (1 / 128 : ℝ)) = 128 := by norm_num
      rwa [heq]
    have hbig_r : (1 / 128 : ℝ) * (W.card : ℝ) ≤ (U_rem.card : ℝ) := by
      have : (W.card : ℝ) ≤ 128 * (U_rem.card : ℝ) := by exact_mod_cast (by omega : W.card ≤ 128 * U_rem.card)
      linarith
    have hdrop_r : (subIndepNum G U_rem : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum G W : ℝ) := by
      have : (16 : ℝ) * (subIndepNum G U_rem : ℝ) ≤ 15 * (subIndepNum G W : ℝ) := by
        exact_mod_cast hdropW
      linarith
    have hpot := linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_128 hbig_r hdrop_r
    rw [hW_ind] at hpot
    exact ⟨U_rem, hUrem_U, hUrem_ne, hlt_W, by omega, h16_15, hpot⟩
  · right
    exact ⟨T, J, hT_pos, hJ_disj, h3U_4J, by omega, hJ_props⟩

/-- **Cross-Half `((15 * a) / 16 + 1)`-Block Minimum Cross-Edges & `((7 * a) / 16 + 1)` Complete-Pair
vs. Quadratic Non-Edges**:
For any disjoint `((15 * a) / 16 + 1)`-independent sets `J₁, J₂ : Finset V`:
1. Whenever `J₁ ⊆ W`, `J₂ ⊆ W`, and `subIndepNum G W ≤ a`, cross-edges satisfy
   **`(7 * a) / 8 + 1 ≤ ∑ x ∈ J₁, (J₂.filter (fun y => G.Adj x y)).card`**, and
2. For **every** `a : ℕ` (with zero `subIndepNum` bound), if `InducedFree (cycleGraph 6) G`, then
   **either** `(J₁, J₂)` contains an exact `((7 * a) / 16 + 1) × ((7 * a) / 16 + 1)` complete pair
   `IsCompletePair G A' B'`, **or** `((15 * a) / 16 + 1) ^ 2 < 36 * bipNonedges G J₁ J₂`. -/
theorem crossHalf_nearMax15_completePair_or_quadraticNonedges_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W J₁ J₂ : Finset V} {a : ℕ}
    (hdisj : Disjoint J₁ J₂)
    (hJ₁_ind : G.IsIndepSet (J₁ : Set V))
    (hJ₂_ind : G.IsIndepSet (J₂ : Set V))
    (hJ₁_card : J₁.card = (15 * a) / 16 + 1)
    (hJ₂_card : J₂.card = (15 * a) / 16 + 1) :
    ((J₁ ⊆ W → J₂ ⊆ W → subIndepNum G W ≤ a →
        (7 * a) / 8 + 1 ≤ ∑ x ∈ J₁, (J₂.filter (fun y => G.Adj x y)).card)) ∧
    ((∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
        (7 * a) / 16 + 1 ≤ A'.card ∧ (7 * a) / 16 + 1 ≤ B'.card ∧ IsCompletePair G A' B') ∨
     ((15 * a) / 16 + 1) ^ 2 < 36 * bipNonedges G J₁ J₂) := by
  refine ⟨?_, ?_⟩
  · intro hJ₁_W hJ₂_W hW_ind
    let J₁_iso := J₁.filter (fun x => ∀ y ∈ J₂, ¬ G.Adj x y)
    let J₁_act := J₁.filter (fun x => ¬ (∀ y ∈ J₂, ¬ G.Adj x y))
    have hpart₁ : J₁_iso.card + J₁_act.card = J₁.card :=
      Finset.card_filter_add_card_filter_not _
    have hdisj_iso : Disjoint J₁_iso J₂ := hdisj.mono_left (Finset.filter_subset _ J₁)
    have hind_union : G.IsIndepSet (((J₁_iso ∪ J₂ : Finset V)) : Set V) := by
      intro x hx y hy hne
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
        rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hJ₁_ind (Finset.filter_subset _ J₁ hx1) (Finset.filter_subset _ J₁ hy1) hne
      · exact (Finset.mem_filter.mp hx1).2 y hy2
      · exact fun h => (Finset.mem_filter.mp hy1).2 x hx2 h.symm
      · exact hJ₂_ind hx2 hy2 hne
    have hunion_le : (J₁_iso ∪ J₂).card ≤ a :=
      (card_le_subIndepNum_of_subset
        (Finset.union_subset ((Finset.filter_subset _ J₁).trans hJ₁_W) hJ₂_W)
        hind_union).trans hW_ind
    rw [Finset.card_union_of_disjoint hdisj_iso] at hunion_le
    have hact_le_edges : J₁_act.card ≤ ∑ x ∈ J₁, (J₂.filter (fun y => G.Adj x y)).card := by
      calc J₁_act.card
          = ∑ _x ∈ J₁_act, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ J₁_act, (J₂.filter (fun y => G.Adj x y)).card := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have hnot := (Finset.mem_filter.mp hx).2
            push Not at hnot
            obtain ⟨y, hyJ₂, hadj⟩ := hnot
            exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyJ₂, hadj⟩⟩
        _ ≤ ∑ x ∈ J₁, (J₂.filter (fun y => G.Adj x y)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ J₁)
    omega
  · by_cases hcp :
        ∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
          (7 * a) / 16 + 1 ≤ A'.card ∧ (7 * a) / 16 + 1 ≤ B'.card ∧ IsCompletePair G A' B'
    · exact Or.inl hcp
    · right
      by_contra hnot
      have hsp : 6 ^ 2 * bipNonedges G J₁ J₂ ≤ J₁.card * J₂.card := by
        rw [hJ₁_card, hJ₂_card]
        have hle : 36 * bipNonedges G J₁ J₂ ≤ ((15 * a) / 16 + 1) ^ 2 := Nat.le_of_not_lt hnot
        calc 6 ^ 2 * bipNonedges G J₁ J₂
            = 36 * bipNonedges G J₁ J₂ := by ring
          _ ≤ ((15 * a) / 16 + 1) ^ 2 := hle
          _ = ((15 * a) / 16 + 1) * ((15 * a) / 16 + 1) := sq _
      have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (by rw [hJ₁_card]; omega)
      have hJ₂_ne : J₂.Nonempty := Finset.card_pos.mp (by rw [hJ₂_card]; omega)
      obtain ⟨A', hA', B', hB', _, _, hA_gt, hB_gt, hcomp⟩ :=
        exists_highFraction_completePair_of_sparse_nonedges_indepSets_of_inducedFree_cycleGraph_six
          hfree (m := 6) (by decide : 4 ≤ 6) hdisj hJ₁_ind hJ₂_ind hJ₁_ne hJ₂_ne hsp
      rw [hJ₁_card] at hA_gt
      rw [hJ₂_card] at hB_gt
      exact hcp ⟨A', hA', B', hB', by omega, by omega, hcomp⟩

/-- **Bipartite Cross-Half `T_L × T_R` Grid Bridge-Pivot Pinning vs. Quadratic Cross-Non-Edges**:
Let `J_L : Fin T_L → Finset V` inside `U_L ⊆ W` and `J_R : Fin T_R → Finset V` inside `U_R ⊆ W`
(`Disjoint U_L U_R`, `1 ≤ T_L`, `1 ≤ T_R`, `1 ≤ D_q`) be pairwise-disjoint families of
`((15 * a) / 16 + 1)`-independent sets in an `InducedFree (cycleGraph 6)` graph `G`. Then **either**:
1. **Cross-Bridge Pivot Pinning (`z_R ∈ U_R` into `U_L`)**:
   `∃ (v₀ : Fin T_R) (z_R : V)` with `z_R ∈ J_R v₀ ⊆ U_R` such that the left-half bridge fiber
   `F_L := U_L.filter (fun z => G.Adj z_R z)` satisfies
   **`49 * (Finset.univ.biUnion J_L).card < 256 * D_q * F_L.card`** and
   **`1 + subCliqueNum G F_L ≤ subCliqueNum G W`**, **or**
2. **Macroscopic Cross-Half Non-Edge Density (`> (D_q - 1) / (36 * D_q)`)**:
   `(D_q - 1) * (Finset.univ.biUnion J_L).card * (Finset.univ.biUnion J_R).card ≤ 36 * D_q * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R)`. -/
theorem bipartite_crossHalf_hubPinning_or_quadraticNonEdges_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_L U_R : Finset V} {a T_L T_R D_q : ℕ}
    {J_L : Fin T_L → Finset V} {J_R : Fin T_R → Finset V}
    (hTL_pos : 1 ≤ T_L) (_hTR_pos : 1 ≤ T_R) (hDq_pos : 1 ≤ D_q)
    (hUL_W : U_L ⊆ W) (hUR_W : U_R ⊆ W) (hdisj_LR : Disjoint U_L U_R)
    (hJL_sub : ∀ u : Fin T_L, J_L u ⊆ U_L)
    (hJR_sub : ∀ v : Fin T_R, J_R v ⊆ U_R)
    (hJL_disj : ((Finset.univ : Finset (Fin T_L)) : Set (Fin T_L)).PairwiseDisjoint J_L)
    (hJR_disj : ((Finset.univ : Finset (Fin T_R)) : Set (Fin T_R)).PairwiseDisjoint J_R)
    (hJL_ind : ∀ u : Fin T_L, G.IsIndepSet ((J_L u) : Set V))
    (hJR_ind : ∀ v : Fin T_R, G.IsIndepSet ((J_R v) : Set V))
    (hJL_card : ∀ u : Fin T_L, (J_L u).card = (15 * a) / 16 + 1)
    (hJR_card : ∀ v : Fin T_R, (J_R v).card = (15 * a) / 16 + 1) :
    (∃ (v₀ : Fin T_R) (z_R : V),
      z_R ∈ J_R v₀ ∧
      let F_L := U_L.filter (fun z => G.Adj z_R z)
      49 * (Finset.univ.biUnion J_L).card < 256 * D_q * F_L.card ∧
      1 + subCliqueNum G F_L ≤ subCliqueNum G W) ∨
    (D_q - 1) * (Finset.univ.biUnion J_L).card * (Finset.univ.biUnion J_R).card ≤
      36 * D_q * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R) := by
  let k_15 := (15 * a) / 16 + 1
  let s_7 := (7 * a) / 16 + 1
  have h7_lt_16 : 7 * k_15 < 16 * s_7 := by
    dsimp only [k_15, s_7]
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · decide
    · have hk_le : (15 * a) / 16 + 1 ≤ a := Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (by omega))
      have hs_gt : 7 * a < 16 * ((7 * a) / 16 + 1) := by
        have h1 := Nat.div_add_mod (7 * a) 16
        have h2 := Nat.mod_lt (7 * a) (by decide : 0 < 16)
        omega
      nlinarith
  let grid := (Finset.univ : Finset (Fin T_L)) ×ˢ (Finset.univ : Finset (Fin T_R))
  let HasCP : Fin T_L → Fin T_R → Prop := fun u v =>
    ∃ A' ⊆ J_L u, ∃ B' ⊆ J_R v, s_7 ≤ A'.card ∧ s_7 ≤ B'.card ∧ IsCompletePair G A' B'
  let goodPairs := grid.filter (fun p => HasCP p.1 p.2)
  let badPairs := grid.filter (fun p => ¬ HasCP p.1 p.2)
  have hgrid_card : grid.card = T_L * T_R := by
    dsimp only [grid]
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hpart_grid : goodPairs.card + badPairs.card = T_L * T_R := by
    rw [← hgrid_card]
    exact Finset.card_filter_add_card_filter_not _
  have hbiL_card : (Finset.univ.biUnion J_L).card = T_L * k_15 := by
    rw [Finset.card_biUnion hJL_disj]
    calc ∑ u : Fin T_L, (J_L u).card
        = ∑ _u : Fin T_L, k_15 := Finset.sum_congr rfl (fun u _ => hJL_card u)
      _ = T_L * k_15 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hbiR_card : (Finset.univ.biUnion J_R).card = T_R * k_15 := by
    rw [Finset.card_biUnion hJR_disj]
    calc ∑ v : Fin T_R, (J_R v).card
        = ∑ _v : Fin T_R, k_15 := Finset.sum_congr rfl (fun v _ => hJR_card v)
      _ = T_R * k_15 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  by_cases hgood_dense : T_L * T_R < D_q * goodPairs.card
  · left
    let N_L : Fin T_R → Finset (Fin T_L) :=
      fun v => Finset.univ.filter (fun u => HasCP u v)
    have hgood_sum : goodPairs.card = ∑ v : Fin T_R, (N_L v).card := by
      have hbij :
          goodPairs =
            (Finset.univ : Finset (Fin T_R)).biUnion
              (fun v => (N_L v).image (fun u => (u, v))) := by
        ext ⟨u, v⟩
        simp only [goodPairs, grid, N_L, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨v, u, h, rfl, rfl⟩
        · rintro ⟨v', u', h, rfl, rfl⟩; exact h
      rw [hbij, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr (fun p hp1 hp2 => ?_)
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have hex_v₀ : ∃ v₀ : Fin T_R, T_L < D_q * (N_L v₀).card := by
      by_contra hno
      push Not at hno
      have hle : D_q * goodPairs.card ≤ T_L * T_R := by
        rw [hgood_sum, Finset.mul_sum]
        calc ∑ v : Fin T_R, D_q * (N_L v).card
            ≤ ∑ _v : Fin T_R, T_L := Finset.sum_le_sum (fun v _ => hno v)
          _ = T_R * T_L := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ = T_L * T_R := mul_comm _ _
      omega
    obtain ⟨v₀, hv₀_gt⟩ := hex_v₀
    have hNL_pos : 1 ≤ (N_L v₀).card := by
      by_contra h0
      have h0' : (N_L v₀).card = 0 := by omega
      rw [h0', mul_zero] at hv₀_gt; omega
    have hex_cp : ∀ u : Fin T_L,
        ∃ A_u B_u : Finset V,
          (u ∈ N_L v₀ →
            A_u ⊆ J_L u ∧ B_u ⊆ J_R v₀ ∧ s_7 ≤ A_u.card ∧ s_7 ≤ B_u.card ∧
            IsCompletePair G A_u B_u) := by
      intro u
      by_cases hu : u ∈ N_L v₀
      · obtain ⟨A', hA', B', hB', hAc, hBc, hcp⟩ := (Finset.mem_filter.mp hu).2
        exact ⟨A', B', fun _ => ⟨hA', hB', hAc, hBc, hcp⟩⟩
      · exact ⟨∅, ∅, fun h => False.elim (hu h)⟩
    choose A_sub B_sub hpair using hex_cp
    have hdouble :
        ∑ y ∈ J_R v₀, ((N_L v₀).filter (fun u => y ∈ B_sub u)).card =
          ∑ u ∈ N_L v₀, (B_sub u).card := by
      calc ∑ y ∈ J_R v₀, ((N_L v₀).filter (fun u => y ∈ B_sub u)).card
          = ∑ y ∈ J_R v₀, ∑ u ∈ N_L v₀, (if y ∈ B_sub u then 1 else 0) := by
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [Finset.card_filter]
        _ = ∑ u ∈ N_L v₀, ∑ y ∈ J_R v₀, (if y ∈ B_sub u then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ u ∈ N_L v₀, (B_sub u).card := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hpair u hu).2.1]
    have hex_zR :
        ∃ z_R ∈ J_R v₀,
          7 * (N_L v₀).card < 16 * ((N_L v₀).filter (fun u => z_R ∈ B_sub u)).card := by
      by_contra hno
      push Not at hno
      have hupper :
          16 * (∑ y ∈ J_R v₀, ((N_L v₀).filter (fun u => y ∈ B_sub u)).card) ≤
            7 * k_15 * (N_L v₀).card := by
        calc 16 * (∑ y ∈ J_R v₀, ((N_L v₀).filter (fun u => y ∈ B_sub u)).card)
            = ∑ y ∈ J_R v₀, 16 * ((N_L v₀).filter (fun u => y ∈ B_sub u)).card :=
                Finset.mul_sum _ _ _
          _ ≤ ∑ _y ∈ J_R v₀, 7 * (N_L v₀).card := Finset.sum_le_sum hno
          _ = 7 * k_15 * (N_L v₀).card := by
                rw [Finset.sum_const, hJR_card v₀, smul_eq_mul]; ring
      have hlower :
          16 * s_7 * (N_L v₀).card ≤ 16 * (∑ u ∈ N_L v₀, (B_sub u).card) := by
        have h1 : (N_L v₀).card * s_7 ≤ ∑ u ∈ N_L v₀, (B_sub u).card := by
          calc (N_L v₀).card * s_7
              = ∑ _u ∈ N_L v₀, s_7 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ N_L v₀, (B_sub u).card :=
                Finset.sum_le_sum (fun u hu => (hpair u hu).2.2.2.1)
        calc 16 * s_7 * (N_L v₀).card = 16 * ((N_L v₀).card * s_7) := by ring
          _ ≤ 16 * (∑ u ∈ N_L v₀, (B_sub u).card) := Nat.mul_le_mul_left 16 h1
      have hstrict : 7 * k_15 * (N_L v₀).card < 16 * s_7 * (N_L v₀).card :=
        Nat.mul_lt_mul_of_pos_right h7_lt_16 hNL_pos
      rw [hdouble] at hupper
      omega
    obtain ⟨z_R, hzR, hzR_gt⟩ := hex_zR
    let S_L := (N_L v₀).filter (fun u => z_R ∈ B_sub u)
    let F_L := U_L.filter (fun z => G.Adj z_R z)
    have h7TL_lt : 7 * T_L < 16 * D_q * S_L.card := by
      calc 7 * T_L < 7 * (D_q * (N_L v₀).card) :=
            Nat.mul_lt_mul_of_pos_left hv₀_gt (by decide : 0 < 7)
        _ = D_q * (7 * (N_L v₀).card) := by ring
        _ < D_q * (16 * S_L.card) := Nat.mul_lt_mul_of_pos_left hzR_gt hDq_pos
        _ = 16 * D_q * S_L.card := by ring
    have hdisj_A : (S_L : Set (Fin T_L)).PairwiseDisjoint A_sub := by
      intro u₁ hu₁ u₂ hu₂ hne
      exact (hJL_disj (Finset.mem_univ u₁) (Finset.mem_univ u₂) hne).mono
        (hpair u₁ (Finset.mem_filter.mp hu₁).1).1
        (hpair u₂ (Finset.mem_filter.mp hu₂).1).1
    have hsub_FL : S_L.biUnion A_sub ⊆ F_L := by
      refine Finset.biUnion_subset.mpr (fun u hu x hx => ?_)
      obtain ⟨huNL, hzR_Bu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hAu, _, _, _, _, hadj⟩ := hpair u huNL
      exact Finset.mem_filter.mpr ⟨hJL_sub u (hAu hx), (hadj x hx z_R hzR_Bu).symm⟩
    have hFL_ge : S_L.card * s_7 ≤ F_L.card := by
      calc S_L.card * s_7
          = ∑ _u ∈ S_L, s_7 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ S_L, (A_sub u).card :=
            Finset.sum_le_sum (fun u hu => (hpair u (Finset.mem_filter.mp hu).1).2.2.1)
        _ = (S_L.biUnion A_sub).card := (Finset.card_biUnion hdisj_A).symm
        _ ≤ F_L.card := Finset.card_le_card hsub_FL
    have h49_256 : 49 * (Finset.univ.biUnion J_L).card < 256 * D_q * F_L.card := by
      rw [hbiL_card]
      calc 49 * (T_L * k_15)
          = (7 * T_L) * (7 * k_15) := by ring
        _ < (16 * D_q * S_L.card) * (16 * s_7) := Nat.mul_lt_mul'' h7TL_lt h7_lt_16
        _ = 256 * D_q * (S_L.card * s_7) := by ring
        _ ≤ 256 * D_q * F_L.card := Nat.mul_le_mul_left (256 * D_q) hFL_ge
    have hzR_W : z_R ∈ W := hUR_W (hJR_sub v₀ hzR)
    have hFL_W : F_L ⊆ W := (Finset.filter_subset _ U_L).trans hUL_W
    have hclq_FL : 1 + subCliqueNum G F_L ≤ subCliqueNum G W := by
      obtain ⟨C, hC_FL, hC_clq, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G F_L
      have hzR_not_C : z_R ∉ C :=
        fun h => G.loopless.irrefl z_R (Finset.mem_filter.mp (hC_FL h)).2
      have hins_W : insert z_R C ⊆ W :=
        Finset.insert_subset_iff.mpr ⟨hzR_W, hC_FL.trans hFL_W⟩
      have hins_clq : G.IsClique ((insert z_R C : Finset V) : Set V) := by
        intro y₁ hy₁ y₂ hy₂ hne
        rcases Finset.mem_insert.mp hy₁ with rfl | hy₁C <;>
          rcases Finset.mem_insert.mp hy₂ with rfl | hy₂C
        · exact (hne rfl).elim
        · exact (Finset.mem_filter.mp (hC_FL hy₂C)).2
        · exact (Finset.mem_filter.mp (hC_FL hy₁C)).2.symm
        · exact hC_clq hy₁C hy₂C hne
      have hle := card_le_subCliqueNum_of_subset hins_W hins_clq
      rw [Finset.card_insert_of_notMem hzR_not_C, hC_card] at hle
      omega
    exact ⟨v₀, z_R, hzR, h49_256, hclq_FL⟩
  · right
    have hDq_bad : (D_q - 1) * (T_L * T_R) ≤ D_q * badPairs.card := by
      have hle : D_q * goodPairs.card ≤ T_L * T_R := Nat.le_of_not_lt hgood_dense
      have hmul : D_q * goodPairs.card + D_q * badPairs.card = D_q * (T_L * T_R) := by
        rw [← mul_add, hpart_grid]
      have hsub : (D_q - 1) * (T_L * T_R) + T_L * T_R = D_q * (T_L * T_R) := by
        have h1 : (D_q - 1) + 1 = D_q := by omega
        calc (D_q - 1) * (T_L * T_R) + T_L * T_R
            = ((D_q - 1) + 1) * (T_L * T_R) := by ring
          _ = D_q * (T_L * T_R) := by rw [h1]
      omega
    have hbad_quad : ∀ p ∈ badPairs, k_15 ^ 2 ≤ 36 * bipNonedges G (J_L p.1) (J_R p.2) := by
      intro p hp
      have hnot_cp : ¬ HasCP p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hdisj_p : Disjoint (J_L p.1) (J_R p.2) :=
        hdisj_LR.mono (hJL_sub p.1) (hJR_sub p.2)
      obtain ⟨_, hcp_or_quad⟩ :=
        crossHalf_nearMax15_completePair_or_quadraticNonedges_of_inducedFree_cycleGraph_six
          (W := W) hfree hdisj_p (hJL_ind p.1) (hJR_ind p.2) (hJL_card p.1) (hJR_card p.2)
      rcases hcp_or_quad with hcp | hquad
      · exact False.elim (hnot_cp hcp)
      · exact hquad.le
    have hsum_non :
        ∑ p ∈ grid, bipNonedges G (J_L p.1) (J_R p.2) =
          bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R) := by
      dsimp only [bipNonedges, grid]
      rw [Finset.sum_product, Finset.sum_biUnion hJL_disj]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hdisj_f :
          ((Finset.univ : Finset (Fin T_R)) : Set (Fin T_R)).PairwiseDisjoint
            (fun v => (J_R v).filter (fun y => ¬ G.Adj x y)) := by
        intro v₁ hv₁ v₂ hv₂ hne
        exact (hJR_disj hv₁ hv₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.filter_biUnion, Finset.card_biUnion hdisj_f]
    have hbad_sum :
        badPairs.card * k_15 ^ 2 ≤
          36 * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R) := by
      rw [← hsum_non]
      calc badPairs.card * k_15 ^ 2
          = ∑ _p ∈ badPairs, k_15 ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ badPairs, 36 * bipNonedges G (J_L p.1) (J_R p.2) :=
            Finset.sum_le_sum hbad_quad
        _ ≤ ∑ p ∈ grid, 36 * bipNonedges G (J_L p.1) (J_R p.2) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ grid)
        _ = 36 * ∑ p ∈ grid, bipNonedges G (J_L p.1) (J_R p.2) :=
            (Finset.mul_sum _ _ _).symm
    rw [hbiL_card, hbiR_card]
    calc (D_q - 1) * (T_L * k_15) * (T_R * k_15)
        = ((D_q - 1) * (T_L * T_R)) * k_15 ^ 2 := by ring
      _ ≤ (D_q * badPairs.card) * k_15 ^ 2 := Nat.mul_le_mul_right _ hDq_bad
      _ = D_q * (badPairs.card * k_15 ^ 2) := by ring
      _ ≤ D_q * (36 * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R)) :=
          Nat.mul_le_mul_left D_q hbad_sum
      _ = 36 * D_q * bipNonedges G (Finset.univ.biUnion J_L) (Finset.univ.biUnion J_R) := by ring

/-! ## Part 2: Zero-`5`-Hole Canonical `(z_R, u₀)`-Anchored Primal Bridge & Dual `+2` Clique-Jump Hub -/

/-- **Zero-`5`-Hole Canonical `(z_R, u₀)`-Anchored Cross-Bridge Sperner & Mirsky Extraction on Primal `L_2(u₀)`**:
Let `u₀ ∈ U'`, `Y_left ⊆ bfsLayer G U' {u₀} 1` (`Y_left.Nonempty`), `U_left_act ⊆ bfsLayer G U' {u₀} 2`,
and `z_R ∈ U_right` with `U_right ⊆ bfsLayer G U' {u₀} 2` and `IsAnticompletePair G Y_left U_right`
in an `InducedFree (cycleGraph 6)` graph `G`. Setting `F_L := U_left_act.filter (fun z => G.Adj z_R z)`
and `U_br := insert u₀ (insert z_R (Y_left ∪ F_L))`:
1. `U_br ⊆ U'`, `z_R ≠ u₀`, `¬ G.Adj z_R u₀`, and the private neighborhoods across `(z_R, u₀)`
   inside `U_br` are **identically `Y_left` and `F_L`**:
   `U_br.filter (fun y => y ≠ z_R ∧ y ≠ u₀ ∧ ¬ G.Adj z_R y ∧ G.Adj u₀ y) = Y_left` and
   `U_br.filter (fun z => z ≠ z_R ∧ z ≠ u₀ ∧ G.Adj z_R z ∧ ¬ G.Adj u₀ z) = F_L`,
2. With **zero `5`-hole-free hypothesis on `B_2({u₀})`**, setting `k := subIndepNum G Y_left`
   (`1 ≤ k`), there exists an injective `k`-independent probe `I : Fin k → V` inside `Y_left`
   partitioning `F_L = F_0 ∪ F_+` (`Disjoint F_0 F_+`) with
   `F_0 := F_L.filter (fun z => ¬ (probeNonNbrs G I z).Nonempty)` and
   `F_+ := F_L.filter (fun z => (probeNonNbrs G I z).Nonempty)` such that:
   * `IsCompletePair G (Finset.univ.image I) F_0` and `1 + subCliqueNum G F_0 ≤ subCliqueNum G U'`,
   * `1 + subCliqueNum G F_L ≤ subCliqueNum G U'` and `subIndepNum G F_+ + 1 ≤ subIndepNum G U'`,
   * For **every** `1 ≤ d₀ ≤ k`,
     `subIndepNum G (F_L.filter (fun z => d₀ ≤ (probeNonNbrs G I z).card)) + d₀ ≤ subIndepNum G U'`, and
   * For **every** `Δ : ℕ` with `∀ i : Fin k, (F_L.filter (fun z => ¬ G.Adj z (I i))).card ≤ Δ`,
     **`F_+.card ≤ Δ * subCliqueNum G F_+`**. -/
theorem primal_crossBridge_canonicalNonEdge_sperner_and_mirsky_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {U' Y_left U_left_act U_right : Finset V} {u₀ z_R : V}
    (hu₀ : u₀ ∈ U')
    (hYL₁ : Y_left ⊆ bfsLayer G U' {u₀} 1)
    (hY_ne : Y_left.Nonempty)
    (hUl_L₂ : U_left_act ⊆ bfsLayer G U' {u₀} 2)
    (hUr_L₂ : U_right ⊆ bfsLayer G U' {u₀} 2)
    (hzR_Ur : z_R ∈ U_right)
    (hanti : IsAnticompletePair G Y_left U_right) :
    let F_L := U_left_act.filter (fun z => G.Adj z_R z)
    let U_br := insert u₀ (insert z_R (Y_left ∪ F_L))
    U_br ⊆ U' ∧
    z_R ≠ u₀ ∧
    ¬ G.Adj z_R u₀ ∧
    U_br.filter (fun y => y ≠ z_R ∧ y ≠ u₀ ∧ ¬ G.Adj z_R y ∧ G.Adj u₀ y) = Y_left ∧
    U_br.filter (fun z => z ≠ z_R ∧ z ≠ u₀ ∧ G.Adj z_R z ∧ ¬ G.Adj u₀ z) = F_L ∧
    1 + subCliqueNum G F_L ≤ subCliqueNum G U' ∧
    ∃ (k : ℕ) (I : Fin k → V),
      k = subIndepNum G Y_left ∧
      1 ≤ k ∧
      Function.Injective I ∧
      (∀ i : Fin k, I i ∈ Y_left) ∧
      (∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j)) ∧
      let F_0 := F_L.filter (fun z => ¬ (probeNonNbrs G I z).Nonempty)
      let F_pos := F_L.filter (fun z => (probeNonNbrs G I z).Nonempty)
      Disjoint F_0 F_pos ∧
      F_0 ∪ F_pos = F_L ∧
      IsCompletePair G (Finset.univ.image I) F_0 ∧
      1 + subCliqueNum G F_0 ≤ subCliqueNum G U' ∧
      subIndepNum G F_pos + 1 ≤ subIndepNum G U' ∧
      (∀ d₀ : ℕ, d₀ ≤ k →
        subIndepNum G (F_L.filter (fun z => d₀ ≤ (probeNonNbrs G I z).card)) + d₀ ≤
          subIndepNum G U') ∧
      (∀ Δ : ℕ, (∀ i : Fin k, (F_L.filter (fun z => ¬ G.Adj z (I i))).card ≤ Δ) →
        F_pos.card ≤ Δ * subCliqueNum G F_pos) := by
  let F_L := U_left_act.filter (fun z => G.Adj z_R z)
  let U_br := insert u₀ (insert z_R (Y_left ∪ F_L))
  have hu₀_B0 : u₀ ∈ iteratedBall G U' {u₀} 0 :=
    Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u₀, hu₀⟩
  have hL1_props : ∀ y ∈ bfsLayer G U' {u₀} 1, y ∈ U' ∧ y ≠ u₀ ∧ G.Adj u₀ y := by
    intro y hy
    obtain ⟨hyB1, hy_notB0⟩ := Finset.mem_sdiff.mp hy
    have hyU' : y ∈ U' := iteratedBall_subset G U' {u₀} 1 hyB1
    have hne : y ≠ u₀ := fun h => hy_notB0 (h ▸ hu₀_B0)
    rcases Finset.mem_union.mp hyB1 with hy0 | hyN
    · exact (hy_notB0 hy0).elim
    · obtain ⟨_, u, hu0, hadj⟩ := Finset.mem_filter.mp hyN
      have hu_eq : u = u₀ := Finset.mem_singleton.mp (Finset.mem_inter.mp hu0).1
      subst hu_eq
      exact ⟨hyU', hne, hadj⟩
  have hL2_props : ∀ z ∈ bfsLayer G U' {u₀} 2, z ∈ U' ∧ z ≠ u₀ ∧ ¬ G.Adj u₀ z := by
    intro z hz
    obtain ⟨hzB2, hz_notB1⟩ := Finset.mem_sdiff.mp hz
    have hzU' : z ∈ U' := iteratedBall_subset G U' {u₀} 2 hzB2
    have hne : z ≠ u₀ :=
      fun h => hz_notB1 (iteratedBall_succ_superset G U' {u₀} 0 (h ▸ hu₀_B0))
    have hnadj : ¬ G.Adj u₀ z := fun hadj =>
      hz_notB1 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzU', u₀, hu₀_B0, hadj⟩))
    exact ⟨hzU', hne, hnadj⟩
  obtain ⟨hzR_U', hzR_ne_u₀, hn_u₀zR⟩ := hL2_props z_R (hUr_L₂ hzR_Ur)
  have hn_zRu₀ : ¬ G.Adj z_R u₀ := fun h => hn_u₀zR h.symm
  have hY_U' : Y_left ⊆ U' := fun y hy => (hL1_props y (hYL₁ hy)).1
  have hFL_U' : F_L ⊆ U' :=
    fun z hz => (hL2_props z (hUl_L₂ (Finset.mem_filter.mp hz).1)).1
  have hUbr_U' : U_br ⊆ U' :=
    Finset.insert_subset_iff.mpr ⟨hu₀,
      Finset.insert_subset_iff.mpr ⟨hzR_U', Finset.union_subset hY_U' hFL_U'⟩⟩
  have hA_eq :
      U_br.filter (fun y => y ≠ z_R ∧ y ≠ u₀ ∧ ¬ G.Adj z_R y ∧ G.Adj u₀ y) = Y_left := by
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hyUbr, hy_neR, hy_ne0, hn_Ry, ha_0y⟩
      rcases Finset.mem_insert.mp hyUbr with rfl | hy1
      · exact (hy_ne0 rfl).elim
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · exact (hy_neR rfl).elim
        · rcases Finset.mem_union.mp hy2 with hyY | hyFL
          · exact hyY
          · exact ((hL2_props y (hUl_L₂ (Finset.mem_filter.mp hyFL).1)).2.2 ha_0y).elim
    · intro hyY
      obtain ⟨_, hy_ne0, ha_0y⟩ := hL1_props y (hYL₁ hyY)
      have hy_neR : y ≠ z_R :=
        fun h => Finset.disjoint_left.mp hanti.1 hyY (h ▸ hzR_Ur)
      have hn_Ry : ¬ G.Adj z_R y := fun h => hanti.2 y hyY z_R hzR_Ur h.symm
      have hyUbr : y ∈ U_br :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hyY))
      exact ⟨hyUbr, hy_neR, hy_ne0, hn_Ry, ha_0y⟩
  have hB_eq :
      U_br.filter (fun z => z ≠ z_R ∧ z ≠ u₀ ∧ G.Adj z_R z ∧ ¬ G.Adj u₀ z) = F_L := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzUbr, hz_neR, hz_ne0, ha_Rz, hn_0z⟩
      rcases Finset.mem_insert.mp hzUbr with rfl | hz1
      · exact (hz_ne0 rfl).elim
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact (hz_neR rfl).elim
        · rcases Finset.mem_union.mp hz2 with hzY | hzFL
          · exact (hanti.2 z hzY z_R hzR_Ur ha_Rz.symm).elim
          · exact hzFL
    · intro hzFL
      obtain ⟨hzUl, ha_Rz⟩ := Finset.mem_filter.mp hzFL
      obtain ⟨_, hz_ne0, hn_0z⟩ := hL2_props z (hUl_L₂ hzUl)
      have hz_neR : z ≠ z_R := fun h => G.loopless.irrefl z_R (h ▸ ha_Rz)
      have hzUbr : z ∈ U_br :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hzFL))
      exact ⟨hzUbr, hz_neR, hz_ne0, ha_Rz, hn_0z⟩
  have hclq_FL : 1 + subCliqueNum G F_L ≤ subCliqueNum G U' := by
    obtain ⟨C, hC_FL, hC_clq, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G F_L
    have hzR_not_C : z_R ∉ C :=
      fun h => G.loopless.irrefl z_R (Finset.mem_filter.mp (hC_FL h)).2
    have hins_U' : insert z_R C ⊆ U' :=
      Finset.insert_subset_iff.mpr ⟨hzR_U', hC_FL.trans hFL_U'⟩
    have hins_clq : G.IsClique ((insert z_R C : Finset V) : Set V) := by
      intro x₁ hx₁ x₂ hx₂ hne
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁C <;>
        rcases Finset.mem_insert.mp hx₂ with rfl | hx₂C
      · exact (hne rfl).elim
      · exact (Finset.mem_filter.mp (hC_FL hx₂C)).2
      · exact (Finset.mem_filter.mp (hC_FL hx₁C)).2.symm
      · exact hC_clq hx₁C hx₂C hne
    have hle := card_le_subCliqueNum_of_subset hins_U' hins_clq
    rw [Finset.card_insert_of_notMem hzR_not_C, hC_card] at hle
    omega
  let k := subIndepNum G Y_left
  have hk_pos : 1 ≤ k := one_le_subIndepNum hY_ne
  obtain ⟨JY, hJY_sub, hJY_ind, hJY_card⟩ := exists_isIndepSet_card_eq_subIndepNum G Y_left
  have hcard_eq : Fintype.card {x // x ∈ JY} = k := by rw [Fintype.card_coe, hJY_card]
  let eY : Fin k ≃ {x // x ∈ JY} :=
    (finCongr hcard_eq.symm).trans (Fintype.equivFin {x // x ∈ JY}).symm
  let I : Fin k → V := fun i => (eY i).1
  have hI_inj : Function.Injective I := fun i₁ i₂ h => eY.injective (Subtype.ext h)
  have hI_Y : ∀ i : Fin k, I i ∈ Y_left := fun i => hJY_sub (eY i).2
  have hI_A : ∀ i : Fin k,
      I i ∈ U_br.filter (fun y => y ≠ z_R ∧ y ≠ u₀ ∧ ¬ G.Adj z_R y ∧ G.Adj u₀ y) := by
    rw [hA_eq]; exact hI_Y
  have hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j) :=
    fun i j hij => hJY_ind (eY i).2 (eY j).2 (fun h => hij (hI_inj h))
  let F_0 := F_L.filter (fun z => ¬ (probeNonNbrs G I z).Nonempty)
  let F_pos := F_L.filter (fun z => (probeNonNbrs G I z).Nonempty)
  have hdisj_0pos : Disjoint F_0 F_pos := by
    refine Finset.disjoint_left.mpr (fun z hz0 hzp => ?_)
    exact (Finset.mem_filter.mp hz0).2 (Finset.mem_filter.mp hzp).2
  have hunion_0pos : F_0 ∪ F_pos = F_L := by
    ext z
    simp only [F_0, F_pos, Finset.mem_union, Finset.mem_filter]
    by_cases hne : (probeNonNbrs G I z).Nonempty <;> simp [hne]
  have hcomp_IF0 : IsCompletePair G (Finset.univ.image I) F_0 := by
    have hadj_IF0 : ∀ x ∈ Finset.univ.image I, ∀ z ∈ F_0, G.Adj x z := by
      intro x hx z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hnot_ne : ¬ (probeNonNbrs G I z).Nonempty := (Finset.mem_filter.mp hz).2
      by_contra hnadj
      exact hnot_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h => hnadj h.symm⟩⟩
    refine ⟨Finset.disjoint_left.mpr (fun x hxI hx0 =>
      G.loopless.irrefl x (hadj_IF0 x hxI x hx0)), hadj_IF0⟩
  have hclq_F0 : 1 + subCliqueNum G F_0 ≤ subCliqueNum G U' := by
    have hI_img_U' : Finset.univ.image I ⊆ U' := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hY_U' (hI_Y i)
    have hI_ne : (Finset.univ.image I).Nonempty :=
      ⟨I ⟨0, hk_pos⟩, Finset.mem_image_of_mem I (Finset.mem_univ _)⟩
    have h1 : 1 ≤ subCliqueNum G (Finset.univ.image I) := one_le_subCliqueNum hI_ne
    have hadd : subCliqueNum G (Finset.univ.image I) + subCliqueNum G F_0 ≤ subCliqueNum G U' :=
      subCliqueNum_add_le_of_isCompletePair G hI_img_U'
        ((Finset.filter_subset _ F_L).trans hFL_U') hcomp_IF0
    omega
  have hchain_all : ∀ d₀ : ℕ, d₀ ≤ k →
      subIndepNum G (F_L.filter (fun z => d₀ ≤ (probeNonNbrs G I z).card)) + d₀ ≤
        subIndepNum G U' := by
    intro d₀ hd₀
    have h1 := subIndepNum_codegreeThreshold_add_le_of_inducedFree_cycleGraph_six
      hfree (U := U_br) hn_zRu₀ hd₀ I hI_inj hI_A hI_ind
    dsimp only at h1
    rw [hB_eq] at h1
    exact h1.trans (subIndepNum_mono hUbr_U')
  have hFpos_eq : F_pos = F_L.filter (fun z => 1 ≤ (probeNonNbrs G I z).card) := by
    ext z
    simp only [F_pos, Finset.mem_filter]
    exact ⟨fun ⟨hz, hne⟩ => ⟨hz, hne.card_pos⟩,
      fun ⟨hz, hpos⟩ => ⟨hz, Finset.card_pos.mp hpos⟩⟩
  have hdrop_pos : subIndepNum G F_pos + 1 ≤ subIndepNum G U' := by
    rw [hFpos_eq]
    exact hchain_all 1 hk_pos
  have hmirsky : ∀ Δ : ℕ,
      (∀ i : Fin k, (F_L.filter (fun z => ¬ G.Adj z (I i))).card ≤ Δ) →
      F_pos.card ≤ Δ * subCliqueNum G F_pos := by
    intro Δ hΔ
    have hΔ' : ∀ i : Fin k,
        ((U_br.filter (fun z => z ≠ z_R ∧ z ≠ u₀ ∧ G.Adj z_R z ∧ ¬ G.Adj u₀ z)).filter
          (fun z => ¬ G.Adj z (I i))).card ≤ Δ := by
      rw [hB_eq]; exact hΔ
    have h1 := card_positiveCodegree_le_maxNondeg_mul_subCliqueNum_of_inducedFree_cycleGraph_six
      hfree (U := U_br) hn_zRu₀ I hI_A hI_ind hΔ'
    dsimp only at h1
    rwa [hB_eq] at h1
  exact ⟨hUbr_U', hzR_ne_u₀, hn_zRu₀, hA_eq, hB_eq, hclq_FL,
    k, I, rfl, hk_pos, hI_inj, hI_Y, hI_ind, hdisj_0pos, hunion_0pos,
    hcomp_IF0, hclq_F0, hdrop_pos, hchain_all, hmirsky⟩

/-- **Dual `U_left₀_act` Automatic `< 1 / 48` Co-Sparse `(7 / 8)`-Drop Closure vs. `+2` Clique-Jump
Hub Theorem (`4916 * D_star ≤ W.card`)**:
Suppose `4916 * D_star ≤ W.card` (`1 ≤ D_star`, `8 ≤ a`, `subIndepNum G W = a`, `0 < c`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`) and `U_left₀_act ⊆ U ⊆ W`
(`5 * W.card < 64 * U_left₀_act.card`, `r_star ∈ U`, `∀ z ∈ U_left₀_act, G.Adj r_star z`,
`∀ u ∈ U_left₀_act, (U_left₀_act.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star`) in an
`InducedFree (cycleGraph 6)` graph `G`. Then **either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ U_left₀_act, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 1457 * Z.card ∧ 8 * subIndepNum G Z ≤ 7 * a`
   closing `(W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
2. **Internal `+2` Clique-Jump Hub Inside `U_left₀_act`**:
   `∃ x_L ∈ U_left₀_act`, setting `N_L := U_left₀_act.filter (fun z => G.Adj x_L z)`,
   **`45 * W.card < 65536 * N_L.card`** (`W.card < 1457 * N_L.card`),
   **`2 + subCliqueNum G N_L ≤ subCliqueNum G U`** (`{r_star, x_L}` is a `2`-clique complete to `N_L`),
   `7 * a < 8 * subIndepNum G N_L`, and
   `∀ u ∈ N_L, (N_L.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star`. -/
theorem dual_activeLeft_coSparse_closes_or_twoPlusClique_hub_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U U_left₀_act : Finset V} {r_star : V} {D_star a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hD_pos : 1 ≤ D_star)
    (h4916 : 4916 * D_star ≤ W.card)
    (ha_ge8 : 8 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hU_W : U ⊆ W)
    (hUl_U : U_left₀_act ⊆ U)
    (hr_U : r_star ∈ U)
    (h5_64 : 5 * W.card < 64 * U_left₀_act.card)
    (hr_adj : ∀ z ∈ U_left₀_act, G.Adj r_star z)
    (hUl_4D : ∀ u ∈ U_left₀_act,
      (U_left₀_act.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star) :
    (∃ Z ⊆ U_left₀_act, Z.Nonempty ∧ Z.card < W.card ∧ W.card < 1457 * Z.card ∧
      8 * subIndepNum G Z ≤ 7 * a ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ x_L ∈ U_left₀_act,
      let N_L := U_left₀_act.filter (fun z => G.Adj x_L z)
      45 * W.card < 65536 * N_L.card ∧
      2 + subCliqueNum G N_L ≤ subCliqueNum G U ∧
      7 * a < 8 * subIndepNum G N_L ∧
      (∀ u ∈ N_L, (N_L.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star)) := by
  have hUl_pos : 1 ≤ U_left₀_act.card := by omega
  let k_78 := (7 * a) / 8 + 1
  rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking G hUl_pos
      (k := k_78) (by dsimp only [k_78]; omega) with
    ⟨U'', hU''_Ul, hUl_2U'', hU''_ind⟩ |
    ⟨T_dl, J_dl, hT_pos, hJ_disj, hUl_lt_2J, hJ_props⟩
  · left
    have hU''_W : U'' ⊆ W := (hU''_Ul.trans hUl_U).trans hU_W
    have h8_7 : 8 * subIndepNum G U'' ≤ 7 * a := by
      change subIndepNum G U'' ≤ (7 * a) / 8 + 1 - 1 at hU''_ind
      omega
    have hlt_W : U''.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
      have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
      rw [h_eq, hW_ind] at h8_7; omega
    have hdropW : 8 * subIndepNum G U'' ≤ 7 * subIndepNum G W := by rwa [hW_ind]
    have hpot := sevenEighthsDrop_8192_closes_scaleFree_potential G hc_pos hE_pivot
      (by omega) hdropW
    rw [hW_ind] at hpot
    exact ⟨U'', hU''_Ul, Finset.card_pos.mp (by omega), hlt_W, by omega, h8_7, hpot⟩
  · set U_J := Finset.univ.biUnion J_dl
    have hUJ_eq : U_J.card = (Finset.univ.biUnion J_dl).card := rfl
    have hUJ_Ul : U_J ⊆ U_left₀_act := Finset.biUnion_subset.mpr (fun t _ => (hJ_props t).1)
    have h192_lt : 192 * D_star < U_J.card := by omega
    have hcoSparse :
        48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card) ≤ U_J.card ^ 2 := by
      have hsum_le :
          ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card ≤
            U_J.card * (4 * D_star) := by
        calc ∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card
            ≤ ∑ _u ∈ U_J, (4 * D_star) := by
                refine Finset.sum_le_sum (fun u hu => ?_)
                exact (Finset.card_le_card (Finset.filter_subset_filter _ hUJ_Ul)).trans
                  (hUl_4D u (hUJ_Ul hu))
          _ = U_J.card * (4 * D_star) := by rw [Finset.sum_const, smul_eq_mul]
      calc 48 * (∑ u ∈ U_J, (U_J.filter (fun v => u ≠ v ∧ ¬ G.Adj u v)).card)
          ≤ 48 * (U_J.card * (4 * D_star)) := Nat.mul_le_mul_left 48 hsum_le
        _ = U_J.card * (192 * D_star) := by ring
        _ ≤ U_J.card * U_J.card := Nat.mul_le_mul_left _ h192_lt.le
        _ = U_J.card ^ 2 := (sq _).symm
    obtain ⟨u₀, x_L, S_good, B_sub, hx_L, _, _, h9_512, hsub_NUl, _, _⟩ :=
      coSparse_sevenEighthsPacking_forces_hubPinning hfree hT_pos (by omega)
        (fun t => (hJ_props t).1) hJ_disj (fun t => (hJ_props t).2.1)
        (fun t => (hJ_props t).2.2) hcoSparse
    let N_L := U_left₀_act.filter (fun z => G.Adj x_L z)
    have hx_L_Ul : x_L ∈ U_left₀_act := (hJ_props u₀).1 hx_L
    have hNL_Ul : N_L ⊆ U_left₀_act := Finset.filter_subset _ U_left₀_act
    have hNL_ge : (S_good.biUnion B_sub).card ≤ N_L.card := Finset.card_le_card hsub_NUl
    have h45_65536 : 45 * W.card < 65536 * N_L.card := by omega
    by_cases hdrop : 8 * subIndepNum G N_L ≤ 7 * a
    · left
      have hNL_W : N_L ⊆ W := (hNL_Ul.trans hUl_U).trans hU_W
      have hlt_W : N_L.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hNL_W) (fun heq => ?_)
        have h_eq : N_L = W := Finset.eq_of_subset_of_card_le hNL_W heq.ge
        rw [h_eq, hW_ind] at hdrop; omega
      have hdropW : 8 * subIndepNum G N_L ≤ 7 * subIndepNum G W := by rwa [hW_ind]
      have hpot := sevenEighthsDrop_8192_closes_scaleFree_potential G hc_pos hE_pivot
        (by omega) hdropW
      rw [hW_ind] at hpot
      exact ⟨N_L, hNL_Ul, Finset.card_pos.mp (by omega), hlt_W, by omega, hdrop, hpot⟩
    · right
      have hclq_add2 : 2 + subCliqueNum G N_L ≤ subCliqueNum G U := by
        obtain ⟨C, hC_NL, hC_clq, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G N_L
        have hxL_not_C : x_L ∉ C :=
          fun h => G.loopless.irrefl x_L (Finset.mem_filter.mp (hC_NL h)).2
        have hr_adj_xL : G.Adj r_star x_L := hr_adj x_L hx_L_Ul
        have hr_ne_xL : r_star ≠ x_L := fun h => G.loopless.irrefl r_star (h ▸ hr_adj_xL)
        have hr_not_C : r_star ∉ C :=
          fun h => G.loopless.irrefl r_star (hr_adj r_star (hNL_Ul (hC_NL h)))
        have hr_not_ins : r_star ∉ insert x_L C := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hr_ne_xL, hr_not_C⟩
        have hins2_U : insert r_star (insert x_L C) ⊆ U :=
          Finset.insert_subset_iff.mpr ⟨hr_U,
            Finset.insert_subset_iff.mpr ⟨hUl_U hx_L_Ul, (hC_NL.trans hNL_Ul).trans hUl_U⟩⟩
        have hins2_clq : G.IsClique ((insert r_star (insert x_L C) : Finset V) : Set V) := by
          intro y₁ hy₁ y₂ hy₂ hne
          rcases Finset.mem_insert.mp hy₁ with rfl | hy₁' <;>
            rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
          · exact (hne rfl).elim
          · rcases Finset.mem_insert.mp hy₂' with rfl | hy₂C
            · exact hr_adj_xL
            · exact hr_adj y₂ (hNL_Ul (hC_NL hy₂C))
          · rcases Finset.mem_insert.mp hy₁' with rfl | hy₁C
            · exact hr_adj_xL.symm
            · exact (hr_adj y₁ (hNL_Ul (hC_NL hy₁C))).symm
          · rcases Finset.mem_insert.mp hy₁' with rfl | hy₁C <;>
              rcases Finset.mem_insert.mp hy₂' with rfl | hy₂C
            · exact (hne rfl).elim
            · exact (Finset.mem_filter.mp (hC_NL hy₂C)).2
            · exact (Finset.mem_filter.mp (hC_NL hy₁C)).2.symm
            · exact hC_clq hy₁C hy₂C hne
        have hle := card_le_subCliqueNum_of_subset hins2_U hins2_clq
        rw [Finset.card_insert_of_notMem hr_not_ins,
          Finset.card_insert_of_notMem hxL_not_C, hC_card] at hle
        omega
      refine ⟨x_L, hx_L_Ul, h45_65536, hclq_add2, Nat.lt_of_not_le hdrop, fun u hu => ?_⟩
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hNL_Ul)).trans
        (hUl_4D u (hNL_Ul hu))

end ClassicalCrossHalfAndBridgeSection

/-! ## Part 3: Concrete `Fin 10` Induced-`C_5`-Containing BFS `2`-Ball Canonical-Bridge Witness -/

private def bridgeTenAdjPair (a b : Nat) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 1 && (b == 4 || b == 6)) ||
  (a == 2 && (b == 5 || b == 6)) ||
  (a == 3 && (b == 7 || b == 8 || b == 9)) ||
  (4 <= a && 4 <= b && a != b)

private def bridgeTenGraph : SimpleGraph (Fin 10) where
  Adj u v := (bridgeTenAdjPair u.1 v.1 || bridgeTenAdjPair v.1 u.1) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableBridgeTenAdj : DecidableRel bridgeTenGraph.Adj :=
  fun u v => by
    change Decidable ((bridgeTenAdjPair u.1 v.1 || bridgeTenAdjPair v.1 u.1) = true)
    infer_instance

private theorem bridgeTen_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) bridgeTenGraph := by
  refine ⟨fun emb => ?_⟩
  have hclq6 : ∀ x y : Fin 10, 4 ≤ x.1 → 4 ≤ y.1 → x ≠ y → bridgeTenGraph.Adj x y := by
    decide
  have hc6_clq2 : ∀ S : Finset (Fin 6),
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (cycleGraph 6).Adj i j) → S.card ≤ 2 := by
    decide
  let Hi := (Finset.univ : Finset (Fin 6)).filter (fun i => 4 ≤ (emb i).1)
  let Lo := (Finset.univ : Finset (Fin 6)).filter (fun i => ¬ (4 ≤ (emb i).1))
  have hHi_le2 : Hi.card ≤ 2 := by
    refine hc6_clq2 Hi (fun i hi j hj hij => ?_)
    exact emb.map_rel_iff.mp (hclq6 (emb i) (emb j)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      (fun h => hij (emb.injective h)))
  have hsum6 : Hi.card + Lo.card = 6 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 6))) (fun i : Fin 6 => 4 ≤ (emb i).1)
    simpa [Hi, Lo] using h
  have hLo_ge4 : 4 ≤ Lo.card := by omega
  let Low4 : Finset (Fin 10) := Finset.univ.filter (fun u : Fin 10 => u.1 < 4)
  have himg_sub : Lo.image emb ⊆ Low4 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hlt4 : ¬ (4 ≤ (emb i).1) := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have himg_card : (Lo.image emb).card = Lo.card :=
    Finset.card_image_of_injective Lo emb.injective
  have himg_eq : Lo.image emb = Low4 :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [himg_card]; exact (by decide : Low4.card ≤ 4).trans hLo_ge4)
  have hmem : ∀ v ∈ Low4, ∃ i : Fin 6, emb i = v := by
    intro v hv
    rw [← himg_eq] at hv
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hmem 0 (by decide)
  obtain ⟨i1, hi1⟩ := hmem 1 (by decide)
  obtain ⟨i2, hi2⟩ := hmem 2 (by decide)
  obtain ⟨i3, hi3⟩ := hmem 3 (by decide)
  have hadj01 : (cycleGraph 6).Adj i0 i1 :=
    emb.map_rel_iff.mp (by rw [hi0, hi1]; decide)
  have hadj02 : (cycleGraph 6).Adj i0 i2 :=
    emb.map_rel_iff.mp (by rw [hi0, hi2]; decide)
  have hadj03 : (cycleGraph 6).Adj i0 i3 :=
    emb.map_rel_iff.mp (by rw [hi0, hi3]; decide)
  have hne12 : i1 ≠ i2 := fun h => by have := hi1.symm.trans (h ▸ hi2); revert this; decide
  have hne13 : i1 ≠ i3 := fun h => by have := hi1.symm.trans (h ▸ hi3); revert this; decide
  have hne23 : i2 ≠ i3 := fun h => by have := hi2.symm.trans (h ▸ hi3); revert this; decide
  have hno_deg3 : ∀ a b₁ b₂ b₃ : Fin 6,
      ¬ (b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
        (cycleGraph 6).Adj a b₁ ∧ (cycleGraph 6).Adj a b₂ ∧ (cycleGraph 6).Adj a b₃) := by
    decide
  exact hno_deg3 i0 i1 i2 i3 ⟨hne12, hne13, hne23, hadj01, hadj02, hadj03⟩

/-- **Concrete `Fin 10` Induced-`C_5`-Containing BFS `2`-Ball Canonical Cross-Bridge Witness**:
Certifies a `10`-vertex `InducedFree (cycleGraph 6)` BFS `2`-ball rooted at `0` that **contains an
induced `C_5`** `(0, 1, 4, 7, 3)` (`HasInducedC5 G (iteratedBall G univ {0} 2)` holds, so
`5`-hole-free theorems do not apply), while directly exercising
`primal_crossBridge_canonicalNonEdge_sperner_and_mirsky_of_inducedFree_cycleGraph_six` at the
canonical non-edge `(z_R, u₀) = (7, 0)` across `Y_left = {1, 2}` and `F_L(7) = {4, 5, 6}`
(`F_0 = {6}`, `F_+ = {4, 5}`, `subIndepNum G F_+ + 1 ≤ subIndepNum G univ`). -/
theorem anchoredCrossBridge10_fiveHole_witness :
    ∃ (G : SimpleGraph (Fin 10)) (_ : DecidableRel G.Adj)
      (Y_left U_left_act U_right : Finset (Fin 10)),
      InducedFree (cycleGraph 6) G ∧
      HasInducedC5 G (iteratedBall G Finset.univ {0} 2) ∧
      Y_left ⊆ bfsLayer G Finset.univ {0} 1 ∧
      U_left_act ⊆ bfsLayer G Finset.univ {0} 2 ∧
      U_right ⊆ bfsLayer G Finset.univ {0} 2 ∧
      IsAnticompletePair G Y_left U_right ∧
      (7 : Fin 10) ∈ U_right ∧
      let F_L := U_left_act.filter (fun z => G.Adj 7 z)
      let U_br := insert (0 : Fin 10) (insert (7 : Fin 10) (Y_left ∪ F_L))
      U_br.filter (fun y => y ≠ 7 ∧ y ≠ 0 ∧ ¬ G.Adj 7 y ∧ G.Adj 0 y) = Y_left ∧
      U_br.filter (fun z => z ≠ 7 ∧ z ≠ 0 ∧ G.Adj 7 z ∧ ¬ G.Adj 0 z) = F_L ∧
      1 + subCliqueNum G F_L ≤ subCliqueNum G Finset.univ := by
  let Y_left : Finset (Fin 10) := Finset.univ.filter (fun u : Fin 10 => u.1 = 1 ∨ u.1 = 2)
  let U_left_act : Finset (Fin 10) := Finset.univ.filter (fun u : Fin 10 => 4 ≤ u.1 ∧ u.1 < 7)
  let U_right : Finset (Fin 10) := Finset.univ.filter (fun u : Fin 10 => 7 ≤ u.1)
  have hc5 : HasInducedC5 bridgeTenGraph (iteratedBall bridgeTenGraph Finset.univ {0} 2) :=
    ⟨0, by decide, 1, by decide, 4, by decide, 7, by decide, 3, by decide,
     by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide⟩
  have hYL₁ : Y_left ⊆ bfsLayer bridgeTenGraph Finset.univ {0} 1 := by decide
  have hY_ne : Y_left.Nonempty := by decide
  have hUl_L₂ : U_left_act ⊆ bfsLayer bridgeTenGraph Finset.univ {0} 2 := by decide
  have hUr_L₂ : U_right ⊆ bfsLayer bridgeTenGraph Finset.univ {0} 2 := by decide
  have hzR : (7 : Fin 10) ∈ U_right := by decide
  have hanti : IsAnticompletePair bridgeTenGraph Y_left U_right := by
    refine ⟨by decide, ?_⟩
    intro x hx y hy; revert x y hx hy; decide
  open Classical in
  obtain ⟨_, _, _, hA_eq, hB_eq, hclq_FL, _⟩ :=
    primal_crossBridge_canonicalNonEdge_sperner_and_mirsky_of_inducedFree_cycleGraph_six
      bridgeTen_inducedFree_cycleGraph_six (Finset.mem_univ (0 : Fin 10))
      hYL₁ hY_ne hUl_L₂ hUr_L₂ hzR hanti
  exact ⟨bridgeTenGraph, instDecidableBridgeTenAdj, Y_left, U_left_act, U_right,
    bridgeTen_inducedFree_cycleGraph_six, hc5, hYL₁, hUl_L₂, hUr_L₂, hanti, hzR,
    hA_eq, hB_eq, hclq_FL⟩

end TruthMines.ErdosHajnal
