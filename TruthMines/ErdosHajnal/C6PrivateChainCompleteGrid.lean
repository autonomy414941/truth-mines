/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6DeepShellBridgeElimination

/-!
# Escape-Free `7 ×` Private-Chain Hub Pinning and Macroscopic `+ 2` Clique-Jump Dichotomy Across Non-Adjacent Bridge Pairs for Single-Forbidden `C_6`

This module exploits the `2 K_2`-free bipartite chain law across private left fibers `(P₁, P₂)` of
any non-adjacent bridge pair `z₁ ≁ z₂` (`C6DeepShellBridgeElimination.lean`) to eliminate **both**
the `D_q = 6,000,000` grid factor and the dense-non-edge escape branch:

1. **`100%` Block-Complete-Pair Forcing Across `2 K_2`-Free Private Fibers**
   (`privateChain_allBlocks_have_sevenSixteenths_completePair_of_inducedFree_cycleGraph_six`):
   * Between any `((15 * a) / 16 + 1)`-independent block `J₁ ⊆ P₁` and any `((15 * a) / 16 + 1)`-
     independent probe `I₂ ⊆ P₂` across `z₁ ≁ z₂` (`subIndepNum G W ≤ a`), `2 K_2`-freeness of
     `G`-edges is identical to `2 K_2`-freeness of `G`-non-edges, forcing an **unconditional**
     `((7 * a) / 16 + 1) × ((7 * a) / 16 + 1)` complete pair (`100%` good pairs, `0` bad pairs!).
2. **Escape-Free `7 ×` Private-Fiber Hub Pinning & `+ 2` Clique-Jump Dichotomy**
   (`privateChain_sevenFactor_hubPinning_or_twoPlusClique_of_inducedFree_cycleGraph_six`):
   * Across any `z₁ ≁ z₂` (`z₂ ∈ W`, `U_L ⊆ W`, `2 ≤ a`, `subIndepNum G W = a`,
     `W.card ≤ K₁ * |F₁|`, `W.card ≤ K₂ * |F₂|`, `14 * K₁ ≤ 2 ^ 84`, `8 * K₂ ≤ 2 ^ 84`, `0 < c`,
     `12 * hE_pivot ≤ E`), **either**:
     - `W` closes its scale-free active potential immediately,
     - `F_{12} = F₁ ∩ F₂` already has `2 ×`-retained macroscopic size
       `W.card ≤ (2 * K₁) * |F_{12}| ∨ W.card ≤ (2 * K₂) * |F_{12}|` with
       `15 * a < 16 * subIndepNum G F_{12}`, **or**
     - `P₂` pins `y_star ∈ P₂` (`G.Adj z₂ y_star`) into `P₁_star := P₁.filter (G.Adj y_star)` with
       **`P₁.card < 7 * P₁_star.card`** (`W.card < (14 * K₁) * P₁_star.card`, zero non-edge escape!)
       and `15 * a < 16 * subIndepNum G P₁_star`, while inside `P₂` **either** `{z₂, y_star}` gives
       a **macroscopic `+ 2` clique jump** `2 + subCliqueNum G (P₂ ∩ N_G(y_star)) ≤ subCliqueNum G W`
       (`W.card < (4 * K₂) * |P₂ ∩ N_G(y_star)|`) **or** `P₂_non := P₂ \ N_G[y_star]` retains
       `W.card < (8 * K₂) * P₂_non.card` for iterated private-chain pinning.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalPrivateChainCompleteGridSection

open Classical

private theorem card_adj_and_non_split_of_mem
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} {y₀ : V} (hy₀ : y₀ ∈ P) :
    (P.filter (fun y => G.Adj y₀ y)).card +
      (P.filter (fun y => y ≠ y₀ ∧ ¬ G.Adj y₀ y)).card + 1 = P.card := by
  have h1 : (P.erase y₀).filter (fun y => G.Adj y₀ y) = P.filter (fun y => G.Adj y₀ y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩,
      fun ⟨hy, ha⟩ => ⟨⟨fun h => G.loopless.irrefl y₀ (h ▸ ha), hy⟩, ha⟩⟩
  have h2 : (P.erase y₀).filter (fun y => ¬ G.Adj y₀ y) =
      P.filter (fun y => y ≠ y₀ ∧ ¬ G.Adj y₀ y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hsum := Finset.card_filter_add_card_filter_not (s := P.erase y₀) (fun y => G.Adj y₀ y)
  rw [h1, h2, Finset.card_erase_of_mem hy₀] at hsum
  have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨y₀, hy₀⟩
  omega

/-- **`100%` `((7 a) / 16 + 1)` Complete-Pair Forcing Across Private Fibers of `z₁ ≁ z₂`**:
For any non-adjacent `z₁ ≁ z₂`, `U_L ⊆ W` (`subIndepNum G W ≤ a`), and independent sets
`J₁ ⊆ U_L.filter (fun z => G.Adj z₁ z ∧ ¬ G.Adj z₂ z)` and
`I₂ ⊆ U_L.filter (fun z => G.Adj z₂ z ∧ ¬ G.Adj z₁ z)` of size `(15 * a) / 16 + 1` in an
`InducedFree (cycleGraph 6)` graph `G`, `(J₁, I₂)` contains an exact
`((7 * a) / 16 + 1) × ((7 * a) / 16 + 1)` complete pair `IsCompletePair G A' B'`. -/
theorem privateChain_allBlocks_have_sevenSixteenths_completePair_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_L J₁ I₂ : Finset V} {z₁ z₂ : V} {a : ℕ}
    (hn12 : ¬ G.Adj z₁ z₂)
    (hUL_W : U_L ⊆ W)
    (hW_ind : subIndepNum G W ≤ a)
    (hJ₁_P₁ : J₁ ⊆ U_L.filter (fun z => G.Adj z₁ z ∧ ¬ G.Adj z₂ z))
    (hI₂_P₂ : I₂ ⊆ U_L.filter (fun z => G.Adj z₂ z ∧ ¬ G.Adj z₁ z))
    (hJ₁_ind : G.IsIndepSet (J₁ : Set V))
    (hI₂_ind : G.IsIndepSet (I₂ : Set V))
    (hJ₁_card : J₁.card = (15 * a) / 16 + 1)
    (hI₂_card : I₂.card = (15 * a) / 16 + 1) :
    ∃ A' ⊆ J₁, ∃ B' ⊆ I₂,
      (7 * a) / 16 + 1 ≤ A'.card ∧ (7 * a) / 16 + 1 ≤ B'.card ∧ IsCompletePair G A' B' := by
  have hdisj : Disjoint J₁ I₂ := by
    refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
    exact (Finset.mem_filter.mp (hI₂_P₂ hx2)).2.2 (Finset.mem_filter.mp (hJ₁_P₁ hx1)).2.1
  have hno_2k2 : ¬ ∃ u₁ ∈ J₁, ∃ u₂ ∈ J₁, ∃ v₁ ∈ I₂, ∃ v₂ ∈ I₂,
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁ := by
    rintro ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hn11, hn22, ha12, ha21⟩
    obtain ⟨_, hz1_u1, hnz2_u1⟩ := Finset.mem_filter.mp (hJ₁_P₁ hu₁)
    obtain ⟨_, hz1_u2, hnz2_u2⟩ := Finset.mem_filter.mp (hJ₁_P₁ hu₂)
    obtain ⟨_, hz2_v1, hnz1_v1⟩ := Finset.mem_filter.mp (hI₂_P₂ hv₁)
    obtain ⟨_, hz2_v2, hnz1_v2⟩ := Finset.mem_filter.mp (hI₂_P₂ hv₂)
    have hne_u : u₁ ≠ u₂ := fun h => hn11 (h ▸ ha21)
    have hne_v : v₁ ≠ v₂ := fun h => hn11 (h ▸ ha12)
    exact not_inducedCycleSix_of_inducedFree_cycleGraph_six hfree
      (x₀ := z₁) (x₁ := u₁) (x₂ := v₂) (x₃ := z₂) (x₄ := v₁) (x₅ := u₂)
      hz1_u1 ha12 hz2_v2.symm hz2_v1 ha21.symm hz1_u2.symm
      hnz1_v2 hn12 hnz1_v1
      (fun h => hnz2_u1 h.symm) hn11 (hJ₁_ind hu₁ hu₂ hne_u)
      (hI₂_ind hv₂ hv₁ hne_v.symm) (fun h => hn22 h.symm) hnz2_u2
  let s_7 := (7 * a) / 16 + 1
  have hs_pos : 1 ≤ s_7 := by dsimp only [s_7]; omega
  have hsum : subIndepNum G W + 2 * s_7 ≤ J₁.card + I₂.card + 1 := by
    rw [hJ₁_card, hI₂_card]; dsimp only [s_7]; omega
  exact exists_completePair_of_no_twoK2_nonedges_indepSets G hs_pos
    ((hJ₁_P₁.trans (Finset.filter_subset _ U_L)).trans hUL_W)
    ((hI₂_P₂.trans (Finset.filter_subset _ U_L)).trans hUL_W)
    hdisj hJ₁_ind hI₂_ind hno_2k2 hsum

/-- **Escape-Free `7 ×` Private-Fiber Hub Pinning & `+ 2` Clique-Jump Dichotomy Across `z₁ ≁ z₂`**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, `U_L ⊆ W`, `z₂ ∈ W`, `¬ G.Adj z₁ z₂`
(`1 ≤ W.card`, `2 ≤ a`, `subIndepNum G W = a`, `0 < c`, `12 * hE_pivot ≤ E`), with
`W.card ≤ K₁ * (U_L.filter (G.Adj z₁)).card`, `W.card ≤ K₂ * (U_L.filter (G.Adj z₂)).card`,
`14 * K₁ ≤ 2 ^ 84`, and `8 * K₂ ≤ 2 ^ 84`. Setting
`F_{12} := U_L.filter (fun z => G.Adj z₁ z ∧ G.Adj z₂ z)`,
`P₁ := U_L.filter (fun z => G.Adj z₁ z ∧ ¬ G.Adj z₂ z)`, and
`P₂ := U_L.filter (fun z => G.Adj z₂ z ∧ ¬ G.Adj z₁ z)`, **either**:
1. **Immediate Scale-Free Potential Closure**,
2. **`2 ×`-Retained Macroscopic Shared Fiber `F_{12}`**:
   `(W.card ≤ (2 * K₁) * F_{12}.card ∨ W.card ≤ (2 * K₂) * F_{12}.card)` and
   `15 * a < 16 * subIndepNum G F_{12}`, **or**
3. **Escape-Free `7 ×` Private Hub `y_star ∈ P₂` + Macroscopic `+ 2` Clique Jump or Residual**:
   `∃ y_star ∈ P₂`, setting `P₁_star := P₁.filter (fun x => G.Adj y_star x)`,
   **`P₁.card < 7 * P₁_star.card`**, **`W.card < (14 * K₁) * P₁_star.card`**,
   `15 * a < 16 * subIndepNum G P₁_star`, and
   `((W.card < (4 * K₂) * (P₂.filter (fun y => G.Adj y_star y)).card ∧
      2 + subCliqueNum G (P₂.filter (fun y => G.Adj y_star y)) ≤ subCliqueNum G W) ∨
     W.card < (8 * K₂) * (P₂.filter (fun y => y ≠ y_star ∧ ¬ G.Adj y_star y)).card)`. -/
theorem privateChain_sevenFactor_hubPinning_or_twoPlusClique_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_L : Finset V} {z₁ z₂ : V} {a K₁ K₂ : ℕ} {c E : ℝ}
    (hc_pos : 0 < c) (hE_12 : 12 * ((c * Real.log 128) / (- Real.log (15 / 16))) ≤ E)
    (hW_pos : 1 ≤ W.card) (ha_ge2 : 2 ≤ a) (hW_ind : subIndepNum G W = a)
    (hUL_W : U_L ⊆ W) (hz₂_W : z₂ ∈ W) (hn12 : ¬ G.Adj z₁ z₂)
    (hKF₁ : W.card ≤ K₁ * (U_L.filter (fun z => G.Adj z₁ z)).card)
    (hKF₂ : W.card ≤ K₂ * (U_L.filter (fun z => G.Adj z₂ z)).card)
    (hK₁_84 : 14 * K₁ ≤ 2 ^ 84) (hK₂_84 : 8 * K₂ ≤ 2 ^ 84) :
    let F_12 := U_L.filter (fun z => G.Adj z₁ z ∧ G.Adj z₂ z)
    let P₁ := U_L.filter (fun z => G.Adj z₁ z ∧ ¬ G.Adj z₂ z)
    let P₂ := U_L.filter (fun z => G.Adj z₂ z ∧ ¬ G.Adj z₁ z)
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    ((W.card ≤ (2 * K₁) * F_12.card ∨ W.card ≤ (2 * K₂) * F_12.card) ∧
      15 * a < 16 * subIndepNum G F_12) ∨
    (∃ y_star ∈ P₂,
      let P₁_star := P₁.filter (fun x => G.Adj y_star x)
      P₁.card < 7 * P₁_star.card ∧
      W.card < (14 * K₁) * P₁_star.card ∧
      15 * a < 16 * subIndepNum G P₁_star ∧
      ((W.card < (4 * K₂) * (P₂.filter (fun y => G.Adj y_star y)).card ∧
        2 + subCliqueNum G (P₂.filter (fun y => G.Adj y_star y)) ≤ subCliqueNum G W) ∨
       W.card < (8 * K₂) * (P₂.filter (fun y => y ≠ y_star ∧ ¬ G.Adj y_star y)).card)) := by
  intro F_12 P₁ P₂
  have hF12_W : F_12 ⊆ W := (Finset.filter_subset _ U_L).trans hUL_W
  have hP₁_W : P₁ ⊆ W := (Finset.filter_subset _ U_L).trans hUL_W
  have hP₂_W : P₂ ⊆ W := (Finset.filter_subset _ U_L).trans hUL_W
  have hclose84 : ∀ {Z : Finset V}, Z ⊆ W → W.card ≤ 2 ^ 84 * Z.card →
      16 * subIndepNum G Z ≤ 15 * a →
      ∃ Z' ⊆ W, Z'.Nonempty ∧ Z'.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z' : ℝ) ^ E ≤ (Z'.card : ℝ) ^ c * (a : ℝ) ^ E := by
    intro Z hZW hW_Z h16_15
    have hZ_ne : Z.Nonempty := by
      refine Finset.card_pos.mp ?_
      by_contra h0
      have hz0 : Z.card = 0 := by omega
      rw [hz0, mul_zero] at hW_Z; omega
    have hZ_lt : Z.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hZW) (fun heq => ?_)
      have h_eq : Z = W := Finset.eq_of_subset_of_card_le hZW heq.ge
      rw [h_eq, hW_ind] at h16_15; omega
    have hdropW : 16 * subIndepNum G Z ≤ 15 * subIndepNum G W := by rwa [hW_ind]
    have hpot := fifteenSixteenthsDrop_2pow84_closes_scaleFree_potential G hc_pos hE_12 hW_Z hdropW
    rw [hW_ind] at hpot
    exact ⟨Z, hZW, hZ_ne, hZ_lt, hpot⟩
  rcases nonAdj_macroscopicBridgePair_commonOrPrivateChain_of_inducedFree_cycleGraph_six
      hfree hn12 hKF₁ hKF₂ with
    hcom | ⟨hW_P₁, hW_P₂, _⟩
  · by_cases hdrop12 : 16 * subIndepNum G F_12 ≤ 15 * a
    · rcases hcom with hc1 | hc2
      · exact Or.inl (hclose84 hF12_W (hc1.trans (Nat.mul_le_mul_right _ (by omega))) hdrop12)
      · exact Or.inl (hclose84 hF12_W (hc2.trans (Nat.mul_le_mul_right _ (by omega))) hdrop12)
    · exact Or.inr (Or.inl ⟨hcom, Nat.lt_of_not_le hdrop12⟩)
  · change W.card < (2 * K₁) * P₁.card at hW_P₁
    change W.card < (2 * K₂) * P₂.card at hW_P₂
    by_cases hdrop_P₂ : 16 * subIndepNum G P₂ ≤ 15 * a
    · exact Or.inl (hclose84 hP₂_W (hW_P₂.le.trans (Nat.mul_le_mul_right _ (by omega))) hdrop_P₂)
    · have h15_P₂ : 15 * a < 16 * subIndepNum G P₂ := Nat.lt_of_not_le hdrop_P₂
      have hP₁_pos : 1 ≤ P₁.card := by
        by_contra h0; have hp0 : P₁.card = 0 := by omega
        rw [hp0, mul_zero] at hW_P₁; omega
      let k_15 := (15 * a) / 16 + 1
      let s_7 := (7 * a) / 16 + 1
      have hk_pos : 1 ≤ k_15 := by dsimp only [k_15]; omega
      rcases greedy_highCoverage_indepDrop_or_disjoint_indepPacking G hP₁_pos
          (Q := 4) (k := k_15) (by decide) hk_pos with
        ⟨U_rem₁, hU1_sub, _, hP₁_4U, hU1_ind⟩ |
        ⟨T₁, J₁, hT₁_pos, hJ₁_disj, h3_4_P₁, hJ₁_props⟩
      · have h16_15 : 16 * subIndepNum G U_rem₁ ≤ 15 * a := by
          change subIndepNum G U_rem₁ ≤ (15 * a) / 16 + 1 - 1 at hU1_ind; omega
        have hW_U1 : W.card ≤ 2 ^ 84 * U_rem₁.card := by
          calc W.card ≤ (2 * K₁) * P₁.card := hW_P₁.le
            _ ≤ (2 * K₁) * (4 * U_rem₁.card) := Nat.mul_le_mul_left _ hP₁_4U
            _ = (8 * K₁) * U_rem₁.card := by ring
            _ ≤ 2 ^ 84 * U_rem₁.card := Nat.mul_le_mul_right _ (by omega)
        exact Or.inl (hclose84 (hU1_sub.trans hP₁_W) hW_U1 h16_15)
      · obtain ⟨I₂_full, hI₂_f_sub, hI₂_f_ind, hI₂_cf⟩ :=
          exists_isIndepSet_card_eq_subIndepNum G P₂
        obtain ⟨I₂, hI₂_sub, hI₂_card⟩ :=
          Finset.exists_subset_card_eq (n := k_15)
            (by rw [hI₂_cf]; dsimp only [k_15]; omega)
        have hI₂_P₂ : I₂ ⊆ P₂ := hI₂_sub.trans hI₂_f_sub
        have hI₂_ind : G.IsIndepSet (I₂ : Set V) := hI₂_f_ind.mono hI₂_sub
        have hall_cp : ∀ u : Fin T₁,
            ∃ A_u ⊆ J₁ u, ∃ B_u ⊆ I₂,
              s_7 ≤ A_u.card ∧ s_7 ≤ B_u.card ∧ IsCompletePair G A_u B_u :=
          fun u => privateChain_allBlocks_have_sevenSixteenths_completePair_of_inducedFree_cycleGraph_six
            hfree hn12 hUL_W hW_ind.le (hJ₁_props u).1 hI₂_P₂
            (hJ₁_props u).2.1 hI₂_ind (hJ₁_props u).2.2 hI₂_card
        choose A_u hAu_sub B_u hBu_sub hAu_c hBu_c hcp_u using hall_cp
        have h7_lt_16 : 7 * k_15 < 16 * s_7 := by
          dsimp only [k_15, s_7]
          have hk_le : (15 * a) / 16 + 1 ≤ a :=
            Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (by omega))
          have h1 := Nat.div_add_mod (7 * a) 16
          have h2 := Nat.mod_lt (7 * a) (by decide : 0 < 16)
          nlinarith
        have hdouble :
            ∑ y ∈ I₂, ((Finset.univ : Finset (Fin T₁)).filter (fun u => y ∈ B_u u)).card =
              ∑ u : Fin T₁, (B_u u).card := by
          calc ∑ y ∈ I₂, ((Finset.univ : Finset (Fin T₁)).filter (fun u => y ∈ B_u u)).card
              = ∑ y ∈ I₂, ∑ u : Fin T₁, (if y ∈ B_u u then 1 else 0) :=
                  Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
            _ = ∑ u : Fin T₁, ∑ y ∈ I₂, (if y ∈ B_u u then 1 else 0) := Finset.sum_comm
            _ = ∑ u : Fin T₁, (B_u u).card := by
                  refine Finset.sum_congr rfl (fun u _ => ?_)
                  rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                    Finset.inter_eq_right.mpr (hBu_sub u)]
        have hex_y : ∃ y_star ∈ I₂,
            7 * T₁ < 16 * ((Finset.univ : Finset (Fin T₁)).filter (fun u => y_star ∈ B_u u)).card := by
          by_contra hno
          push Not at hno
          have hup : 16 * (∑ u : Fin T₁, (B_u u).card) ≤ k_15 * (7 * T₁) := by
            rw [← hdouble, Finset.mul_sum]
            calc ∑ y ∈ I₂, 16 * ((Finset.univ : Finset (Fin T₁)).filter (fun u => y ∈ B_u u)).card
                ≤ ∑ _y ∈ I₂, 7 * T₁ := Finset.sum_le_sum (fun y hy => hno y hy)
              _ = k_15 * (7 * T₁) := by rw [Finset.sum_const, hI₂_card, smul_eq_mul]
          have hlow : T₁ * s_7 ≤ ∑ u : Fin T₁, (B_u u).card := by
            calc T₁ * s_7 = ∑ _u : Fin T₁, s_7 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ ∑ u : Fin T₁, (B_u u).card := Finset.sum_le_sum (fun u _ => hBu_c u)
          have h16_lt : k_15 * (7 * T₁) < 16 * (T₁ * s_7) := by
            calc k_15 * (7 * T₁) = T₁ * (7 * k_15) := by ring
              _ < T₁ * (16 * s_7) := Nat.mul_lt_mul_of_pos_left h7_lt_16 hT₁_pos
              _ = 16 * (T₁ * s_7) := by ring
          exact Nat.not_lt_of_ge ((Nat.mul_le_mul_left 16 hlow).trans hup) h16_lt
        obtain ⟨y_star, hy_I₂, hy_gt⟩ := hex_y
        have hy_P₂ : y_star ∈ P₂ := hI₂_P₂ hy_I₂
        let S_hit := (Finset.univ : Finset (Fin T₁)).filter (fun u => y_star ∈ B_u u)
        let P₁_star := P₁.filter (fun x => G.Adj y_star x)
        have hsub_star : S_hit.biUnion A_u ⊆ P₁_star := by
          intro x hx
          obtain ⟨u, huS, hxA⟩ := Finset.mem_biUnion.mp hx
          have hyB : y_star ∈ B_u u := (Finset.mem_filter.mp huS).2
          exact Finset.mem_filter.mpr ⟨(hJ₁_props u).1 (hAu_sub u hxA),
            ((hcp_u u).2 x hxA y_star hyB).symm⟩
        have hbi_A : S_hit.card * s_7 ≤ P₁_star.card := by
          calc S_hit.card * s_7 = ∑ _u ∈ S_hit, s_7 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ S_hit, (A_u u).card := Finset.sum_le_sum (fun u _ => hAu_c u)
            _ = (S_hit.biUnion A_u).card :=
                (Finset.card_biUnion (fun u₁ _ u₂ _ hne =>
                  (hJ₁_disj (Finset.mem_univ u₁) (Finset.mem_univ u₂) hne).mono
                    (hAu_sub u₁) (hAu_sub u₂))).symm
            _ ≤ P₁_star.card := Finset.card_le_card hsub_star
        have hbi_J₁ : (Finset.univ.biUnion J₁).card = T₁ * k_15 := by
          rw [Finset.card_biUnion hJ₁_disj]
          calc ∑ u : Fin T₁, (J₁ u).card = ∑ _u : Fin T₁, k_15 :=
                Finset.sum_congr rfl (fun u _ => (hJ₁_props u).2.2)
            _ = T₁ * k_15 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hP₁_7 : P₁.card < 7 * P₁_star.card := by
          have hSH_gt : 7 * T₁ < 16 * S_hit.card := hy_gt
          clear hsub_star hAu_sub hBu_sub hAu_c hBu_c hcp_u hdouble
          have h1 : 49 * (T₁ * k_15) < 256 * P₁_star.card := by
            calc 49 * (T₁ * k_15) = (7 * T₁) * (7 * k_15) := by ring
              _ < (16 * S_hit.card) * (16 * s_7) :=
                  Nat.mul_lt_mul_of_lt_of_lt hSH_gt h7_lt_16
              _ = 256 * (S_hit.card * s_7) := by ring
              _ ≤ 256 * P₁_star.card := Nat.mul_le_mul_left 256 hbi_A
          rw [← hbi_J₁] at h1
          omega
        have hW_14 : W.card < (14 * K₁) * P₁_star.card := by
          have h2K₁_pos : 0 < 2 * K₁ := by
            by_contra h0; have hk0 : 2 * K₁ = 0 := by omega
            rw [hk0, zero_mul] at hW_P₁; omega
          calc W.card < (2 * K₁) * P₁.card := hW_P₁
            _ < (2 * K₁) * (7 * P₁_star.card) := Nat.mul_lt_mul_of_pos_left hP₁_7 h2K₁_pos
            _ = (14 * K₁) * P₁_star.card := by ring
        by_cases hdrop_star : 16 * subIndepNum G P₁_star ≤ 15 * a
        · exact Or.inl (hclose84 ((Finset.filter_subset _ P₁).trans hP₁_W)
            (hW_14.le.trans (Nat.mul_le_mul_right _ hK₁_84)) hdrop_star)
        · right; right
          clear hK₁_84 hK₂_84 hclose84
          have hP₂_ge2 : 2 ≤ P₂.card := by
            have hle := Finset.card_le_card hI₂_P₂
            rw [hI₂_card] at hle; dsimp only [k_15] at hle; omega
          have hP₂_eq := card_adj_and_non_split_of_mem G hy_P₂
          refine ⟨y_star, hy_P₂, hP₁_7, hW_14, Nat.lt_of_not_le hdrop_star, ?_⟩
          by_cases hadj_big : P₂.card ≤ 2 * (P₂.filter (fun y => G.Adj y_star y)).card
          · left
            have hW_4 : W.card < (4 * K₂) * (P₂.filter (fun y => G.Adj y_star y)).card := by
              calc W.card < (2 * K₂) * P₂.card := hW_P₂
                _ ≤ (2 * K₂) * (2 * (P₂.filter (fun y => G.Adj y_star y)).card) :=
                    Nat.mul_le_mul_left _ hadj_big
                _ = (4 * K₂) * (P₂.filter (fun y => G.Adj y_star y)).card := by ring
            let P₂_adj := P₂.filter (fun y => G.Adj y_star y)
            obtain ⟨C, hC_sub, hC_clq, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G P₂_adj
            have hadj_z2y : G.Adj z₂ y_star := (Finset.mem_filter.mp hy_P₂).2.1
            have hy_not_C : y_star ∉ C :=
              fun h => G.loopless.irrefl y_star (Finset.mem_filter.mp (hC_sub h)).2
            have hz2_ne_y : z₂ ≠ y_star := fun h => G.loopless.irrefl z₂ (h ▸ hadj_z2y)
            have hz2_not_C : z₂ ∉ C :=
              fun h => G.loopless.irrefl z₂
                (Finset.mem_filter.mp ((Finset.mem_filter.mp (hC_sub h)).1)).2.1
            have hz2_not_ins : z₂ ∉ insert y_star C := by
              simp only [Finset.mem_insert, not_or]; exact ⟨hz2_ne_y, hz2_not_C⟩
            have hins_W : insert z₂ (insert y_star C) ⊆ W :=
              Finset.insert_subset_iff.mpr ⟨hz₂_W,
                Finset.insert_subset_iff.mpr ⟨hP₂_W hy_P₂,
                  hC_sub.trans ((Finset.filter_subset _ P₂).trans hP₂_W)⟩⟩
            have hins_clq : G.IsClique ((insert z₂ (insert y_star C) : Finset V) : Set V) := by
              intro u hu v hv hne
              rcases Finset.mem_insert.mp hu with rfl | hu' <;>
                rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact (hne rfl).elim
              · rcases Finset.mem_insert.mp hv' with rfl | hvC
                · exact hadj_z2y
                · exact (Finset.mem_filter.mp ((Finset.mem_filter.mp (hC_sub hvC)).1)).2.1
              · rcases Finset.mem_insert.mp hu' with rfl | huC
                · exact hadj_z2y.symm
                · exact (Finset.mem_filter.mp ((Finset.mem_filter.mp (hC_sub huC)).1)).2.1.symm
              · rcases Finset.mem_insert.mp hu' with rfl | huC <;>
                  rcases Finset.mem_insert.mp hv' with rfl | hvC
                · exact (hne rfl).elim
                · exact (Finset.mem_filter.mp (hC_sub hvC)).2
                · exact (Finset.mem_filter.mp (hC_sub huC)).2.symm
                · exact hC_clq huC hvC hne
            have hle := card_le_subCliqueNum_of_subset hins_W hins_clq
            rw [Finset.card_insert_of_notMem hz2_not_ins,
              Finset.card_insert_of_notMem hy_not_C, hC_card] at hle
            exact ⟨hW_4, by dsimp only [P₂_adj] at hle; omega⟩
          · right
            have hP₂_4non : P₂.card ≤
                4 * (P₂.filter (fun y => y ≠ y_star ∧ ¬ G.Adj y_star y)).card := by omega
            calc W.card < (2 * K₂) * P₂.card := hW_P₂
              _ ≤ (2 * K₂) * (4 * (P₂.filter (fun y => y ≠ y_star ∧ ¬ G.Adj y_star y)).card) :=
                  Nat.mul_le_mul_left _ hP₂_4non
              _ = (8 * K₂) * (P₂.filter (fun y => y ≠ y_star ∧ ¬ G.Adj y_star y)).card := by ring

end ClassicalPrivateChainCompleteGridSection

end TruthMines.ErdosHajnal
