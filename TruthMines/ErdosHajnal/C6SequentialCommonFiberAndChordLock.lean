/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6FullHeavyProbeUnification

/-!
# Sequential Common-Fiber Bridge-Hub Pinning, Macroscopic `3`-Hub Shared Fiber `F_{123}` Amplification, and `B_2(u₀)` Cross-Fiber Chord Confinement for Single-Forbidden `C_6`

This module resolves the empty/sublinear shared-fiber bottleneck (`F_{12} = ∅`, `F_{123} = ∅`)
on single-layer active cross-halves `(U_left_act, U_right_act)` by pinning each successive
non-adjacent right bridge hub directly against the previously pinned macroscopic left fiber:

1. **Wide `2 ^ 84` `(15 / 16)`-Drop Closure & Sequential Common-Fiber Hub Pinning**
   (`fifteenSixteenthsDrop_2pow84_closes_scaleFree_potential`,
   `sequential_commonBridgeFiber_hubPinning_or_denseNonEdges`): closes `(15 / 16)`-drops down to
   `W.card ≤ 2 ^ 84 * Z.card` (`12 * hE_pivot ≤ E`), and from `F_prev ⊆ W`, `U_Rn ⊆ W` either
   closes active potential, pins `w_R ∈ U_Rn` into `F_next := F_prev.filter (G.Adj w_R)` with
   `W.card < (2 ^ 26 * K_prev) * F_next.card` and `15 * a < 16 * subIndepNum G F_next`, or exposes
   `> 1 / 37` cross-fiber non-edge density between `U_JF ⊆ F_prev` and `U_JRn ⊆ U_Rn`.
2. **Macroscopic `3`-Hub Shared Fiber `F_{123}` (`> |W| / 2 ^ 80`) & `B_2(u₀)` Chord Confinement**
   (`iterated_threeHub_macroscopicSharedFiber_or_denseNonEdges`,
   `bfsLayerTwo_crossFiber_edge_forces_chord_or_twoPlusClique_of_inducedFree_cycleGraph_six`):
   extracts an independent bridge-hub triple `{z_1, z_2, z_3} ⊆ U_right_act` with
   `W.card < 2 ^ 80 * F_{123}.card` and `15 * a < 16 * subIndepNum G F_{123}`, and proves on
   `B_2(u₀)` that `{y_z, z_R}` gives `2 + subCliqueNum G (F_1 ∩ N_G(y_z)) ≤ subCliqueNum G W` while
   every cross-edge `x ~ w` between `F_1 \ N_G(y_z)` and `L_2(u₀) \ (N_G[z_R] ∪ N_G[y_z])` forces
   `y_z ~ y_R`, `y_R ~ z_R`, or `y_R ~ x`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalSequentialFiberAndChordLockSection

open Classical

/-- **`1 / 2 ^ 84`-Linear `(15 / 16)`-Drop Scale-Free Potential Closure (`12 * hE_pivot ≤ E`)**. -/
theorem fifteenSixteenthsDrop_2pow84_closes_scaleFree_potential
    {V : Type*} (G : SimpleGraph V) {W Z : Finset V} {c E : ℝ}
    (hc_pos : 0 < c) (hE_12 : 12 * ((c * Real.log 128) / (- Real.log (15 / 16))) ≤ E)
    (hW_84 : W.card ≤ 2 ^ 84 * Z.card)
    (hdrop_15 : 16 * subIndepNum G Z ≤ 15 * subIndepNum G W) :
    (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
      (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hlog_eq : Real.log (1 / (1 / ((2 : ℝ) ^ (84 : ℕ)))) = 12 * Real.log 128 := by
    have h1 : (1 / (1 / ((2 : ℝ) ^ (84 : ℕ)))) = (128 : ℝ) ^ (12 : ℕ) := by norm_num
    rw [h1, Real.log_pow]; norm_num
  have hE_ge :
      (c * Real.log (1 / (1 / ((2 : ℝ) ^ (84 : ℕ))))) / (- Real.log (15 / 16)) ≤ E := by
    rw [hlog_eq]
    have heq : (c * (12 * Real.log 128)) / (- Real.log (15 / 16)) =
        12 * ((c * Real.log 128) / (- Real.log (15 / 16))) := by ring
    rwa [heq]
  have hcard_r : (1 / ((2 : ℝ) ^ (84 : ℕ))) * (W.card : ℝ) ≤ (Z.card : ℝ) := by
    have h1 : (W.card : ℝ) ≤ ((2 : ℝ) ^ (84 : ℕ)) * (Z.card : ℝ) := by exact_mod_cast hW_84
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (84 : ℕ) := by positivity
    exact (div_le_iff₀' hpos).mpr h1 |>.trans_eq' (by ring)
  have hdrop_r : (subIndepNum G Z : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum G W : ℝ) := by
    have h1 : (16 : ℝ) * (subIndepNum G Z : ℝ) ≤ 15 * (subIndepNum G W : ℝ) := by
      exact_mod_cast hdrop_15
    linarith
  exact linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos
    (by positivity) (by norm_num) (by norm_num) (by norm_num) hE_ge hcard_r hdrop_r

/-- **Sequential Common-Fiber Bridge-Hub Pinning Directly Into `F_prev` vs. `> 1 / 37` Non-Edges**:
Given `F_prev ⊆ W` and `U_Rn ⊆ W` (`Disjoint F_prev U_Rn`, `1 ≤ W.card`, `1 ≤ a`,
`subIndepNum G W = a`, `W.card ≤ K_prev * F_prev.card`, `W.card ≤ K_R * U_Rn.card`,
`2 ^ 26 * K_prev ≤ 2 ^ 84`, `4 * K_R ≤ 2 ^ 84`, `0 < c`, `12 * hE_pivot ≤ E`) in an
`InducedFree (cycleGraph 6)` graph `G`, **either**:
1. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`,
2. **Macroscopic Shared Common-Fiber Amplification (`F_next = F_prev ∩ N_G(w_R)`)**:
   `∃ w_R ∈ U_Rn`, setting `F_next := F_prev.filter (fun z => G.Adj w_R z)`,
   **`W.card < (2 ^ 26 * K_prev) * F_next.card`**, **`15 * a < 16 * subIndepNum G F_next`**, and
   `1 + subCliqueNum G F_next ≤ subCliqueNum G W`, **or**
3. **Macroscopic Cross-Fiber Dense Non-Edges (`> 1 / 37`)**:
   `∃ U_JF ⊆ F_prev, ∃ U_JRn ⊆ U_Rn`, `3 * F_prev.card < 4 * U_JF.card`,
   `3 * U_Rn.card < 4 * U_JRn.card`, and **`U_JF.card * U_JRn.card < 37 * bipNonedges G U_JF U_JRn`**. -/
theorem sequential_commonBridgeFiber_hubPinning_or_denseNonEdges
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W F_prev U_Rn : Finset V} {a K_prev K_R : ℕ} {c E : ℝ}
    (hc_pos : 0 < c) (hE_12 : 12 * ((c * Real.log 128) / (- Real.log (15 / 16))) ≤ E)
    (hW_pos : 1 ≤ W.card) (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W = a)
    (hF_W : F_prev ⊆ W) (hR_W : U_Rn ⊆ W) (hdisj_FR : Disjoint F_prev U_Rn)
    (hKF : W.card ≤ K_prev * F_prev.card) (hKR : W.card ≤ K_R * U_Rn.card)
    (hKF_84 : 2 ^ 26 * K_prev ≤ 2 ^ 84) (hKR_84 : 4 * K_R ≤ 2 ^ 84) :
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ w_R ∈ U_Rn,
      let F_next := F_prev.filter (fun z => G.Adj w_R z)
      W.card < (2 ^ 26 * K_prev) * F_next.card ∧
      15 * a < 16 * subIndepNum G F_next ∧
      1 + subCliqueNum G F_next ≤ subCliqueNum G W) ∨
    (∃ U_JF ⊆ F_prev, ∃ U_JRn ⊆ U_Rn,
      3 * F_prev.card < 4 * U_JF.card ∧
      3 * U_Rn.card < 4 * U_JRn.card ∧
      U_JF.card * U_JRn.card < 37 * bipNonedges G U_JF U_JRn) := by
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
  have hF_pos : 1 ≤ F_prev.card := by
    by_contra h0
    have hf0 : F_prev.card = 0 := by omega
    rw [hf0, mul_zero] at hKF; omega
  have hR_pos : 1 ≤ U_Rn.card := by
    by_contra h0
    have hr0 : U_Rn.card = 0 := by omega
    rw [hr0, mul_zero] at hKR; omega
  let k_15 := (15 * a) / 16 + 1
  have hk_pos : 1 ≤ k_15 := by dsimp only [k_15]; omega
  rcases greedy_highCoverage_indepDrop_or_disjoint_indepPacking G hF_pos
      (Q := 4) (k := k_15) (by decide) hk_pos with
    ⟨U_remF, hUremF_sub, _, hF_4U, hUremF_ind⟩ |
    ⟨T_F, J_F, hTF_pos, hJF_disj, h3_4_F, hJF_props⟩
  · have h16_15 : 16 * subIndepNum G U_remF ≤ 15 * a := by
      change subIndepNum G U_remF ≤ (15 * a) / 16 + 1 - 1 at hUremF_ind; omega
    have h4_le_26 : 4 * K_prev ≤ 2 ^ 26 * K_prev :=
      Nat.mul_le_mul_right K_prev (by decide : 4 ≤ 2 ^ 26)
    exact Or.inl (hclose84 (hUremF_sub.trans hF_W) (by nlinarith) h16_15)
  · rcases greedy_highCoverage_indepDrop_or_disjoint_indepPacking G hR_pos
        (Q := 4) (k := k_15) (by decide) hk_pos with
      ⟨U_remR, hUremR_sub, _, hR_4U, hUremR_ind⟩ |
      ⟨T_Rn, J_Rn, hTRn_pos, hJRn_disj, h3_4_R, hJRn_props⟩
    · have h16_15 : 16 * subIndepNum G U_remR ≤ 15 * a := by
        change subIndepNum G U_remR ≤ (15 * a) / 16 + 1 - 1 at hUremR_ind; omega
      exact Or.inl (hclose84 (hUremR_sub.trans hR_W) (by nlinarith) h16_15)
    · rcases bipartite_crossHalf_hubPinning_or_quadraticNonEdges_of_inducedFree_cycleGraph_six
          (a := a) hfree hTF_pos hTRn_pos (D_q := 6000000) (by decide)
          hF_W hR_W hdisj_FR
          (fun u => (hJF_props u).1) (fun v => (hJRn_props v).1)
          hJF_disj hJRn_disj
          (fun u => (hJF_props u).2.1) (fun v => (hJRn_props v).2.1)
          (fun u => (hJF_props u).2.2) (fun v => (hJRn_props v).2.2) with
        ⟨v₀, w_R, hwR_J, h49_256, hclq_next⟩ | hquad_grid
      · let F_next := F_prev.filter (fun z => G.Adj w_R z)
        have hFn_W : F_next ⊆ W := (Finset.filter_subset _ F_prev).trans hF_W
        have hW_26 : W.card < (2 ^ 26 * K_prev) * F_next.card := by
          have h147 : 147 * W.card < 6144000000 * K_prev * F_next.card := by nlinarith
          have h6144 : 6144000000 ≤ 147 * 2 ^ 26 := by decide
          nlinarith
        by_cases hdrop_Fn : 16 * subIndepNum G F_next ≤ 15 * a
        · exact Or.inl (hclose84 hFn_W (hW_26.le.trans (Nat.mul_le_mul_right _ hKF_84)) hdrop_Fn)
        · right; left
          exact ⟨w_R, (hJRn_props v₀).1 hwR_J, hW_26, Nat.lt_of_not_le hdrop_Fn, hclq_next⟩
      · right; right
        let U_JF := Finset.univ.biUnion J_F
        let U_JRn := Finset.univ.biUnion J_Rn
        have hU_JF_sub : U_JF ⊆ F_prev := Finset.biUnion_subset.mpr (fun u _ => (hJF_props u).1)
        have hU_JRn_sub : U_JRn ⊆ U_Rn := Finset.biUnion_subset.mpr (fun v _ => (hJRn_props v).1)
        have h37 : U_JF.card * U_JRn.card < 37 * bipNonedges G U_JF U_JRn := by
          have h1 : 1 ≤ U_JF.card := by dsimp only [U_JF]; omega
          have h2 : 1 ≤ U_JRn.card := by dsimp only [U_JRn]; omega
          have hprod : 1 ≤ U_JF.card * U_JRn.card := Nat.mul_pos h1 h2
          change (5999999 * U_JF.card) * U_JRn.card ≤ 216000000 * bipNonedges G U_JF U_JRn at hquad_grid
          rw [Nat.mul_assoc] at hquad_grid
          omega
        exact ⟨U_JF, hU_JF_sub, U_JRn, hU_JRn_sub, h3_4_F, h3_4_R, h37⟩

/-- **Macroscopic `3`-Hub Shared Bridge Fiber `F_{123}` (`> |W| / 2 ^ 80`) vs. Cross-Fiber Dense
Non-Edges (`> 1 / 37`)**:
On `U' ⊆ W` (`64 ≤ W.card`, `1 ≤ a`, `subIndepNum G W = a`,
`∀ u ∈ U', 32 * (U'.filter (G.Adj u)).card < U'.card`, `0 < c`, `12 * hE_pivot ≤ E`) in an
`InducedFree (cycleGraph 6)` graph `G` with active cross-halves `U_left_act, U_right_act ⊆ U'`
(`Disjoint U_left_act U_right_act`, `9 * W.card < 64 * U_right_act.card`) and first bridge hub
`z₁ ∈ U_right_act` (`W.card < 2 ^ 28 * (U_left_act.filter (G.Adj z₁)).card`), **either**:
1. **Immediate Scale-Free Potential Closure**,
2. **Macroscopic Independent-Triple Shared Bridge Fiber `F_{123}`**:
   `∃ z₂ ∈ U_right_act, ∃ z₃ ∈ U_right_act` (`z₁ ≠ z₂`, `z₂ ≠ z₃`, `z₁ ≠ z₃`,
   `¬ G.Adj z₁ z₂`, `¬ G.Adj z₂ z₃`, `¬ G.Adj z₁ z₃`) such that
   `F_{123} := U_left_act.filter (fun z => G.Adj z₁ z ∧ G.Adj z₂ z ∧ G.Adj z₃ z)` satisfies
   **`W.card < 2 ^ 80 * F_{123}.card`**, **`15 * a < 16 * subIndepNum G F_{123}`**, and
   `1 + subCliqueNum G F_{123} ≤ subCliqueNum G W`, **or**
3. **Macroscopic Cross-Fiber Dense Non-Edges (`> 1 / 37`)**:
   `∃ U_A ⊆ U_left_act, ∃ U_B ⊆ U_right_act`, `Disjoint U_A U_B`,
   `W.card < 2 ^ 56 * U_A.card`, `W.card ≤ 64 * U_B.card`, and
   `U_A.card * U_B.card < 37 * bipNonedges G U_A U_B`. -/
theorem iterated_threeHub_macroscopicSharedFiber_or_denseNonEdges
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U' U_left_act U_right_act : Finset V} {z₁ : V} {a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c) (hE_12 : 12 * ((c * Real.log 128) / (- Real.log (15 / 16))) ≤ E)
    (hW_64 : 64 ≤ W.card) (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W = a)
    (hU'_W : U' ⊆ W) (hUl_U' : U_left_act ⊆ U') (hUr_U' : U_right_act ⊆ U')
    (hdisj_LR : Disjoint U_left_act U_right_act) (h9_64 : 9 * W.card < 64 * U_right_act.card)
    (hU'_deg : ∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card)
    (hz₁_Ur : z₁ ∈ U_right_act)
    (hF1_28 : W.card < 2 ^ 28 * (U_left_act.filter (fun z => G.Adj z₁ z)).card) :
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ z₂ ∈ U_right_act, ∃ z₃ ∈ U_right_act,
      z₁ ≠ z₂ ∧ z₂ ≠ z₃ ∧ z₁ ≠ z₃ ∧
      ¬ G.Adj z₁ z₂ ∧ ¬ G.Adj z₂ z₃ ∧ ¬ G.Adj z₁ z₃ ∧
      let F_123 := U_left_act.filter (fun z => G.Adj z₁ z ∧ G.Adj z₂ z ∧ G.Adj z₃ z)
      W.card < 2 ^ 80 * F_123.card ∧
      15 * a < 16 * subIndepNum G F_123 ∧
      1 + subCliqueNum G F_123 ≤ subCliqueNum G W) ∨
    (∃ U_A ⊆ U_left_act, ∃ U_B ⊆ U_right_act,
      Disjoint U_A U_B ∧
      W.card < 2 ^ 56 * U_A.card ∧
      W.card ≤ 64 * U_B.card ∧
      U_A.card * U_B.card < 37 * bipNonedges G U_A U_B) := by
  have hW_pos : 1 ≤ W.card := by omega
  have hU'_le_W : U'.card ≤ W.card := Finset.card_le_card hU'_W
  have hUl_W : U_left_act ⊆ W := hUl_U'.trans hU'_W
  have hUr_W : U_right_act ⊆ W := hUr_U'.trans hU'_W
  have hball_64 : ∀ z ∈ U',
      64 * (insert z (U'.filter (fun w => G.Adj z w))).card ≤ 2 * W.card + 62 := by
    intro z hz
    have hc := Finset.card_insert_le z (U'.filter (fun w => G.Adj z w))
    have hd := hU'_deg z hz
    omega
  let F_1 := U_left_act.filter (fun z => G.Adj z₁ z)
  let U_Rn1 := U_right_act.filter (fun w => w ≠ z₁ ∧ ¬ G.Adj z₁ w)
  have hF1_Ul : F_1 ⊆ U_left_act := Finset.filter_subset _ U_left_act
  have hRn1_Ur : U_Rn1 ⊆ U_right_act := Finset.filter_subset _ U_right_act
  have hUr_cov1 : U_right_act ⊆ U_Rn1 ∪ insert z₁ (U'.filter (fun w => G.Adj z₁ w)) := by
    intro w hw
    by_cases hwz : w = z₁
    · exact Finset.mem_union_right _ (hwz ▸ Finset.mem_insert_self w _)
    · by_cases hadj : G.Adj z₁ w
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hUr_U' hw, hadj⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwz, hadj⟩)
  have hRn1_ge : 5 * W.card < 64 * U_Rn1.card := by
    have hcov := (Finset.card_le_card hUr_cov1).trans (Finset.card_union_le _ _)
    have hb1 := hball_64 z₁ (hUr_U' hz₁_Ur)
    omega
  rcases sequential_commonBridgeFiber_hubPinning_or_denseNonEdges hfree hc_pos hE_12
      hW_pos ha_pos hW_ind (hF1_Ul.trans hUl_W) (hRn1_Ur.trans hUr_W)
      (hdisj_LR.mono hF1_Ul hRn1_Ur) (K_prev := 2 ^ 28) (K_R := 13)
      hF1_28.le (by omega) (by decide) (by decide) with
    hcl1 | ⟨z₂, hz₂_Rn1, hF12_54, _, _⟩ | ⟨U_JF1, hUJF1, U_JRn1, hUJRn1, h34_F1, h34_R1, h37_1⟩
  · exact Or.inl hcl1
  · obtain ⟨hz₂_Ur, hz₁₂_ne, hn₁₂⟩ := Finset.mem_filter.mp hz₂_Rn1
    let F_12 := F_1.filter (fun z => G.Adj z₂ z)
    have hF12_Ul : F_12 ⊆ U_left_act := (Finset.filter_subset _ F_1).trans hF1_Ul
    have h54_eq : 2 ^ 26 * 2 ^ 28 = 2 ^ 54 := by decide
    rw [h54_eq] at hF12_54
    let U_Rn2 := U_Rn1.filter (fun w => w ≠ z₂ ∧ ¬ G.Adj z₂ w)
    have hRn2_Ur : U_Rn2 ⊆ U_right_act := (Finset.filter_subset _ U_Rn1).trans hRn1_Ur
    have hRn1_cov2 : U_Rn1 ⊆ U_Rn2 ∪ insert z₂ (U'.filter (fun w => G.Adj z₂ w)) := by
      intro w hw
      by_cases hwz : w = z₂
      · exact Finset.mem_union_right _ (hwz ▸ Finset.mem_insert_self w _)
      · by_cases hadj : G.Adj z₂ w
        · exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hUr_U' (hRn1_Ur hw), hadj⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwz, hadj⟩)
    have hRn2_32 : W.card ≤ 32 * U_Rn2.card := by
      have hcov1 := (Finset.card_le_card hUr_cov1).trans (Finset.card_union_le _ _)
      have hcov2 := (Finset.card_le_card hRn1_cov2).trans (Finset.card_union_le _ _)
      have hb1 := hball_64 z₁ (hUr_U' hz₁_Ur)
      have hb2 := hball_64 z₂ (hUr_U' hz₂_Ur)
      omega
    rcases sequential_commonBridgeFiber_hubPinning_or_denseNonEdges hfree hc_pos hE_12
        hW_pos ha_pos hW_ind (hF12_Ul.trans hUl_W) (hRn2_Ur.trans hUr_W)
        (hdisj_LR.mono hF12_Ul hRn2_Ur) (K_prev := 2 ^ 54) (K_R := 32)
        hF12_54.le hRn2_32 (by decide) (by decide) with
      hcl2 | ⟨z₃, hz₃_Rn2, hF123_80, hF123_ind, hF123_clq⟩ |
      ⟨U_JF2, hUJF2, U_JRn2, hUJRn2, h34_F2, h34_R2, h37_2⟩
    · exact Or.inl hcl2
    · right; left
      obtain ⟨hz₃_Rn1, hz₂₃_ne, hn₂₃⟩ := Finset.mem_filter.mp hz₃_Rn2
      obtain ⟨hz₃_Ur, hz₁₃_ne, hn₁₃⟩ := Finset.mem_filter.mp hz₃_Rn1
      have h80_eq : 2 ^ 26 * 2 ^ 54 = 2 ^ 80 := by decide
      rw [h80_eq] at hF123_80
      have hF123_eq :
          F_12.filter (fun z => G.Adj z₃ z) =
            U_left_act.filter (fun z => G.Adj z₁ z ∧ G.Adj z₂ z ∧ G.Adj z₃ z) := by
        ext z; simp only [F_12, F_1, Finset.mem_filter]; tauto
      rw [hF123_eq] at hF123_80 hF123_ind hF123_clq
      exact ⟨z₂, hz₂_Ur, z₃, hz₃_Ur, hz₁₂_ne.symm, hz₂₃_ne.symm, hz₁₃_ne.symm,
        hn₁₂, hn₂₃, hn₁₃, hF123_80, hF123_ind, hF123_clq⟩
    · right; right
      have hUA_Ul : U_JF2 ⊆ U_left_act := hUJF2.trans hF12_Ul
      have hUB_Ur : U_JRn2 ⊆ U_right_act := hUJRn2.trans hRn2_Ur
      dsimp only [F_12] at h34_F2
      exact ⟨U_JF2, hUA_Ul, U_JRn2, hUB_Ur, hdisj_LR.mono hUA_Ul hUB_Ur,
        by omega, by omega, h37_2⟩
  · right; right
    have hUA_Ul : U_JF1 ⊆ U_left_act := hUJF1.trans hF1_Ul
    have hUB_Ur : U_JRn1 ⊆ U_right_act := hUJRn1.trans hRn1_Ur
    dsimp only [F_1] at h34_F1
    exact ⟨U_JF1, hUA_Ul, U_JRn1, hUB_Ur, hdisj_LR.mono hUA_Ul hUB_Ur,
      by omega, by omega, h37_1⟩

/-- **`B_2(u₀)` Parent-Hub `+2` Clique Jump & Cross-Fiber `6`-Cycle `(u₀, y_z, z_R, x, w, y_R)`
Chord Confinement**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, `U' ⊆ W`, `u₀ ∈ U'`, `z_R ∈ bfsLayer G U' {u₀} 2`,
and `y_z ∈ bfsLayer G U' {u₀} 1` with `G.Adj y_z z_R`.
1. **`+2` Clique Jump on `F_1 ∩ N_G(y_z)`**: For any `F_1 ⊆ W` with `∀ x ∈ F_1, G.Adj z_R x`,
   `2 + subCliqueNum G (F_1.filter (fun x => G.Adj y_z x)) ≤ subCliqueNum G W`.
2. **Cross-Fiber Edge Chord Confinement**: For any `x, w ∈ bfsLayer G U' {u₀} 2` and
   `y_R ∈ bfsLayer G U' {u₀} 1` satisfying `G.Adj z_R x`, `¬ G.Adj y_z x`, `¬ G.Adj z_R w`,
   `¬ G.Adj y_z w`, `G.Adj x w`, and `G.Adj y_R w`, at least one of
   **`G.Adj y_z y_R`**, **`G.Adj y_R z_R`**, or **`G.Adj y_R x`** holds. -/
theorem bfsLayerTwo_crossFiber_edge_forces_chord_or_twoPlusClique_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U' F_1 : Finset V} {u₀ y_z z_R : V}
    (hU'_W : U' ⊆ W) (hu₀ : u₀ ∈ U')
    (hy_z : y_z ∈ bfsLayer G U' {u₀} 1) (hz_R : z_R ∈ bfsLayer G U' {u₀} 2)
    (hadj_yz : G.Adj y_z z_R) (hF1_W : F_1 ⊆ W) (hF1_zR : ∀ x ∈ F_1, G.Adj z_R x) :
    (2 + subCliqueNum G (F_1.filter (fun x => G.Adj y_z x)) ≤ subCliqueNum G W) ∧
    (∀ {x w y_R : V},
      x ∈ bfsLayer G U' {u₀} 2 →
      w ∈ bfsLayer G U' {u₀} 2 →
      y_R ∈ bfsLayer G U' {u₀} 1 →
      G.Adj z_R x →
      ¬ G.Adj y_z x →
      ¬ G.Adj z_R w →
      ¬ G.Adj y_z w →
      G.Adj x w →
      G.Adj y_R w →
      G.Adj y_z y_R ∨ G.Adj y_R z_R ∨ G.Adj y_R x) := by
  have hyz_W : y_z ∈ W := hU'_W (bfsLayer_subset G U' {u₀} 1 hy_z)
  have hzR_W : z_R ∈ W := hU'_W (bfsLayer_subset G U' {u₀} 2 hz_R)
  refine ⟨?_, ?_⟩
  · let F_yz := F_1.filter (fun x => G.Adj y_z x)
    obtain ⟨C, hC_sub, hC_clq, hC_card⟩ := exists_isClique_card_eq_subCliqueNum G F_yz
    have hzR_not_C : z_R ∉ C :=
      fun h => G.loopless.irrefl z_R (hF1_zR z_R (Finset.mem_filter.mp (hC_sub h)).1)
    have hyz_ne_zR : y_z ≠ z_R := fun h => G.loopless.irrefl y_z (h ▸ hadj_yz)
    have hyz_not_C : y_z ∉ C :=
      fun h => G.loopless.irrefl y_z (Finset.mem_filter.mp (hC_sub h)).2
    have hyz_not_ins : y_z ∉ insert z_R C := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hyz_ne_zR, hyz_not_C⟩
    have hins_W : insert y_z (insert z_R C) ⊆ W :=
      Finset.insert_subset_iff.mpr ⟨hyz_W,
        Finset.insert_subset_iff.mpr ⟨hzR_W, hC_sub.trans ((Finset.filter_subset _ F_1).trans hF1_W)⟩⟩
    have hins_clq : G.IsClique ((insert y_z (insert z_R C) : Finset V) : Set V) := by
      intro a ha b hb hne
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hne rfl).elim
      · rcases Finset.mem_insert.mp hb' with rfl | hbC
        · exact hadj_yz
        · exact (Finset.mem_filter.mp (hC_sub hbC)).2
      · rcases Finset.mem_insert.mp ha' with rfl | haC
        · exact hadj_yz.symm
        · exact (Finset.mem_filter.mp (hC_sub haC)).2.symm
      · rcases Finset.mem_insert.mp ha' with rfl | haC <;>
          rcases Finset.mem_insert.mp hb' with rfl | hbC
        · exact (hne rfl).elim
        · exact hF1_zR b (Finset.mem_filter.mp (hC_sub hbC)).1
        · exact (hF1_zR a (Finset.mem_filter.mp (hC_sub haC)).1).symm
        · exact hC_clq haC hbC hne
    have hle := card_le_subCliqueNum_of_subset hins_W hins_clq
    rw [Finset.card_insert_of_notMem hyz_not_ins,
      Finset.card_insert_of_notMem hzR_not_C, hC_card] at hle
    dsimp only [F_yz] at hle; omega
  · intro x w y_R hx hw hy_R hzx hnyz_x hnz_w hnyz_w hxw hyR_w
    have hl1_adj : ∀ y ∈ bfsLayer G U' {u₀} 1, G.Adj u₀ y := by
      intro y hy
      obtain ⟨hy1, hy0⟩ := Finset.mem_sdiff.mp hy
      rcases (mem_iteratedBall_one_singleton_iff G hu₀).mp hy1 with ⟨_, rfl | hadj⟩
      · exact (hy0 (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self y, hu₀⟩)).elim
      · exact hadj
    have hl2_nadj : ∀ z ∈ bfsLayer G U' {u₀} 2, ¬ G.Adj u₀ z := by
      intro z hz hadj
      have hzU' : z ∈ U' := bfsLayer_subset G U' {u₀} 2 hz
      exact (Finset.mem_sdiff.mp hz).2
        ((mem_iteratedBall_one_singleton_iff G hu₀).mpr ⟨hzU', Or.inr hadj⟩)
    by_contra hnone
    push Not at hnone
    obtain ⟨hn_yy, hn_yRz, hn_yRx⟩ := hnone
    exact not_inducedCycleSix_of_inducedFree_cycleGraph_six hfree
      (x₀ := u₀) (x₁ := y_z) (x₂ := z_R) (x₃ := x) (x₄ := w) (x₅ := y_R)
      (hl1_adj y_z hy_z) hadj_yz hzx hxw hyR_w.symm (hl1_adj y_R hy_R).symm
      (hl2_nadj z_R hz_R) (hl2_nadj x hx) (hl2_nadj w hw)
      hnyz_x hnyz_w hn_yy
      hnz_w (fun h => hn_yRz h.symm) (fun h => hn_yRx h.symm)

end ClassicalSequentialFiberAndChordLockSection

end TruthMines.ErdosHajnal
