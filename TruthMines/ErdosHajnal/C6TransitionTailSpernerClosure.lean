/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TransitionTailCoreAndIteratedPrimalPeeling

/-!
# Transition-Tail `S_last` Sperner Closure and Operadic Blockade Flattening for Single-Forbidden `C_6`

This module analyzes the regularized median dual core `(D_last, P_last, S_last)` inside the
Regime-I transition tail `U_last = B_blk (Fin.last s)` isolated in
`C6TransitionTailCoreAndIteratedPrimalPeeling.lean`, proving unconditional structural and
polynomial-`α` scale-free closure theorems:

1. **Operadic Tail Complete-Blockade Flattening (`(s + 1)` + `r` → `s + r`)**
   (`completeBlockade_extend_last`):
   * Flattens any `(s + 1)`-block complete blockade `B_blk : Fin (s + 1) → Finset V` whose tail
     block `U_last = B_blk (Fin.last s)` admits an `r`-block complete blockade `X : Fin r → Finset V`
     into a single `(s + r)`-block complete blockade `B_ext : Fin (s + r) → Finset V` satisfying
     `s + (∑ t : Fin r, subCliqueNum G (X t)) ≤ subCliqueNum G W`.
2. **Transition-Tail `S_last` Supersaturated Sperner Blockade vs. `> D_last / 4` Multi-Slice Packing
   & Polynomial-`α` Global `(W.card : ℝ) ^ c` Closure**
   (`transitionTail_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six`,
   `transitionTail_multiSlice_or_scaleFreeClosure_of_inducedFree_cycleGraph_six`):
   * Executes supersaturated induced-`2K_2` + truncated-dyadic Sperner extraction inside any
     residual `R ⊆ S_last` (`3 * D_last ≤ 4 * D'`,
     `(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ)`,
     `(U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c`) using an elementary calculus-free
     `O(a ^ 3 * |W| ^ (3 * c))` bound on the dyadic bucket count.
   * Proves unconditionally for all `256 ≤ a` that iterating across `S_last` either extends `B_blk`
     into an `(s + r_loc)`-block complete blockade (`r_loc = max 2 ⌊a ^ (1 / 16)⌋`, each tail block
     of size `≥ Δ` with `(W.card : ℝ) ≤ 2 ^ 22 * a ^ 6 * (W.card : ℝ) ^ (7 * c) * Δ`), or packs
     pairwise-disjoint anchored drop slices `Z_last : Fin M_l → Finset V` inside `S_last` covering
     `D_last < 4 * (Finset.univ.biUnion Z_last).card` (hence
     `(5 / 32 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < |(Finset.univ.biUnion Z_last)|`); **and** whenever
     `(W.card : ℝ) ^ (224 * c ^ 2) ≤ (a : ℝ)` (covering every polynomial power regime `a ≥ |W| ^ η`
     at `224 * c ^ 2 ≤ η`), the Sperner branch closes the **full global active-node scale**
     `(W.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X t).card : ℝ) ^ c` directly inside `S_last ⊆ U_last ⊆ W`.
3. **Concrete Non-Vacuity Witness on `Fin 8` (`K_{2, 3, 3}` Operadic Tail Flattening)**
   (`operadic_tailBlockade_flattening_witness`):
   * Certifies an `InducedFree (cycleGraph 6)` complete tripartite graph `K_{2, 3, 3}` on `Fin 8`
     where a `2`-block transition complete blockade `({0, 1}, {2, ..., 7})` and a `2`-block tail
     complete blockade `({2, 3, 4}, {5, 6, 7})` inside `B_blk (Fin.last 1)` flatten via
     `completeBlockade_extend_last` into an exact `3`-block complete blockade attaining
     `subCliqueNum G univ = 3`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Operadic Tail Complete-Blockade Flattening & Transition-Tail `S_last` Sperner Closure -/

section ClassicalTransitionTailSpernerSection

open Classical

/-- **Operadic Tail Complete-Blockade Flattening (`(s + 1)` + `r` → `s + r`)**:
Whenever `B_blk : Fin (s + 1) → Finset V` is a complete blockade inside `W` and its tail block
`B_blk (Fin.last s)` contains an `r`-block complete blockade `X : Fin r → Finset V`, replacing the
tail block by `X` produces an `(s + r)`-block complete blockade `B_ext : Fin (s + r) → Finset V`
inside `W` satisfying `(∑ i : Fin (s + r), subCliqueNum G (B_ext i)) ≤ subCliqueNum G W` and
`s + (∑ t : Fin r, subCliqueNum G (X t)) ≤ subCliqueNum G W`. -/
theorem completeBlockade_extend_last
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W : Finset V} {s r : ℕ}
    {B_blk : Fin (s + 1) → Finset V} {X : Fin r → Finset V}
    (hB_props : ∀ j : Fin (s + 1), B_blk j ⊆ W ∧ (B_blk j).Nonempty)
    (hB_blk : IsCompleteBlockade G B_blk)
    (hX_props : ∀ t : Fin r, X t ⊆ B_blk (Fin.last s) ∧ (X t).Nonempty)
    (hX_blk : IsCompleteBlockade G X) :
    ∃ B_ext : Fin (s + r) → Finset V,
      (∀ i : Fin (s + r), B_ext i ⊆ W ∧ (B_ext i).Nonempty) ∧
      (∀ j : Fin s, B_ext ⟨j.1, by omega⟩ = B_blk j.castSucc) ∧
      (∀ t : Fin r, B_ext ⟨s + t.1, by omega⟩ = X t) ∧
      IsCompleteBlockade G B_ext ∧
      (∑ i : Fin (s + r), subCliqueNum G (B_ext i)) ≤ subCliqueNum G W ∧
      s + (∑ t : Fin r, subCliqueNum G (X t)) ≤ subCliqueNum G W := by
  let B_ext : Fin (s + r) → Finset V := fun i =>
    if h : i.1 < s then B_blk ⟨i.1, Nat.lt_succ_of_lt h⟩
    else X ⟨i.1 - s, by omega⟩
  have hcomp_mono : ∀ {A B A' B' : Finset V},
      A' ⊆ A → B' ⊆ B → IsCompletePair G A B → IsCompletePair G A' B' := by
    intro A B A' B' hA hB ⟨hdisj, hadj⟩
    exact ⟨hdisj.mono hA hB, fun x hx y hy => hadj x (hA hx) y (hB hy)⟩
  have hprops : ∀ i : Fin (s + r), B_ext i ⊆ W ∧ (B_ext i).Nonempty := by
    intro i
    dsimp only [B_ext]
    split_ifs with h
    · exact hB_props ⟨i.1, Nat.lt_succ_of_lt h⟩
    · exact ⟨((hX_props ⟨i.1 - s, by omega⟩).1).trans (hB_props (Fin.last s)).1,
        (hX_props ⟨i.1 - s, by omega⟩).2⟩
  have hleft : ∀ j : Fin s, B_ext ⟨j.1, by omega⟩ = B_blk j.castSucc := by
    intro j
    dsimp only [B_ext]
    simp only [j.2, ↓reduceDIte]
    rfl
  have hright : ∀ t : Fin r, B_ext ⟨s + t.1, by omega⟩ = X t := by
    intro t
    dsimp only [B_ext]
    have hnot : ¬ (s + t.1 < s) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    ext
    dsimp only
    omega
  have hblk : IsCompleteBlockade G B_ext := by
    intro i₁ i₂ hne
    dsimp only [B_ext]
    split_ifs with h1 h2 h2
    · exact hB_blk ⟨i₁.1, Nat.lt_succ_of_lt h1⟩ ⟨i₂.1, Nat.lt_succ_of_lt h2⟩
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · have hne_last : (⟨i₁.1, Nat.lt_succ_of_lt h1⟩ : Fin (s + 1)) ≠ Fin.last s := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last] at hv
        omega
      exact hcomp_mono (Finset.Subset.refl _) (hX_props ⟨i₂.1 - s, by omega⟩).1
        (hB_blk _ (Fin.last s) hne_last)
    · have hne_last : Fin.last s ≠ (⟨i₂.1, Nat.lt_succ_of_lt h2⟩ : Fin (s + 1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last] at hv
        omega
      exact hcomp_mono (hX_props ⟨i₁.1 - s, by omega⟩).1 (Finset.Subset.refl _)
        (hB_blk (Fin.last s) _ hne_last)
    · have hne_t : (⟨i₁.1 - s, by omega⟩ : Fin r) ≠ ⟨i₂.1 - s, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact hne (Fin.ext (by omega))
      exact hX_blk _ _ hne_t
  have hsum_le : (∑ i : Fin (s + r), subCliqueNum G (B_ext i)) ≤ subCliqueNum G W :=
    subCliqueNum_sum_le_of_isCompleteBlockade G (fun i => (hprops i).1) hblk
  have hs_add_le : s + (∑ t : Fin r, subCliqueNum G (X t)) ≤ subCliqueNum G W := by
    have hsplit : (∑ i : Fin (s + r), subCliqueNum G (B_ext i)) =
        (∑ j : Fin s, subCliqueNum G (B_ext (Fin.castAdd r j))) +
          (∑ t : Fin r, subCliqueNum G (B_ext (Fin.natAdd s t))) :=
      Fin.sum_univ_add _
    have hL : s ≤ ∑ j : Fin s, subCliqueNum G (B_ext (Fin.castAdd r j)) := by
      calc s = ∑ _j : Fin s, 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        _ ≤ ∑ j : Fin s, subCliqueNum G (B_ext (Fin.castAdd r j)) :=
            Finset.sum_le_sum (fun j _ => one_le_subCliqueNum (hprops (Fin.castAdd r j)).2)
    have hR : (∑ t : Fin r, subCliqueNum G (B_ext (Fin.natAdd s t))) =
        ∑ t : Fin r, subCliqueNum G (X t) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have heq : Fin.natAdd s t = ⟨s + t.1, by omega⟩ := by ext; simp [Fin.natAdd]
      rw [heq, hright t]
    omega
  exact ⟨B_ext, hprops, hleft, hright, hblk, hsum_le, hs_add_le⟩

/-- **Single-Step Supersaturated Sperner Blockade vs. Anchored Slice Inside the Regime-I Transition Tail**:
Let `R ⊆ S_last` (`R.Nonempty`, `S_last ⊆ U_last`, `U_last ⊆ W`) be any residual core inside the
regularized transition tail `(D_last, P_last, S_last)` (`256 ≤ a`, `subIndepNum G W ≤ a`,
`0 < c ≤ 1 / 512`, `3 * D_last ≤ 4 * D'`, `∀ u ∈ R, D' ≤ nondeg_R(u)`,
`(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ)`,
`(U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c`,
`256 * a ^ 2 * W.card < D_last ^ 2`, `8192 * a ^ 2 < D_last`). Then:
1. **Unconditional Local `r_loc`-Block Sperner Complete Blockade (`r_loc = max 2 ⌊a ^ (1 / 16)⌋`)
   vs. Anchored Drop Slice**:
   Either there exist `Δ ≥ 1` with
   `(W.card : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (W.card : ℝ) ^ (7 * c) * (Δ : ℝ)` and
   an `r_loc`-block complete blockade `X : Fin r_loc → Finset V` inside `R` (`∀ t, Δ ≤ (X t).card`),
   **or** there exists a nonempty anchored slice `Z ⊆ R` (`p, q ∈ R`, `p ≠ q`, `¬ G.Adj p q`,
   `∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z`,
   `(W.card : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (W.card : ℝ) ^ (7 * c) * (Z.card : ℝ)`)
   satisfying `2 * subIndepNum G Z ≤ a ∨ subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a`.
2. **Polynomial-`α` (`(W.card : ℝ) ^ (224 * c ^ 2) ≤ (a : ℝ)`) Global `(W.card : ℝ) ^ c` Scale-Free
   Sperner Closure**:
   Whenever `(W.card : ℝ) ^ (224 * c ^ 2) ≤ (a : ℝ)`, **either** there exists a scale-free `r`-block
   complete blockade `X : Fin r → Finset V` (`2 ≤ r`, `∀ t, X t ⊆ R ∧ (X t).Nonempty`,
   `IsCompleteBlockade G X`) closing the **full global active-node scale**
   `(W.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X t).card : ℝ) ^ c`, **or** the anchored drop slice `Z ⊆ R`
   above exists. -/
theorem transitionTail_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_last S_last R : Finset V} {a D_last D' : ℕ} {c : ℝ}
    (ha_big : 256 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 512)
    (hR_S : R ⊆ S_last) (hS_U : S_last ⊆ U_last) (hU_W : U_last ⊆ W)
    (hR_ne : R.Nonempty)
    (h3Dl_4D' : 3 * D_last ≤ 4 * D')
    (hR_minD : ∀ u ∈ R, D' ≤ (R.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (h58_Dl : (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ))
    (hUl_4Dl : (U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c)
    (h256_Dl2 : 256 * a ^ 2 * W.card < D_last ^ 2)
    (h8192_Dl : 8192 * a ^ 2 < D_last) :
    let r_loc := max 2 (Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)))
    ((∃ (Δ : ℕ) (X : Fin r_loc → Finset V),
        1 ≤ Δ ∧
        (W.card : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
          (W.card : ℝ) ^ (7 * c) * (Δ : ℝ) ∧
        (∀ t : Fin r_loc, X t ⊆ R ∧ Δ ≤ (X t).card) ∧
        IsCompleteBlockade G X) ∨
     (∃ (Z : Finset V) (p q : V),
        Z ⊆ R ∧ Z.Nonempty ∧
        p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ ¬ G.Adj p q ∧
        (∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z) ∧
        (W.card : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
          (W.card : ℝ) ^ (7 * c) * (Z.card : ℝ) ∧
        (2 * subIndepNum G Z ≤ a ∨
         subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a))) ∧
    ((W.card : ℝ) ^ (224 * c ^ (2 : ℕ)) ≤ (a : ℝ) →
      (∃ (r : ℕ) (X : Fin r → Finset V),
        2 ≤ r ∧
        (∀ t : Fin r, X t ⊆ R ∧ (X t).Nonempty) ∧
        IsCompleteBlockade G X ∧
        (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun t : Fin r => ((X t).card : ℝ) ^ c)) ∨
      (∃ (Z : Finset V) (p q : V),
        Z ⊆ R ∧ Z.Nonempty ∧
        p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ ¬ G.Adj p q ∧
        (∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z) ∧
        (W.card : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
          (W.card : ℝ) ^ (7 * c) * (Z.card : ℝ) ∧
        (2 * subIndepNum G Z ≤ a ∨
         subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a))) := by
  intro r_loc
  have ha_pos : 1 ≤ a := by omega
  have hR_U : R ⊆ U_last := hR_S.trans hS_U
  have hR_W : R ⊆ W := hR_U.trans hU_W
  have hR_le_U : R.card ≤ U_last.card := Finset.card_le_card hR_U
  have hR_le_W : R.card ≤ W.card := Finset.card_le_card hR_W
  have hW_pos : 1 ≤ W.card := le_trans hR_ne.card_pos hR_le_W
  have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW_pos
  have hR_ind_a : subIndepNum G R ≤ a := (subIndepNum_mono hR_W).trans hW_ind
  have ha_le_a2 : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
  have h2a_le_D' : 2 * a ≤ D' := by omega
  have hD'_pos : 1 ≤ D' := by omega
  have hD'_pos_r : (0 : ℝ) < (D' : ℝ) := Nat.cast_pos.mpr hD'_pos
  have h4a2R_le_D'2 : 4 * a ^ 2 * R.card ≤ D' ^ 2 := by
    have h16 : 16 * (4 * a ^ 2 * R.card) ≤ 16 * D' ^ 2 := by
      calc 16 * (4 * a ^ 2 * R.card)
          = 64 * a ^ 2 * R.card := by ring
        _ ≤ 256 * a ^ 2 * W.card := by
            calc 64 * a ^ 2 * R.card ≤ 64 * a ^ 2 * W.card := Nat.mul_le_mul_left _ hR_le_W
              _ ≤ 256 * a ^ 2 * W.card :=
                Nat.mul_le_mul_right W.card (Nat.mul_le_mul_right (a ^ 2) (by decide))
        _ ≤ D_last ^ 2 := h256_Dl2.le
        _ ≤ 9 * D_last ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
        _ = (3 * D_last) ^ 2 := by ring
        _ ≤ (4 * D') ^ 2 := Nat.pow_le_pow_left h3Dl_4D' 2
        _ = 16 * D' ^ 2 := by ring
    omega
  obtain ⟨u, huR, v, hvR, huv_ne, hnot_uv, hD3_cross⟩ :=
    exists_nonedge_crossNonedges_ge_of_minNondeg_core
      G hR_ne ha_pos hR_ind_a hR_minD h2a_le_D' h4a2R_le_D'2
  dsimp only at hD3_cross
  let A := R.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)
  let B := R.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)
  let degB : V → ℕ := fun x => (B.filter (fun y => ¬ G.Adj x y)).card
  let S_tot := ∑ x ∈ A, degB x
  change D' ^ 3 ≤ 8 * a ^ 3 * R.card * S_tot at hD3_cross
  have hD3_pos : 1 ≤ D' ^ 3 := Nat.one_le_pow 3 D' hD'_pos
  have hStot_pos : 1 ≤ S_tot := by
    by_contra h0
    have hs0 : S_tot = 0 := by omega
    rw [hs0, mul_zero] at hD3_cross; omega
  obtain ⟨A_star, Δ, hA_star_A, hA_star_ne, hΔ_pos, hΔ_le_2B, hA_star_bounds, hStot_le⟩ :=
    exists_truncated_dyadic_regularized_probe_zone A B.card degB
      (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)) hStot_pos
  have hA_le_U : A.card ≤ U_last.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hR_le_U
  have hB_le_U : B.card ≤ U_last.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hR_le_U
  have hAstar_le_U : A_star.card ≤ U_last.card :=
    (Finset.card_le_card hA_star_A).trans hA_le_U
  -- Real geometric bounds relating `U_last`, `D'`, and `W`
  have h3Dl_4D'_r : 3 * (D_last : ℝ) ≤ 4 * (D' : ℝ) := by exact_mod_cast h3Dl_4D'
  have hUl_6D' : (U_last.card : ℝ) ≤ 6 * (D' : ℝ) * (W.card : ℝ) ^ c := by
    have hwc_nn : 0 ≤ (W.card : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h1 : 3 * (U_last.card : ℝ) < 12 * (D_last : ℝ) * (W.card : ℝ) ^ c := by linarith
    have h2 : 12 * (D_last : ℝ) * (W.card : ℝ) ^ c ≤ 16 * (D' : ℝ) * (W.card : ℝ) ^ c := by
      have : 12 * (D_last : ℝ) ≤ 16 * (D' : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right this hwc_nn
    have h3 : 16 * (D' : ℝ) * (W.card : ℝ) ^ c ≤ 18 * (D' : ℝ) * (W.card : ℝ) ^ c := by
      have : 16 * (D' : ℝ) ≤ 18 * (D' : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right this hwc_nn
    linarith
  have hW_3D' : (W.card : ℝ) ≤ 3 * (D' : ℝ) * (W.card : ℝ) ^ (2 * c) := by
    have h15_32 : (15 / 32 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) ≤ (D' : ℝ) := by linarith
    have hsplit_W : (W.card : ℝ) = (W.card : ℝ) ^ (1 - 2 * c) * (W.card : ℝ) ^ (2 * c) := by
      rw [← Real.rpow_add hW_pos_r, sub_add_cancel, Real.rpow_one]
    have hwc2_nn : 0 ≤ (W.card : ℝ) ^ (2 * c) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (W.card : ℝ)
        = (W.card : ℝ) ^ (1 - 2 * c) * (W.card : ℝ) ^ (2 * c) := hsplit_W
      _ ≤ ((32 / 15 : ℝ) * (D' : ℝ)) * (W.card : ℝ) ^ (2 * c) := by
          refine mul_le_mul_of_nonneg_right ?_ hwc2_nn
          linarith
      _ ≤ 3 * (D' : ℝ) * (W.card : ℝ) ^ (2 * c) := by
          have : (32 / 15 : ℝ) * (D' : ℝ) ≤ 3 * (D' : ℝ) := by linarith
          linarith [mul_le_mul_of_nonneg_right this hwc2_nn]
  -- Bound `L_raw = Nat.log 2 ((A.card * B.card) / S_tot) + 3` by `2048 * a ^ 3 * |W| ^ (3 * c)`
  let q_quot := (A.card * B.card) / S_tot
  let L_raw := Nat.log 2 q_quot + 3
  have hL_bound : (L_raw : ℝ) ≤ 2048 * (a : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c) := by
    have hq_nat : q_quot * D' ^ 3 ≤ 8 * a ^ 3 * U_last.card ^ 3 := by
      have h1 : q_quot * S_tot ≤ U_last.card ^ 2 := by
        calc q_quot * S_tot ≤ A.card * B.card := Nat.div_mul_le_self _ _
          _ ≤ U_last.card * U_last.card := Nat.mul_le_mul hA_le_U hB_le_U
          _ = U_last.card ^ 2 := (sq U_last.card).symm
      have h2 : D' ^ 3 ≤ 8 * a ^ 3 * U_last.card * S_tot :=
        hD3_cross.trans (Nat.mul_le_mul_right S_tot (Nat.mul_le_mul_left _ hR_le_U))
      have h3 : (q_quot * D' ^ 3) * S_tot ≤ (8 * a ^ 3 * U_last.card ^ 3) * S_tot := by
        calc (q_quot * D' ^ 3) * S_tot
            = (q_quot * S_tot) * D' ^ 3 := by ring
          _ ≤ U_last.card ^ 2 * (8 * a ^ 3 * U_last.card * S_tot) := Nat.mul_le_mul h1 h2
          _ = (8 * a ^ 3 * U_last.card ^ 3) * S_tot := by ring
      exact Nat.le_of_mul_le_mul_right h3 hStot_pos
    have hq_r : (q_quot : ℝ) * (D' : ℝ) ^ (3 : ℕ) ≤
        1728 * (a : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c) * (D' : ℝ) ^ (3 : ℕ) := by
      have hcast : (q_quot : ℝ) * (D' : ℝ) ^ (3 : ℕ) ≤
          8 * (a : ℝ) ^ (3 : ℕ) * (U_last.card : ℝ) ^ (3 : ℕ) := by exact_mod_cast hq_nat
      have hUl3 : (U_last.card : ℝ) ^ (3 : ℕ) ≤
          216 * (D' : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c) := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hUl_6D' 3
        have hwc3 : ((W.card : ℝ) ^ c) ^ (3 : ℕ) = (W.card : ℝ) ^ (3 * c) := by
          rw [← Real.rpow_natCast ((W.card : ℝ) ^ c) 3,
            ← Real.rpow_mul (Nat.cast_nonneg W.card)]
          ring_nf
        calc (U_last.card : ℝ) ^ (3 : ℕ)
            ≤ (6 * (D' : ℝ) * (W.card : ℝ) ^ c) ^ (3 : ℕ) := hp
          _ = 216 * (D' : ℝ) ^ (3 : ℕ) * ((W.card : ℝ) ^ c) ^ (3 : ℕ) := by ring
          _ = 216 * (D' : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c) := by rw [hwc3]
      calc (q_quot : ℝ) * (D' : ℝ) ^ (3 : ℕ)
          ≤ 8 * (a : ℝ) ^ (3 : ℕ) * (U_last.card : ℝ) ^ (3 : ℕ) := hcast
        _ ≤ 8 * (a : ℝ) ^ (3 : ℕ) * (216 * (D' : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c)) :=
            mul_le_mul_of_nonneg_left hUl3 (by positivity)
        _ = 1728 * (a : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c) * (D' : ℝ) ^ (3 : ℕ) := by ring
    have hq_le : (q_quot : ℝ) ≤ 1728 * (a : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c) :=
      le_of_mul_le_mul_right hq_r (pow_pos hD'_pos_r 3)
    have hlog_le : (Nat.log 2 q_quot : ℝ) ≤ (q_quot : ℝ) := by
      exact_mod_cast Nat.log_le_self 2 q_quot
    have h1_le_term : (1 : ℝ) ≤ (a : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by exact_mod_cast ha_pos))
        (Real.one_le_rpow (by exact_mod_cast hW_pos) (by positivity))
    have hL_cast : (L_raw : ℝ) = (Nat.log 2 q_quot : ℝ) + 3 := by
      dsimp only [L_raw]; push_cast; ring
    linarith
  -- Master `D' ^ 3 ≤ 16 * a ^ 3 * L_raw * U_last.card * A_star.card * Δ`
  have hD3_prod : D' ^ 3 ≤ 16 * a ^ 3 * L_raw * U_last.card * A_star.card * Δ := by
    calc D' ^ 3 ≤ 8 * a ^ 3 * R.card * S_tot := hD3_cross
      _ ≤ 8 * a ^ 3 * U_last.card * (2 * L_raw * A_star.card * Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hR_le_U) hStot_le
      _ = 16 * a ^ 3 * L_raw * U_last.card * A_star.card * Δ := by ring
  -- Reusable helper turning `D' ^ 3 ≤ C_m * a ^ 3 * L_raw * U_last.card ^ 2 * M_card` into a `|W|` bound
  have hW_from_D3 : ∀ {C_m M_card : ℕ},
      D' ^ 3 ≤ C_m * a ^ 3 * L_raw * U_last.card ^ 2 * M_card →
      (W.card : ℝ) ≤ (108 * (C_m : ℝ) * 2048) * (a : ℝ) ^ (6 : ℕ) *
        (W.card : ℝ) ^ (7 * c) * (M_card : ℝ) := by
    intro C_m M_card hD3_M
    have hcast : (D' : ℝ) ^ (3 : ℕ) ≤
        (C_m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (L_raw : ℝ) *
          (U_last.card : ℝ) ^ (2 : ℕ) * (M_card : ℝ) := by exact_mod_cast hD3_M
    have hUl2 : (U_last.card : ℝ) ^ (2 : ℕ) ≤
        36 * (D' : ℝ) ^ (2 : ℕ) * (W.card : ℝ) ^ (2 * c) := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hUl_6D' 2
      have hwc2 : ((W.card : ℝ) ^ c) ^ (2 : ℕ) = (W.card : ℝ) ^ (2 * c) := by
        rw [← Real.rpow_natCast ((W.card : ℝ) ^ c) 2,
          ← Real.rpow_mul (Nat.cast_nonneg W.card)]
        ring_nf
      calc (U_last.card : ℝ) ^ (2 : ℕ)
          ≤ (6 * (D' : ℝ) * (W.card : ℝ) ^ c) ^ (2 : ℕ) := hp
        _ = 36 * (D' : ℝ) ^ (2 : ℕ) * ((W.card : ℝ) ^ c) ^ (2 : ℕ) := by ring
        _ = 36 * (D' : ℝ) ^ (2 : ℕ) * (W.card : ℝ) ^ (2 * c) := by rw [hwc2]
    have hD'_mul : (D' : ℝ) * (D' : ℝ) ^ (2 : ℕ) ≤
        (36 * (C_m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (L_raw : ℝ) *
          (W.card : ℝ) ^ (2 * c) * (M_card : ℝ)) * (D' : ℝ) ^ (2 : ℕ) := by
      calc (D' : ℝ) * (D' : ℝ) ^ (2 : ℕ)
          = (D' : ℝ) ^ (3 : ℕ) := by ring
        _ ≤ (C_m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (L_raw : ℝ) *
              (U_last.card : ℝ) ^ (2 : ℕ) * (M_card : ℝ) := hcast
        _ ≤ (C_m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (L_raw : ℝ) *
              (36 * (D' : ℝ) ^ (2 : ℕ) * (W.card : ℝ) ^ (2 * c)) * (M_card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left hUl2 (by positivity)
        _ = (36 * (C_m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (L_raw : ℝ) *
              (W.card : ℝ) ^ (2 * c) * (M_card : ℝ)) * (D' : ℝ) ^ (2 : ℕ) := by ring
    have hD'_le : (D' : ℝ) ≤ 36 * (C_m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (L_raw : ℝ) *
        (W.card : ℝ) ^ (2 * c) * (M_card : ℝ) :=
      le_of_mul_le_mul_right hD'_mul (pow_pos hD'_pos_r 2)
    have hpow_7c : (W.card : ℝ) ^ (3 * c) * (W.card : ℝ) ^ (2 * c) * (W.card : ℝ) ^ (2 * c) =
        (W.card : ℝ) ^ (7 * c) := by
      rw [← Real.rpow_add hW_pos_r, ← Real.rpow_add hW_pos_r]
      ring_nf
    calc (W.card : ℝ)
        ≤ 3 * (D' : ℝ) * (W.card : ℝ) ^ (2 * c) := hW_3D'
      _ ≤ 3 * (36 * (C_m : ℝ) * (a : ℝ) ^ (3 : ℕ) * (L_raw : ℝ) *
            (W.card : ℝ) ^ (2 * c) * (M_card : ℝ)) * (W.card : ℝ) ^ (2 * c) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hD'_le (by norm_num)
      _ ≤ 3 * (36 * (C_m : ℝ) * (a : ℝ) ^ (3 : ℕ) *
            (2048 * (a : ℝ) ^ (3 : ℕ) * (W.card : ℝ) ^ (3 * c)) *
            (W.card : ℝ) ^ (2 * c) * (M_card : ℝ)) * (W.card : ℝ) ^ (2 * c) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hL_bound (by positivity)
      _ = (108 * (C_m : ℝ) * 2048) * (a : ℝ) ^ (6 : ℕ) *
            ((W.card : ℝ) ^ (3 * c) * (W.card : ℝ) ^ (2 * c) * (W.card : ℝ) ^ (2 * c)) *
            (M_card : ℝ) := by ring
      _ = (108 * (C_m : ℝ) * 2048) * (a : ℝ) ^ (6 : ℕ) *
            (W.card : ℝ) ^ (7 * c) * (M_card : ℝ) := by rw [hpow_7c]
  have hW_le_Δ : (W.card : ℝ) ≤
      (2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (W.card : ℝ) ^ (7 * c) * (Δ : ℝ) := by
    have hD3_Δ : D' ^ 3 ≤ 16 * a ^ 3 * L_raw * U_last.card ^ 2 * Δ := by
      calc D' ^ 3 ≤ 16 * a ^ 3 * L_raw * U_last.card * A_star.card * Δ := hD3_prod
        _ ≤ 16 * a ^ 3 * L_raw * U_last.card * U_last.card * Δ :=
            Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ hAstar_le_U)
        _ = 16 * a ^ 3 * L_raw * U_last.card ^ 2 * Δ := by ring
    have h1 := hW_from_D3 hD3_Δ
    have hc_num : (108 * ((16 : ℕ) : ℝ) * 2048) ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_num (by positivity)) (by positivity))
      (Nat.cast_nonneg _))
  by_cases hhalf_drop : 2 * subIndepNum G A_star ≤ a
  · -- `A_star` itself achieves a `(1 / 2)`-multiplicative independence drop!
    have hΔ_le_2U : Δ ≤ 2 * U_last.card := hΔ_le_2B.trans (Nat.mul_le_mul_left 2 hB_le_U)
    have hD3_A : D' ^ 3 ≤ 32 * a ^ 3 * L_raw * U_last.card ^ 2 * A_star.card := by
      calc D' ^ 3 ≤ 16 * a ^ 3 * L_raw * U_last.card * A_star.card * Δ := hD3_prod
        _ ≤ 16 * a ^ 3 * L_raw * U_last.card * A_star.card * (2 * U_last.card) :=
            Nat.mul_le_mul_left _ hΔ_le_2U
        _ = 32 * a ^ 3 * L_raw * U_last.card ^ 2 * A_star.card := by ring
    have hW_le_A : (W.card : ℝ) ≤
        (2 : ℝ) ^ (24 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (W.card : ℝ) ^ (7 * c) * (A_star.card : ℝ) := by
      have h1 := hW_from_D3 hD3_A
      have hc_num : (108 * ((32 : ℕ) : ℝ) * 2048) ≤ (2 : ℝ) ^ (24 : ℕ) := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_num (by positivity)) (by positivity))
        (Nat.cast_nonneg _))
    have hslice : ∃ (Z : Finset V) (p q : V),
        Z ⊆ R ∧ Z.Nonempty ∧
        p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ ¬ G.Adj p q ∧
        (∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z) ∧
        (W.card : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
          (W.card : ℝ) ^ (7 * c) * (Z.card : ℝ) ∧
        (2 * subIndepNum G Z ≤ a ∨
         subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) := by
      refine ⟨A_star, v, u, hA_star_A.trans (Finset.filter_subset _ R), hA_star_ne,
        hvR, huR, huv_ne.symm, fun h => hnot_uv h.symm, ?_, hW_le_A, Or.inl hhalf_drop⟩
      intro z hz
      have hzA := (Finset.mem_filter.mp (hA_star_A hz)).2
      exact ⟨hzA.2.1, hzA.1, hzA.2.2.2, hzA.2.2.1⟩
    exact ⟨Or.inr hslice, fun _ => Or.inr hslice⟩
  · -- `a < 2 * k`: build the `k`-independent probe `I` in `A_star` and run Sperner!
    let k := subIndepNum G A_star
    have hk_gt : a < 2 * k := not_le.mp hhalf_drop
    have hk_pos : 1 ≤ k := by omega
    let p_a : ℝ := (a : ℝ) ^ (1 / 16 : ℝ)
    have hp_nonneg : 0 ≤ p_a := Real.rpow_nonneg (Nat.cast_nonneg a) _
    have h1_le_p : (1 : ℝ) ≤ p_a :=
      Real.one_le_rpow (by exact_mod_cast ha_pos) (by positivity)
    have h2_le_p2 : (2 : ℝ) ≤ p_a ^ (2 : ℕ) := by
      have ha_big_r : ((2 : ℝ) ^ (8 : ℕ)) ≤ (a : ℝ) := by
        have : (256 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_big
        linarith
      have hp2_eq : p_a ^ (2 : ℕ) = (a : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast p_a 2, ← Real.rpow_mul (Nat.cast_nonneg a)]
        norm_num
      rw [hp2_eq]
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ = (2 : ℝ) ^ (((8 : ℕ) : ℝ) * (1 / 8 : ℝ)) := by norm_num
        _ = ((2 : ℝ) ^ ((8 : ℕ) : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_mul (by norm_num) _ _
        _ = ((2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (a : ℝ) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow (by positivity) ha_big_r (by positivity)
    have hp13_ge48 : (48 : ℝ) ≤ p_a ^ (13 : ℕ) := by
      have hp12_ge64 : (64 : ℝ) ≤ p_a ^ (12 : ℕ) := by
        calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
          _ ≤ (p_a ^ (2 : ℕ)) ^ (6 : ℕ) := pow_le_pow_left₀ (by positivity) h2_le_p2 6
          _ = p_a ^ (12 : ℕ) := by ring
      calc (48 : ℝ) ≤ 64 * 1 := by norm_num
        _ ≤ p_a ^ (12 : ℕ) * p_a :=
            mul_le_mul hp12_ge64 h1_le_p (by norm_num) (pow_nonneg hp_nonneg 12)
        _ = p_a ^ (13 : ℕ) := by ring
    have hp16_eq : p_a ^ (16 : ℕ) = (a : ℝ) := by
      rw [← Real.rpow_natCast p_a 16, ← Real.rpow_mul (Nat.cast_nonneg a)]
      norm_num
    let d₀ : ℕ := Nat.floor p_a + 1
    have hd₀_ge2 : 2 ≤ d₀ := by
      have h1_cast : ((1 : ℕ) : ℝ) ≤ p_a := by rw [Nat.cast_one]; exact h1_le_p
      have hfl : 1 ≤ Nat.floor p_a := Nat.le_floor h1_cast
      dsimp only [d₀]; omega
    have hd₀_sub_le : ((d₀ - 1 : ℕ) : ℝ) ≤ p_a := by
      have heq : d₀ - 1 = Nat.floor p_a := by dsimp only [d₀]; omega
      rw [heq]; exact Nat.floor_le hp_nonneg
    obtain ⟨JA, hJA_star, hJA_ind, hJA_card⟩ := exists_isIndepSet_card_eq_subIndepNum G A_star
    have hcard_eq : Fintype.card {x // x ∈ JA} = k := by rw [Fintype.card_coe, hJA_card]
    let eA : Fin k ≃ {x // x ∈ JA} :=
      (finCongr hcard_eq.symm).trans (Fintype.equivFin {x // x ∈ JA}).symm
    let I : Fin k → V := fun i => (eA i).1
    have hI_inj : Function.Injective I := fun i₁ i₂ h => eA.injective (Subtype.ext h)
    have hI_star : ∀ i : Fin k, I i ∈ A_star := fun i => hJA_star (eA i).2
    have hI_A : ∀ i : Fin k, I i ∈ A := fun i => hA_star_A (hI_star i)
    have hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j) :=
      fun i j hij => hJA_ind (eA i).2 (eA j).2 (fun h => hij (hI_inj h))
    have hI_upper : ∀ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card ≤ Δ := by
      intro i
      have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
          B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
      rw [hsym]
      exact (hA_star_bounds (I i) (hI_star i)).1
    let S₁ := ∑ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card
    have hkΔ_le_2S₁ : k * Δ ≤ 2 * S₁ := by
      calc k * Δ = ∑ _i : Fin k, Δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin k, 2 * (B.filter (fun y => ¬ G.Adj y (I i))).card := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
                B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
            rw [hsym]
            exact (hA_star_bounds (I i) (hI_star i)).2
        _ = 2 * S₁ := by rw [← Finset.mul_sum]
    -- Common Sperner runner for any `r_use` satisfying `2 ≤ r_use` and `(r_use : ℝ) ≤ 3 * p_a`
    have hrun_sperner : ∀ {r_use : ℕ}, 2 ≤ r_use → (r_use : ℝ) ≤ 3 * p_a →
        (∃ X : Fin r_use → Finset V,
          (∀ t : Fin r_use, X t ⊆ R ∧ Δ ≤ (X t).card) ∧ IsCompleteBlockade G X) ∨
        (∃ (Z : Finset V) (p q : V),
          Z ⊆ R ∧ Z.Nonempty ∧
          p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ ¬ G.Adj p q ∧
          (∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z) ∧
          (W.card : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
            (W.card : ℝ) ^ (7 * c) * (Z.card : ℝ) ∧
          (2 * subIndepNum G Z ≤ a ∨
           subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) := by
      intro r_use hr_ge2 hr_le_3p
      have h4d2r_le_k : 2 * (4 * (d₀ - 1) ^ 2 * r_use) ≤ k := by
        have h_real : ((2 * (4 * (d₀ - 1) ^ 2 * r_use) : ℕ) : ℝ) ≤ (k : ℝ) := by
          have hcast : ((2 * (4 * (d₀ - 1) ^ 2 * r_use) : ℕ) : ℝ) =
              8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r_use : ℝ) := by push_cast; ring
          rw [hcast]
          have hd_sq : ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ p_a ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hd₀_sub_le 2
          have hprod : 8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r_use : ℝ) ≤ 24 * p_a ^ (3 : ℕ) := by
            calc 8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r_use : ℝ)
                ≤ 8 * p_a ^ (2 : ℕ) * (3 * p_a) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hd_sq (by norm_num)) hr_le_3p
                    (Nat.cast_nonneg _) (by positivity)
              _ = 24 * p_a ^ (3 : ℕ) := by ring
          have h48_le_p16 : 48 * p_a ^ (3 : ℕ) ≤ p_a ^ (16 : ℕ) := by
            calc 48 * p_a ^ (3 : ℕ) ≤ p_a ^ (13 : ℕ) * p_a ^ (3 : ℕ) :=
                  mul_le_mul_of_nonneg_right hp13_ge48 (pow_nonneg hp_nonneg 3)
              _ = p_a ^ (16 : ℕ) := by ring
          have ha_lt_2k_r : (a : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk_gt
          linarith
        exact_mod_cast h_real
      have hd₀_le_k : d₀ ≤ k := by
        have hsq : d₀ - 1 ≤ (d₀ - 1) ^ 2 := Nat.le_self_pow (by decide) _
        have hmul : d₀ - 1 ≤ (d₀ - 1) ^ 2 * r_use :=
          hsq.trans (Nat.le_mul_of_pos_right _ (by omega))
        have h4 : 4 * (d₀ - 1) ≤ 4 * (d₀ - 1) ^ 2 * r_use := by
          calc 4 * (d₀ - 1) ≤ 4 * ((d₀ - 1) ^ 2 * r_use) := Nat.mul_le_mul_left 4 hmul
            _ = 4 * (d₀ - 1) ^ 2 * r_use := by ring
        omega
      have hS₁_large : 4 * (d₀ - 1) ^ 2 * r_use * Δ ≤ S₁ := by
        have h2 : 2 * (4 * (d₀ - 1) ^ 2 * r_use * Δ) ≤ 2 * S₁ := by
          calc 2 * (4 * (d₀ - 1) ^ 2 * r_use * Δ)
              = (2 * (4 * (d₀ - 1) ^ 2 * r_use)) * Δ := by ring
            _ ≤ k * Δ := Nat.mul_le_mul_right Δ h4d2r_le_k
            _ ≤ 2 * S₁ := hkΔ_le_2S₁
        omega
      rcases uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six
          hfree (U := R) hnot_uv hd₀_ge2 hd₀_le_k hΔ_pos I hI_inj hI_A hI_ind hI_upper hS₁_large with
        ⟨_d, X, _, _, hX_props, hX_blk⟩ | ⟨hS₁_le_Bge, hBge_drop⟩
      · left
        exact ⟨X, fun t => ⟨(hX_props t).1.trans (Finset.filter_subset _ R),
          (hX_props t).2.1⟩, hX_blk⟩
      · right
        let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
        have hk_Δ_4 : k * Δ ≤ k * (4 * B_ge.card) := by
          calc k * Δ ≤ 2 * S₁ := hkΔ_le_2S₁
            _ ≤ 2 * (2 * k * B_ge.card) := Nat.mul_le_mul_left 2 hS₁_le_Bge
            _ = k * (4 * B_ge.card) := by ring
        have hΔ_le_4B : Δ ≤ 4 * B_ge.card := Nat.le_of_mul_le_mul_left hk_Δ_4 hk_pos
        have hBge_ne : B_ge.Nonempty := Finset.card_pos.mp (by omega)
        have hBge_R : B_ge ⊆ R := (Finset.filter_subset _ B).trans (Finset.filter_subset _ R)
        have hW_le_Bge : (W.card : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
            (W.card : ℝ) ^ (7 * c) * (B_ge.card : ℝ) := by
          have hΔ_4B_r : (Δ : ℝ) ≤ 4 * (B_ge.card : ℝ) := by exact_mod_cast hΔ_le_4B
          calc (W.card : ℝ)
              ≤ (2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (W.card : ℝ) ^ (7 * c) * (Δ : ℝ) :=
                hW_le_Δ
            _ ≤ (2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (W.card : ℝ) ^ (7 * c) *
                  (4 * (B_ge.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hΔ_4B_r (by positivity)
            _ = (2 : ℝ) ^ (24 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
                  (W.card : ℝ) ^ (7 * c) * (B_ge.card : ℝ) := by ring
        have hdrop_a : subIndepNum G B_ge + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a := by
          have h1 : subIndepNum G B_ge + d₀ ≤ a := hBge_drop.trans hR_ind_a
          dsimp only [d₀, p_a] at h1; omega
        refine ⟨B_ge, u, v, hBge_R, hBge_ne, huR, hvR, huv_ne, hnot_uv, ?_,
          hW_le_Bge, Or.inr hdrop_a⟩
        intro z hz
        have hzB := (Finset.mem_filter.mp ((Finset.filter_subset _ B) hz)).2
        exact ⟨hzB.1, hzB.2.1, hzB.2.2.1, hzB.2.2.2⟩
    refine ⟨?_, ?_⟩
    · -- 1. Unconditional `r_loc` branch
      have hrloc_ge2 : 2 ≤ r_loc := le_max_left 2 _
      have hrloc_le : (r_loc : ℝ) ≤ 3 * p_a := by
        have hfl : (Nat.floor p_a : ℝ) ≤ p_a := Nat.floor_le hp_nonneg
        have hmax_r : (r_loc : ℝ) = max (2 : ℝ) (Nat.floor p_a : ℝ) := by
          dsimp only [r_loc]; exact_mod_cast rfl
        rw [hmax_r]
        exact max_le (by linarith) (by linarith)
      rcases hrun_sperner hrloc_ge2 hrloc_le with ⟨X, hX_R, hX_blk⟩ | hslice
      · exact Or.inl ⟨Δ, X, hΔ_pos, hW_le_Δ, hX_R, hX_blk⟩
      · exact Or.inr hslice
    · -- 2. Polynomial-`α` (`|W| ^ (224 * c ^ 2) ≤ a`) global `|W| ^ c` closure branch
      intro hpoly_a
      have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
      have hratio_rpow_le : ((W.card : ℝ) / (Δ : ℝ)) ^ c ≤ 2 * p_a := by
        have hdiv_le : (W.card : ℝ) / (Δ : ℝ) ≤
            ((2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ)) * (W.card : ℝ) ^ (7 * c) := by
          rw [div_le_iff₀ hΔ_pos_r]
          linarith
        have hf1 : ((2 : ℝ) ^ (22 : ℕ)) ^ c ≤ 2 := by
          have h22_512 : ((2 : ℝ) ^ (22 : ℕ)) ≤ (2 : ℝ) ^ (512 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (by decide)
          calc ((2 : ℝ) ^ (22 : ℕ)) ^ c
              ≤ ((2 : ℝ) ^ (512 : ℕ)) ^ c :=
                Real.rpow_le_rpow (by positivity) h22_512 hc_pos.le
            _ ≤ ((2 : ℝ) ^ (512 : ℕ)) ^ (1 / 512 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hc_le
            _ = (2 : ℝ) := by
                rw [← Real.rpow_natCast (2 : ℝ) 512, ← Real.rpow_mul (by norm_num)]
                norm_num
        have hf2 : ((a : ℝ) ^ (6 : ℕ)) ^ c ≤ (a : ℝ) ^ (1 / 32 : ℝ) := by
          rw [← Real.rpow_natCast (a : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg a)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha_pos) (by linarith)
        have hf3 : ((W.card : ℝ) ^ (7 * c)) ^ c ≤ (a : ℝ) ^ (1 / 32 : ℝ) := by
          have h1 : ((W.card : ℝ) ^ (7 * c)) ^ c =
              ((W.card : ℝ) ^ (224 * c ^ (2 : ℕ))) ^ (1 / 32 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg W.card),
              ← Real.rpow_mul (Nat.cast_nonneg W.card)]
            congr 1; ring
          rw [h1]
          exact Real.rpow_le_rpow (by positivity) hpoly_a (by positivity)
        have hp_prod : (2 : ℝ) * (a : ℝ) ^ (1 / 32 : ℝ) * (a : ℝ) ^ (1 / 32 : ℝ) = 2 * p_a := by
          have hadd : (a : ℝ) ^ (1 / 32 : ℝ) * (a : ℝ) ^ (1 / 32 : ℝ) = p_a := by
            dsimp only [p_a]
            rw [← Real.rpow_add (Nat.cast_pos.mpr ha_pos)]
            norm_num
          calc (2 : ℝ) * (a : ℝ) ^ (1 / 32 : ℝ) * (a : ℝ) ^ (1 / 32 : ℝ)
              = 2 * ((a : ℝ) ^ (1 / 32 : ℝ) * (a : ℝ) ^ (1 / 32 : ℝ)) := by ring
            _ = 2 * p_a := by rw [hadd]
        calc ((W.card : ℝ) / (Δ : ℝ)) ^ c
            ≤ (((2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ)) * (W.card : ℝ) ^ (7 * c)) ^ c :=
              Real.rpow_le_rpow (by positivity) hdiv_le hc_pos.le
          _ = (((2 : ℝ) ^ (22 : ℕ)) ^ c * ((a : ℝ) ^ (6 : ℕ)) ^ c) *
                ((W.card : ℝ) ^ (7 * c)) ^ c := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ (2 * (a : ℝ) ^ (1 / 32 : ℝ)) * (a : ℝ) ^ (1 / 32 : ℝ) := by
              refine mul_le_mul ?_ hf3 (by positivity) (by positivity)
              exact mul_le_mul hf1 hf2 (by positivity) (by norm_num)
          _ = 2 * p_a := hp_prod
      let r : ℕ := max 2 (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c))
      have hr_ge2 : 2 ≤ r := le_max_left 2 _
      have hratio_le_r : ((W.card : ℝ) / (Δ : ℝ)) ^ c ≤ (r : ℝ) := by
        calc ((W.card : ℝ) / (Δ : ℝ)) ^ c
            ≤ (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c) : ℝ) := Nat.le_ceil _
          _ ≤ (r : ℝ) := by exact_mod_cast le_max_right 2 _
      have hr_le_3p : (r : ℝ) ≤ 3 * p_a := by
        have hceil_le : (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c) : ℝ) ≤ 3 * p_a := by
          have hlt := (Nat.ceil_lt_add_one (by positivity :
            0 ≤ ((W.card : ℝ) / (Δ : ℝ)) ^ c)).le
          linarith
        have hmax_r : (r : ℝ) = max (2 : ℝ) (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c) : ℝ) := by
          dsimp only [r]; exact_mod_cast rfl
        rw [hmax_r]
        exact max_le (by linarith) hceil_le
      rcases hrun_sperner hr_ge2 hr_le_3p with ⟨X, hX_R, hX_blk⟩ | hslice
      · left
        refine ⟨r, X, hr_ge2, fun t => ⟨(hX_R t).1,
          Finset.card_pos.mp (hΔ_pos.trans (hX_R t).2)⟩, hX_blk, ?_⟩
        have hΔ_rpow_pos : 0 < (Δ : ℝ) ^ c := Real.rpow_pos_of_pos hΔ_pos_r c
        have hW_rpow_le : (W.card : ℝ) ^ c ≤ (r : ℝ) * (Δ : ℝ) ^ c := by
          rw [← div_le_iff₀ hΔ_rpow_pos,
            ← Real.div_rpow (Nat.cast_nonneg W.card) hΔ_pos_r.le c]
          exact hratio_le_r
        calc (W.card : ℝ) ^ c
            ≤ (r : ℝ) * (Δ : ℝ) ^ c := hW_rpow_le
          _ = Finset.univ.sum (fun _t : Fin r => (Δ : ℝ) ^ c) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ Finset.univ.sum (fun t : Fin r => ((X t).card : ℝ) ^ c) := by
              refine Finset.sum_le_sum (fun t _ => ?_)
              exact Real.rpow_le_rpow hΔ_pos_r.le (by exact_mod_cast (hX_R t).2) hc_pos.le
      · exact Or.inr hslice

/-- **Iterated Transition-Tail `S_last` Multi-Slice Packing, Operadic `(s + r_loc)`-Blockade
Extension, & Polynomial-`α` Global `(W.card : ℝ) ^ c` Closure**:
Let `B_blk : Fin (s + 1) → Finset V` be a complete blockade inside `W` whose tail block
`U_last = B_blk (Fin.last s)` carries a regularized median dual core `(D_last, P_last, S_last)`
(`256 ≤ a`, `subIndepNum G W ≤ a`, `0 < c ≤ 1 / 512`, `S_last ⊆ U_last`,
`U_last.card < 2 * S_last.card`, `∀ u ∈ S_last, D_last ≤ nondeg_{S_last}(u)`,
`(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ)`,
`(U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c`,
`256 * a ^ 2 * W.card < D_last ^ 2`, `8192 * a ^ 2 < D_last`).
Iterating `transitionTail_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six` across
`R = S_last \ U_cov` while `4 * U_cov.card ≤ D_last` proves:
1. **Unconditional (`∀ a ≥ 256`) Operadic `(s + r_loc)`-Blockade Extension vs. `> D_last / 4`
   Disjoint Anchored Multi-Slice Packing**:
   Either `B_blk` flattens into an `(s + r_loc)`-block complete blockade
   `B_ext : Fin (s + r_loc) → Finset V` inside `W` (`r_loc = max 2 ⌊a ^ (1 / 16)⌋`) whose last
   `r_loc` blocks lie in `S_last` and each have size `≥ Δ` (`1 ≤ Δ`,
   `(W.card : ℝ) ≤ 2 ^ 22 * a ^ 6 * (W.card : ℝ) ^ (7 * c) * Δ`), **or** `S_last` admits `1 ≤ M_l`
   pairwise-disjoint nonempty anchored drop slices `Z_last : Fin M_l → Finset V` covering
   `D_last < 4 * (Finset.univ.biUnion Z_last).card`,
   `(5 / 32 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < ((Finset.univ.biUnion Z_last).card : ℝ)`, and
   `(U_last.card : ℝ) < 16 * ((Finset.univ.biUnion Z_last).card : ℝ) * (W.card : ℝ) ^ c`.
2. **Polynomial-`α` (`(W.card : ℝ) ^ (224 * c ^ 2) ≤ (a : ℝ)`) Global `(W.card : ℝ) ^ c` Scale-Free
   Closure vs. `> D_last / 4` Anchored Multi-Slice Packing**:
   Whenever `(W.card : ℝ) ^ (224 * c ^ 2) ≤ (a : ℝ)`, **either** there exists an `r`-block complete
   blockade `X : Fin r → Finset V` (`2 ≤ r`, `∀ t, X t ⊆ S_last ∧ (X t).Nonempty`) closing the
   **full global active-node scale** `(W.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X t).card : ℝ) ^ c`, **or**
   `S_last` admits the `> D_last / 4` anchored multi-slice packing above. -/
theorem transitionTail_multiSlice_or_scaleFreeClosure_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_last : Finset V} {s a D_last : ℕ} {c : ℝ}
    {B_blk : Fin (s + 1) → Finset V}
    (ha_big : 256 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 512)
    (hB_props : ∀ j : Fin (s + 1), B_blk j ⊆ W ∧ (B_blk j).Nonempty)
    (hB_blk : IsCompleteBlockade G B_blk)
    (hS_U : S_last ⊆ B_blk (Fin.last s))
    (hU_2S : (B_blk (Fin.last s)).card < 2 * S_last.card)
    (hS_minD : ∀ u ∈ S_last, D_last ≤ (S_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (h58_Dl : (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ))
    (hUl_4Dl : ((B_blk (Fin.last s)).card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c)
    (h256_Dl2 : 256 * a ^ 2 * W.card < D_last ^ 2)
    (h8192_Dl : 8192 * a ^ 2 < D_last) :
    let U_last := B_blk (Fin.last s)
    let r_loc := max 2 (Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)))
    let SlicePack : Prop :=
      ∃ (M_l : ℕ) (Z_last : Fin M_l → Finset V) (p_l q_l : Fin M_l → V),
        1 ≤ M_l ∧
        ((Finset.univ : Finset (Fin M_l)) : Set (Fin M_l)).PairwiseDisjoint Z_last ∧
        (∀ j : Fin M_l,
          Z_last j ⊆ S_last ∧ (Z_last j).Nonempty ∧
          p_l j ∈ S_last ∧ q_l j ∈ S_last ∧ p_l j ≠ q_l j ∧ ¬ G.Adj (p_l j) (q_l j) ∧
          (∀ z ∈ Z_last j, z ≠ p_l j ∧ z ≠ q_l j ∧ G.Adj (p_l j) z ∧ ¬ G.Adj (q_l j) z) ∧
          (2 * subIndepNum G (Z_last j) ≤ a ∨
           subIndepNum G (Z_last j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) ∧
        D_last < 4 * (Finset.univ.biUnion Z_last).card ∧
        (5 / 32 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) <
          ((Finset.univ.biUnion Z_last).card : ℝ) ∧
        (U_last.card : ℝ) <
          16 * ((Finset.univ.biUnion Z_last).card : ℝ) * (W.card : ℝ) ^ c
    ((∃ (Δ : ℕ) (B_ext : Fin (s + r_loc) → Finset V),
        1 ≤ Δ ∧
        (W.card : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
          (W.card : ℝ) ^ (7 * c) * (Δ : ℝ) ∧
        (∀ i : Fin (s + r_loc), B_ext i ⊆ W ∧ (B_ext i).Nonempty) ∧
        (∀ t : Fin r_loc, B_ext ⟨s + t.1, by omega⟩ ⊆ S_last ∧
          Δ ≤ (B_ext ⟨s + t.1, by omega⟩).card) ∧
        IsCompleteBlockade G B_ext ∧
        s + r_loc ≤ subCliqueNum G W) ∨
     SlicePack) ∧
    ((W.card : ℝ) ^ (224 * c ^ (2 : ℕ)) ≤ (a : ℝ) →
      (∃ (r : ℕ) (X : Fin r → Finset V),
        2 ≤ r ∧
        (∀ t : Fin r, X t ⊆ S_last ∧ X t ⊆ W ∧ (X t).Nonempty) ∧
        IsCompleteBlockade G X ∧
        (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun t : Fin r => ((X t).card : ℝ) ^ c)) ∨
      SlicePack) := by
  intro U_last r_loc SlicePack
  have hU_W : U_last ⊆ W := (hB_props (Fin.last s)).1
  have hDl_pos : 1 ≤ D_last := by omega
  have hS_ne : S_last.Nonempty := by
    have hU_pos : 1 ≤ U_last.card := (hB_props (Fin.last s)).2.card_pos
    exact Finset.card_pos.mp (by omega)
  have hDl_le_S : D_last ≤ S_last.card := by
    obtain ⟨u₀, hu₀⟩ := hS_ne
    exact (hS_minD u₀ hu₀).trans (Finset.card_le_card (Finset.filter_subset _ S_last))
  have hmk_pack : ∀ {M : ℕ} {Z : Fin M → Finset V} {p q : Fin M → V},
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z →
      (∀ j : Fin M,
        Z j ⊆ S_last ∧ (Z j).Nonempty ∧
        p j ∈ S_last ∧ q j ∈ S_last ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
        (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
        (2 * subIndepNum G (Z j) ≤ a ∨
         subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) →
      D_last < 4 * (Finset.univ.biUnion Z).card →
      SlicePack := by
    intro M Z p q hdisj hprops hDl_lt
    have hM_pos : 1 ≤ M := by
      by_contra h0
      have hm0 : M = 0 := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.biUnion Z).card)
      obtain ⟨j, _, _⟩ := Finset.mem_biUnion.mp hx
      exact Fin.elim0 (hm0 ▸ j)
    have hDl_r : (D_last : ℝ) < 4 * ((Finset.univ.biUnion Z).card : ℝ) := by
      exact_mod_cast hDl_lt
    have h5_32 : (5 / 32 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) <
        ((Finset.univ.biUnion Z).card : ℝ) := by linarith
    have h16_U : (U_last.card : ℝ) <
        16 * ((Finset.univ.biUnion Z).card : ℝ) * (W.card : ℝ) ^ c := by
      have hwc_nn : 0 ≤ (W.card : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h1 : 4 * (D_last : ℝ) * (W.card : ℝ) ^ c ≤
          16 * ((Finset.univ.biUnion Z).card : ℝ) * (W.card : ℝ) ^ c :=
        mul_le_mul_of_nonneg_right (by linarith) hwc_nn
      linarith
    exact ⟨M, Z, p, q, hM_pos, hdisj, hprops, hDl_lt, h5_32, h16_U⟩
  -- Residual helper when `4 * U_cov.card ≤ D_last`
  have hres_setup : ∀ {U_cov : Finset V}, U_cov ⊆ S_last → 4 * U_cov.card ≤ D_last →
      (S_last \ U_cov).Nonempty ∧
      3 * D_last ≤ 4 * (D_last - U_cov.card) ∧
      ∀ u ∈ S_last \ U_cov,
        D_last - U_cov.card ≤
          ((S_last \ U_cov).filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card := by
    intro U_cov hU_sub h4U
    have hsplit_card : (S_last \ U_cov).card + U_cov.card = S_last.card :=
      Finset.card_sdiff_add_card_eq_card hU_sub
    refine ⟨Finset.card_pos.mp (by omega), by omega, fun u huR => ?_⟩
    have huS : u ∈ S_last := (Finset.mem_sdiff.mp huR).1
    have hsub_u : S_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) ⊆
        (S_last \ U_cov).filter (fun w => u ≠ w ∧ ¬ G.Adj u w) ∪ U_cov := by
      intro w hw
      obtain ⟨hwS, hwP⟩ := Finset.mem_filter.mp hw
      by_cases hwU : w ∈ U_cov
      · exact Finset.mem_union_right _ hwU
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwS, hwU⟩, hwP⟩)
    have hle := (hS_minD u huS).trans
      ((Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _))
    omega
  -- Append helper extending `(M, Z, p, q)` by a new slice `(Z_new, p_new, q_new)` inside `S_last \ biUnion Z`
  have happend : ∀ {M : ℕ} {Z : Fin M → Finset V} {p q : Fin M → V}
      {Z_new : Finset V} {p_new q_new : V},
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z →
      (∀ j : Fin M,
        Z j ⊆ S_last ∧ (Z j).Nonempty ∧
        p j ∈ S_last ∧ q j ∈ S_last ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
        (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
        (2 * subIndepNum G (Z j) ≤ a ∨
         subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) →
      Z_new ⊆ S_last \ Finset.univ.biUnion Z →
      Z_new.Nonempty →
      p_new ∈ S_last → q_new ∈ S_last → p_new ≠ q_new → ¬ G.Adj p_new q_new →
      (∀ z ∈ Z_new, z ≠ p_new ∧ z ≠ q_new ∧ G.Adj p_new z ∧ ¬ G.Adj q_new z) →
      (2 * subIndepNum G Z_new ≤ a ∨
       subIndepNum G Z_new + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) →
      ∃ (Z' : Fin (M + 1) → Finset V) (p' q' : Fin (M + 1) → V),
        ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint Z' ∧
        (∀ j : Fin (M + 1),
          Z' j ⊆ S_last ∧ (Z' j).Nonempty ∧
          p' j ∈ S_last ∧ q' j ∈ S_last ∧ p' j ≠ q' j ∧ ¬ G.Adj (p' j) (q' j) ∧
          (∀ z ∈ Z' j, z ≠ p' j ∧ z ≠ q' j ∧ G.Adj (p' j) z ∧ ¬ G.Adj (q' j) z) ∧
          (2 * subIndepNum G (Z' j) ≤ a ∨
           subIndepNum G (Z' j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) ∧
        (Finset.univ.biUnion Z).card < (Finset.univ.biUnion Z').card := by
    intro M Z p q Z_new p_new q_new hdisj hprops hZ_sub hZ_ne hpS hqS hpq hnot_pq hanc hdrop
    let Z' : Fin (M + 1) → Finset V := Fin.snoc Z Z_new
    let p' : Fin (M + 1) → V := Fin.snoc p p_new
    let q' : Fin (M + 1) → V := Fin.snoc q q_new
    have hdisj_new : ∀ j : Fin M, Disjoint (Z j) Z_new := by
      intro j
      refine Finset.disjoint_left.mpr (fun x hxj hxnew => ?_)
      exact (Finset.mem_sdiff.mp (hZ_sub hxnew)).2
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩)
    have hdisj' : ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint Z' := by
      intro i₁ _ i₂ _ hne
      change Disjoint (Z' i₁) (Z' i₂)
      revert hne
      refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun j₂ _ => ?_) i₂
        dsimp only [Z']; rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hdisj_new j₂).symm
      · refine Fin.lastCases (fun _ => ?_) (fun j₂ hne12 => ?_) i₂
        · dsimp only [Z']; rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact hdisj_new j₁
        · dsimp only [Z']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hdisj (Finset.mem_univ j₁) (Finset.mem_univ j₂)
            (fun h => hne12 (congrArg Fin.castSucc h))
    have hprops' : ∀ j : Fin (M + 1),
        Z' j ⊆ S_last ∧ (Z' j).Nonempty ∧
        p' j ∈ S_last ∧ q' j ∈ S_last ∧ p' j ≠ q' j ∧ ¬ G.Adj (p' j) (q' j) ∧
        (∀ z ∈ Z' j, z ≠ p' j ∧ z ≠ q' j ∧ G.Adj (p' j) z ∧ ¬ G.Adj (q' j) z) ∧
        (2 * subIndepNum G (Z' j) ≤ a ∨
         subIndepNum G (Z' j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) := by
      refine Fin.lastCases ?_ (fun j => ?_)
      · dsimp only [Z', p', q']; rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
        exact ⟨hZ_sub.trans Finset.sdiff_subset, hZ_ne, hpS, hqS, hpq, hnot_pq, hanc, hdrop⟩
      · dsimp only [Z', p', q']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hprops j
    have hbi_eq : Finset.univ.biUnion Z' = Finset.univ.biUnion Z ∪ Z_new := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hxi⟩
        refine Fin.lastCases (fun h => Or.inr ?_) (fun j h => Or.inl ⟨j, ?_⟩) i hxi
        · dsimp only [Z'] at h; rwa [Fin.snoc_last] at h
        · dsimp only [Z'] at h; rwa [Fin.snoc_castSucc] at h
      · rintro (⟨j, hxj⟩ | hxnew)
        · refine ⟨j.castSucc, ?_⟩; dsimp only [Z']; rwa [Fin.snoc_castSucc]
        · refine ⟨Fin.last M, ?_⟩; dsimp only [Z']; rwa [Fin.snoc_last]
    have hdisj_bi : Disjoint (Finset.univ.biUnion Z) Z_new :=
      Finset.disjoint_left.mpr (fun x hxU hxnew => (Finset.mem_sdiff.mp (hZ_sub hxnew)).2 hxU)
    have hlt_card : (Finset.univ.biUnion Z).card < (Finset.univ.biUnion Z').card := by
      rw [hbi_eq, Finset.card_union_of_disjoint hdisj_bi]
      have := hZ_ne.card_pos
      omega
    exact ⟨Z', p', q', hdisj', hprops', hlt_card⟩
  refine ⟨?_, ?_⟩
  · -- Part 1: unconditional fuel loop
    have hloop₁ : ∀ (fuel M : ℕ) (Z : Fin M → Finset V) (p q : Fin M → V),
        ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z →
        (∀ j : Fin M,
          Z j ⊆ S_last ∧ (Z j).Nonempty ∧
          p j ∈ S_last ∧ q j ∈ S_last ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
          (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
          (2 * subIndepNum G (Z j) ≤ a ∨
           subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) →
        S_last.card - (Finset.univ.biUnion Z).card ≤ fuel →
        (∃ (Δ : ℕ) (B_ext : Fin (s + r_loc) → Finset V),
          1 ≤ Δ ∧
          (W.card : ℝ) ≤ (2 : ℝ) ^ (22 : ℕ) * (a : ℝ) ^ (6 : ℕ) *
            (W.card : ℝ) ^ (7 * c) * (Δ : ℝ) ∧
          (∀ i : Fin (s + r_loc), B_ext i ⊆ W ∧ (B_ext i).Nonempty) ∧
          (∀ t : Fin r_loc, B_ext ⟨s + t.1, by omega⟩ ⊆ S_last ∧
            Δ ≤ (B_ext ⟨s + t.1, by omega⟩).card) ∧
          IsCompleteBlockade G B_ext ∧
          s + r_loc ≤ subCliqueNum G W) ∨
        SlicePack := by
      intro fuel
      induction fuel with
      | zero =>
        intro M Z p q hdisj hprops hfuel
        have hU_sub : Finset.univ.biUnion Z ⊆ S_last :=
          Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
        have hle_S := Finset.card_le_card hU_sub
        have hDl_lt : D_last < 4 * (Finset.univ.biUnion Z).card := by
          clear *- hfuel hle_S hDl_le_S hDl_pos; omega
        exact Or.inr (hmk_pack hdisj hprops hDl_lt)
      | succ fuel ih =>
        intro M Z p q hdisj hprops hfuel
        have hU_sub : Finset.univ.biUnion Z ⊆ S_last :=
          Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
        by_cases hdone : D_last < 4 * (Finset.univ.biUnion Z).card
        · exact Or.inr (hmk_pack hdisj hprops hdone)
        · obtain ⟨hR_ne, h3_4, hR_minD⟩ := hres_setup hU_sub (not_lt.mp hdone)
          obtain ⟨hstep₁, _⟩ :=
            transitionTail_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six
              hfree ha_big hW_ind hc_pos hc_le Finset.sdiff_subset hS_U hU_W hR_ne h3_4
              hR_minD h58_Dl hUl_4Dl h256_Dl2 h8192_Dl
          rcases hstep₁ with ⟨Δ, X, hΔ_pos, hW_Δ, hX_R, hX_blk⟩ |
            ⟨Z_new, p_new, q_new, hZ_R, hZ_ne, hpR, hqR, hpq, hnot_pq, hanc, _, hdrop⟩
          · left
            have hX_U : ∀ t : Fin r_loc, X t ⊆ B_blk (Fin.last s) ∧ (X t).Nonempty :=
              fun t => ⟨((hX_R t).1.trans Finset.sdiff_subset).trans hS_U,
                Finset.card_pos.mp (hΔ_pos.trans (hX_R t).2)⟩
            obtain ⟨B_ext, hBext_props, _, hBext_right, hBext_blk, _, hs_sum⟩ :=
              completeBlockade_extend_last G hB_props hB_blk hX_U hX_blk
            have hr_le_sum : r_loc ≤ ∑ t : Fin r_loc, subCliqueNum G (X t) := by
              calc r_loc = ∑ _t : Fin r_loc, 1 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                _ ≤ ∑ t : Fin r_loc, subCliqueNum G (X t) :=
                    Finset.sum_le_sum (fun t _ => one_le_subCliqueNum (hX_U t).2)
            refine ⟨Δ, B_ext, hΔ_pos, hW_Δ, hBext_props, fun t => ?_, hBext_blk, by omega⟩
            rw [hBext_right t]
            exact ⟨(hX_R t).1.trans Finset.sdiff_subset, (hX_R t).2⟩
          · obtain ⟨Z', p', q', hdisj', hprops', hlt_bi⟩ :=
              happend hdisj hprops hZ_R hZ_ne (Finset.sdiff_subset hpR) (Finset.sdiff_subset hqR)
                hpq hnot_pq hanc hdrop
            have hfuel' : S_last.card - (Finset.univ.biUnion Z').card ≤ fuel := by
              clear *- hfuel hlt_bi; omega
            exact ih (M + 1) Z' p' q' hdisj' hprops' hfuel'
    exact hloop₁ S_last.card 0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) (fun j => Fin.elim0 j) (by simp)
  · -- Part 2: polynomial-`α` fuel loop
    intro hpoly_a
    have hloop₂ : ∀ (fuel M : ℕ) (Z : Fin M → Finset V) (p q : Fin M → V),
        ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z →
        (∀ j : Fin M,
          Z j ⊆ S_last ∧ (Z j).Nonempty ∧
          p j ∈ S_last ∧ q j ∈ S_last ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
          (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
          (2 * subIndepNum G (Z j) ≤ a ∨
           subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) →
        S_last.card - (Finset.univ.biUnion Z).card ≤ fuel →
        (∃ (r : ℕ) (X : Fin r → Finset V),
          2 ≤ r ∧
          (∀ t : Fin r, X t ⊆ S_last ∧ X t ⊆ W ∧ (X t).Nonempty) ∧
          IsCompleteBlockade G X ∧
          (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun t : Fin r => ((X t).card : ℝ) ^ c)) ∨
        SlicePack := by
      intro fuel
      induction fuel with
      | zero =>
        intro M Z p q hdisj hprops hfuel
        have hU_sub : Finset.univ.biUnion Z ⊆ S_last :=
          Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
        have hle_S := Finset.card_le_card hU_sub
        have hDl_lt : D_last < 4 * (Finset.univ.biUnion Z).card := by
          clear *- hfuel hle_S hDl_le_S hDl_pos; omega
        exact Or.inr (hmk_pack hdisj hprops hDl_lt)
      | succ fuel ih =>
        intro M Z p q hdisj hprops hfuel
        have hU_sub : Finset.univ.biUnion Z ⊆ S_last :=
          Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
        by_cases hdone : D_last < 4 * (Finset.univ.biUnion Z).card
        · exact Or.inr (hmk_pack hdisj hprops hdone)
        · obtain ⟨hR_ne, h3_4, hR_minD⟩ := hres_setup hU_sub (not_lt.mp hdone)
          obtain ⟨_, hstep₂⟩ :=
            transitionTail_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six
              hfree ha_big hW_ind hc_pos hc_le Finset.sdiff_subset hS_U hU_W hR_ne h3_4
              hR_minD h58_Dl hUl_4Dl h256_Dl2 h8192_Dl
          rcases hstep₂ hpoly_a with ⟨r, X, hr2, hX_R, hX_blk, hX_sum⟩ |
            ⟨Z_new, p_new, q_new, hZ_R, hZ_ne, hpR, hqR, hpq, hnot_pq, hanc, _, hdrop⟩
          · left
            refine ⟨r, X, hr2, fun t => ?_, hX_blk, hX_sum⟩
            have hXt_S : X t ⊆ S_last := (hX_R t).1.trans Finset.sdiff_subset
            exact ⟨hXt_S, (hXt_S.trans hS_U).trans hU_W, (hX_R t).2⟩
          · obtain ⟨Z', p', q', hdisj', hprops', hlt_bi⟩ :=
              happend hdisj hprops hZ_R hZ_ne (Finset.sdiff_subset hpR) (Finset.sdiff_subset hqR)
                hpq hnot_pq hanc hdrop
            have hfuel' : S_last.card - (Finset.univ.biUnion Z').card ≤ fuel := by
              clear *- hfuel hlt_bi; omega
            exact ih (M + 1) Z' p' q' hdisj' hprops' hfuel'
    exact hloop₂ S_last.card 0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) (fun j => Fin.elim0 j) (by simp)

end ClassicalTransitionTailSpernerSection


/-! ## Part 2: Concrete Non-Vacuity Witness on `Fin 8` (`K_{2, 3, 3}` Operadic Tail Flattening) -/

private def tripartite8Part (u : Fin 8) : Nat :=
  if u.1 < 2 then 0 else if u.1 < 5 then 1 else 2

private def tripartite8Graph : SimpleGraph (Fin 8) where
  Adj u v := (tripartite8Part u != tripartite8Part v) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableTripartite8Adj : DecidableRel tripartite8Graph.Adj :=
  fun u v => by
    change Decidable ((tripartite8Part u != tripartite8Part v) = true)
    infer_instance

private theorem tripartite8_nonadj_trans :
    ∀ a b c : Fin 8,
      ¬ tripartite8Graph.Adj a b → ¬ tripartite8Graph.Adj b c → ¬ tripartite8Graph.Adj a c := by
  decide

private theorem tripartite8_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) tripartite8Graph := by
  refine ⟨fun emb => ?_⟩
  have hadj05 : (cycleGraph 6).Adj 0 5 := by decide
  have hnot03 : ¬ tripartite8Graph.Adj (emb 0) (emb 3) :=
    fun h => (by decide : ¬ (cycleGraph 6).Adj 0 3) (emb.map_rel_iff.mp h)
  have hnot35 : ¬ tripartite8Graph.Adj (emb 3) (emb 5) :=
    fun h => (by decide : ¬ (cycleGraph 6).Adj 3 5) (emb.map_rel_iff.mp h)
  exact tripartite8_nonadj_trans (emb 0) (emb 3) (emb 5) hnot03 hnot35
    (emb.map_rel_iff.mpr hadj05)

/-- **`K_{2, 3, 3}` Operadic Tail-Blockade Flattening Non-Vacuity Witness on `Fin 8`**:
Certifies an `8`-vertex `InducedFree (cycleGraph 6)` graph (`K_{2, 3, 3}`) carrying a `2`-block
transition complete blockade `B_blk : Fin 2 → Finset (Fin 8)` (`({0, 1}, {2, ..., 7})`) and a
`2`-block tail complete blockade `X : Fin 2 → Finset (Fin 8)` (`({2, 3, 4}, {5, 6, 7})`) inside
`B_blk (Fin.last 1)` that flatten via `completeBlockade_extend_last` into an exact `3`-block
complete blockade `B_ext : Fin 3 → Finset (Fin 8)` attaining `subCliqueNum G univ = 3`. -/
theorem operadic_tailBlockade_flattening_witness :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj)
      (B_blk : Fin 2 → Finset (Fin 8)) (X : Fin 2 → Finset (Fin 8))
      (B_ext : Fin 3 → Finset (Fin 8)),
      InducedFree (cycleGraph 6) G ∧
      IsCompleteBlockade G B_blk ∧
      (∀ t : Fin 2, X t ⊆ B_blk (Fin.last 1) ∧ 3 ≤ (X t).card) ∧
      IsCompleteBlockade G X ∧
      (∀ i : Fin 3, (B_ext i).Nonempty) ∧
      IsCompleteBlockade G B_ext ∧
      1 + (∑ t : Fin 2, subCliqueNum G (X t)) ≤ subCliqueNum G Finset.univ ∧
      subCliqueNum G Finset.univ = 3 := by
  let B_blk : Fin 2 → Finset (Fin 8) :=
    ![Finset.univ.filter (fun u : Fin 8 => u.1 < 2),
      Finset.univ.filter (fun u : Fin 8 => 2 ≤ u.1)]
  let X : Fin 2 → Finset (Fin 8) :=
    ![Finset.univ.filter (fun u : Fin 8 => 2 ≤ u.1 ∧ u.1 < 5),
      Finset.univ.filter (fun u : Fin 8 => 5 ≤ u.1)]
  have hB_props : ∀ j : Fin 2, B_blk j ⊆ Finset.univ ∧ (B_blk j).Nonempty := by
    intro j; fin_cases j <;> exact ⟨Finset.subset_univ _, by decide⟩
  have hB_blk : IsCompleteBlockade tripartite8Graph B_blk := by
    intro i j hij
    refine ⟨?_, ?_⟩
    · revert i j hij; decide
    · intro u hu v hv; revert i j u v hij hu hv; decide
  have hX_sub : ∀ t : Fin 2, X t ⊆ B_blk (Fin.last 1) ∧ 3 ≤ (X t).card := by
    intro t; fin_cases t <;> decide
  have hX_props : ∀ t : Fin 2, X t ⊆ B_blk (Fin.last 1) ∧ (X t).Nonempty :=
    fun t => ⟨(hX_sub t).1, Finset.card_pos.mp (by have := (hX_sub t).2; omega)⟩
  have hX_blk : IsCompleteBlockade tripartite8Graph X := by
    intro i j hij
    refine ⟨?_, ?_⟩
    · revert i j hij; decide
    · intro u hu v hv; revert i j u v hij hu hv; decide
  obtain ⟨B_ext, hBext_props, _, _, hBext_blk, _, hs_add⟩ :=
    completeBlockade_extend_last tripartite8Graph (s := 1) (r := 2) hB_props hB_blk hX_props hX_blk
  have hsum_ge2 : 2 ≤ ∑ t : Fin 2, subCliqueNum tripartite8Graph (X t) := by
    calc (2 : ℕ) = ∑ _t : Fin 2, 1 := by decide
      _ ≤ ∑ t : Fin 2, subCliqueNum tripartite8Graph (X t) :=
          Finset.sum_le_sum (fun t _ => one_le_subCliqueNum (hX_props t).2)
  have hcl_le3 : subCliqueNum tripartite8Graph Finset.univ ≤ 3 := by
    obtain ⟨C, _, hC_cl, hC_eq⟩ :=
      exists_isClique_card_eq_subCliqueNum tripartite8Graph Finset.univ
    have hinj : Set.InjOn tripartite8Part (C : Set (Fin 8)) := by
      intro x hx y hy hpart
      by_contra hne
      have hadj := hC_cl hx hy hne
      have hsame : ∀ a b : Fin 8, tripartite8Part a = tripartite8Part b →
          ¬ tripartite8Graph.Adj a b := by decide
      exact hsame x y hpart hadj
    have himg_sub : C.image tripartite8Part ⊆ ({0, 1, 2} : Finset ℕ) := by
      intro p hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      have hmem : ∀ u : Fin 8, tripartite8Part u ∈ ({0, 1, 2} : Finset ℕ) := by decide
      exact hmem x
    have hcard_C : C.card ≤ 3 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg_sub).trans (by decide)
    omega
  exact ⟨tripartite8Graph, instDecidableTripartite8Adj, B_blk, X, B_ext,
    tripartite8_inducedFree_cycleGraph_six, hB_blk, hX_sub, hX_blk,
    fun i => (hBext_props i).2, hBext_blk, hs_add, by omega⟩

end TruthMines.ErdosHajnal
