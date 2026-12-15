/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TwoBallProbeEscapeAndDeepShell

/-!
# Per-Block Potential-Floor Complete-Blockade Engine, Cascade Block-Growth Closure, and `32 κ c²`-Free Unconditional Local-Scale Tail Sperner Blockade for Single-Forbidden `C_6`

This module sharpens the intermediate-`α` (`1 / (2 * c) < a < |W| ^ (32 * κ * c ^ 2)`) multi-stage
peeling frontier in three compact theorems:

1. **Per-Block Potential-Floor & `α`-Weighted Complete-Blockade Induction Engine**
   (`subCliqueNum_rpow_of_blockadeFloor_and_alphaWeighted`):
   * Upgrades `subCliqueNum_rpow_of_alphaWeighted_completeBlockade_or_indepDrop` by observing that
     every nonempty block `D' s` of an `r`-block complete blockade (`1 ≤ subCliqueNum G (D' s)`)
     simultaneously contributes at least the active-node floor
     `(M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E` **and** its `α`-weighted inductive term
     `((D' s).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E`, so active
     nodes close whenever
     `(W.card : ℝ) ^ c ≤ ∑ s : Fin r, max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) (((D' s).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E)`.
2. **Cascade `+ r` Block-Growth Floor Closure**
   (`cascadeBlockGrowth_closes_blockadeFloor_of_boundedRatio`):
   * Proves directly that any `(s' + 1)`-block complete blockade `B_ext` produced by the `+ r`
     block-growth branch (`1 ≤ s'`, `s + r ≤ s'`) closes the floor-equipped blockade sum whenever
     `(W.card : ℝ) ^ c ≤ ((s + r + 1 : ℕ) : ℝ) * (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`.
3. **`32 κ c²`-Free Unconditional Local-Scale `|U_tail|^c` Sperner Blockade + Outer Floor
   Accumulation for All `256 ≤ a`**
   (`trueConstTail_unconditional_localScaleBlockade_or_multiSlice_of_inducedFree_cycleGraph_six`):
   * Removes the `(W.card : ℝ) ^ (32 * κ * c ^ 2) ≤ (a : ℝ)` hypothesis completely when targeting
     the local tail scale `(U_tail.card : ℝ) ^ c`, proving **unconditionally for all `256 ≤ a` and
     `0 < c ≤ 1 / 192`** that every `512`-constant-co-density tail `U_tail = B_ext (Fin.last s')`
     either packs disjoint drop-slices covering `D_tail < 4 * |⋃ Z|` (`U_tail.card < 2048 * |⋃ Z|`)
     or flattens `B_ext` into an `(s' + r)`-block complete blockade `B_full` whose floor-and-`α`-weighted
     sum is at least
     **`((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) + (U_tail.card : ℝ) ^ c`**
     (closing `W` immediately whenever
     `(W.card : ℝ) ^ c ≤ (U_tail.card : ℝ) ^ c + ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)`!).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalBlockadeFloorAndLocalTailSection

open Classical

/-- **Per-Block Potential-Floor & `α`-Weighted Complete-Blockade Induction Engine**:
Suppose `0 < c ≤ 1 / 3`, `0 < E`, `2 ≤ M₁`, and every active node `W ⊆ U₀` (`M₁ ≤ W.card`,
`3 ≤ subIndepNum G W`, `(M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E < (W.card : ℝ) ^ c`) satisfies
one of:
1. **Direct Polynomial Clique**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`,
2. **Floor-Equipped `α`-Weighted Complete Blockade**: `∃ (r : ℕ) (D' : Fin r → Finset V)` (`2 ≤ r`,
   `∀ s, D' s ⊆ W ∧ (D' s).Nonempty`, `IsCompleteBlockade G D'`) with
   `(W.card : ℝ) ^ c ≤ ∑ s : Fin r, max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) (((D' s).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E)`,
3. **Proper Independence-Drop / Potential Step**: `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card` and
   `(W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`.

Then every nonempty `W ⊆ U₀` satisfies
`(W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)`. -/
theorem subCliqueNum_rpow_of_blockadeFloor_and_alphaWeighted
    {V : Type*} (G : SimpleGraph V) {U₀ : Finset V} {M₁ : ℕ} {c E : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 3) (hE_pos : 0 < E) (hM₁_ge2 : 2 ≤ M₁)
    (hdich : ∀ (W : Finset V), W ⊆ U₀ → M₁ ≤ W.card → 3 ≤ subIndepNum G W →
      (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E < (W.card : ℝ) ^ c →
      (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
      (∃ (r : ℕ) (D' : Fin r → Finset V),
        2 ≤ r ∧
        (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
        IsCompleteBlockade G D' ∧
        (W.card : ℝ) ^ c ≤
          Finset.univ.sum (fun s : Fin r =>
            max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
              (((D' s).card : ℝ) ^ c *
                ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E))) ∨
      (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)) :
    ∀ {W : Finset V}, W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤
        (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
  have hM₁_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
  have hM₁c_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) ^ c := Real.one_le_rpow hM₁_ge1 hc_pos.le
  have hmain : ∀ (n : ℕ) (W : Finset V), W.card = n → W ⊆ U₀ → W.Nonempty →
      (W.card : ℝ) ^ c ≤
        (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hWn hWU₀ hW_ne
      have h1_le_cl : (1 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
        exact_mod_cast one_le_subCliqueNum hW_ne
      have h1_le_ind : (1 : ℝ) ≤ (subIndepNum G W : ℝ) := by
        exact_mod_cast one_le_subIndepNum hW_ne
      have h1_le_indE : (1 : ℝ) ≤ (subIndepNum G W : ℝ) ^ E :=
        Real.one_le_rpow h1_le_ind hE_pos.le
      have h1_le_pot : (1 : ℝ) ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E :=
        one_le_mul_of_one_le_of_one_le hM₁c_ge1 h1_le_indE
      by_cases hact : (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E < (W.card : ℝ) ^ c
      · by_cases hlarge : M₁ ≤ W.card
        · by_cases hα3 : 3 ≤ subIndepNum G W
          · rcases hdich W hWU₀ hlarge hα3 hact with
              hcl_base | ⟨r, D', hr2, hD'_props, hD'_comp, hD'_sum⟩ |
              ⟨Z, hZW, hZ_ne, hZ_lt, hZ_pot⟩
            · calc (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) := hcl_base
                _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
                  nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
            · have hDs_lt : ∀ s : Fin r, (D' s).card < n := by
                intro s
                let s' : Fin r := if s.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
                have hne_ss' : s ≠ s' := by
                  intro h
                  have hv := congr_arg Fin.val h
                  dsimp only [s'] at hv
                  by_cases hs0 : s.1 = 0 <;> simp [hs0] at hv
                have hdisj := (hD'_comp s s' hne_ss').1
                have hsum_le : (D' s).card + (D' s').card ≤ W.card := by
                  rw [← Finset.card_union_of_disjoint hdisj]
                  exact Finset.card_le_card (Finset.union_subset (hD'_props s).1 (hD'_props s').1)
                have hs'_pos : 1 ≤ (D' s').card := (hD'_props s').2.card_pos
                omega
              have hih_s : ∀ s : Fin r,
                  max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
                    (((D' s).card : ℝ) ^ c *
                      ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E) ≤
                    ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ) := by
                intro s
                refine max_le ?_ ?_
                · have h1_cl_s : (1 : ℝ) ≤ (subCliqueNum G (D' s) : ℝ) := by
                    exact_mod_cast one_le_subCliqueNum (hD'_props s).2
                  calc (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E
                      = ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * 1 := by ring
                    _ ≤ ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ) :=
                        mul_le_mul_of_nonneg_left h1_cl_s (by positivity)
                · have h1 := ih (D' s).card (hDs_lt s) (D' s) rfl
                    ((hD'_props s).1.trans hWU₀) (hD'_props s).2
                  have hDs_ind_pos : (0 : ℝ) < (subIndepNum G (D' s) : ℝ) := by
                    have : (1 : ℝ) ≤ (subIndepNum G (D' s) : ℝ) := by
                      exact_mod_cast one_le_subIndepNum (hD'_props s).2
                    linarith
                  have hDs_rpow_pos : (0 : ℝ) < (subIndepNum G (D' s) : ℝ) ^ E :=
                    Real.rpow_pos_of_pos hDs_ind_pos E
                  rw [Real.div_rpow (Nat.cast_nonneg _) hDs_ind_pos.le E]
                  have hmul := mul_le_mul_of_nonneg_right h1
                    (div_nonneg (by positivity : (0 : ℝ) ≤ (subIndepNum G W : ℝ) ^ E)
                      hDs_rpow_pos.le)
                  have hcancel :
                      ((M₁ : ℝ) ^ c * (subIndepNum G (D' s) : ℝ) ^ E *
                        (subCliqueNum G (D' s) : ℝ)) *
                        ((subIndepNum G W : ℝ) ^ E / (subIndepNum G (D' s) : ℝ) ^ E) =
                        ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) *
                          (subCliqueNum G (D' s) : ℝ) := by
                    field_simp [hDs_rpow_pos.ne']
                  rwa [hcancel] at hmul
              have hcl_sup :
                  (∑ s : Fin r, (subCliqueNum G (D' s) : ℝ)) ≤ (subCliqueNum G W : ℝ) := by
                exact_mod_cast sum_subCliqueNum_le_of_isCompleteBlockade
                  (fun s => (hD'_props s).1) hD'_comp
              calc (W.card : ℝ) ^ c
                  ≤ ∑ s : Fin r,
                      max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
                        (((D' s).card : ℝ) ^ c *
                          ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E) := hD'_sum
                _ ≤ ∑ s : Fin r,
                      (((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ)) :=
                    Finset.sum_le_sum (fun s _ => hih_s s)
                _ = ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) *
                      (∑ s : Fin r, (subCliqueNum G (D' s) : ℝ)) := by
                    rw [← Finset.mul_sum]
                _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) :=
                    mul_le_mul_of_nonneg_left hcl_sup (by positivity)
            · have hZn : Z.card < n := by rw [← hWn]; exact hZ_lt
              have ihZ := ih Z.card hZn Z rfl (hZW.trans hWU₀) hZ_ne
              have hclZ : (subCliqueNum G Z : ℝ) ≤ (subCliqueNum G W : ℝ) := by
                exact_mod_cast subCliqueNum_mono hZW
              have hZ_ind_pos : (0 : ℝ) < (subIndepNum G Z : ℝ) ^ E := by
                have : (1 : ℝ) ≤ (subIndepNum G Z : ℝ) := by
                  exact_mod_cast one_le_subIndepNum hZ_ne
                positivity
              have hmul1 : (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤
                  ((M₁ : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E * (subCliqueNum G W : ℝ)) *
                    (subIndepNum G W : ℝ) ^ E := by
                refine hZ_pot.trans ?_
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact ihZ.trans (mul_le_mul_of_nonneg_left hclZ (by positivity))
              have hmul2 : (subIndepNum G Z : ℝ) ^ E * (W.card : ℝ) ^ c ≤
                  (subIndepNum G Z : ℝ) ^ E *
                    ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)) := by
                linarith
              exact le_of_mul_le_mul_left hmul2 hZ_ind_pos
          · -- `subIndepNum G W ≤ 2` closes directly via `microIndep_ramsey_closes_activeClique_rpow`
            -- (`c ≤ 1 / 3`? Or via `two_mul_card_le_subCliqueNum_of_subIndepNum_le_two` as in Mod 36!)
            have hα2 : subIndepNum G W ≤ 2 := by omega
            have hquad := two_mul_card_le_subCliqueNum_of_subIndepNum_le_two G hα2
            have hcub : W.card ≤ (subCliqueNum G W) ^ 3 := by
              by_cases hcl2 : 2 ≤ subCliqueNum G W
              · have hq2 : subCliqueNum G W + 3 ≤ 2 * (subCliqueNum G W) ^ 2 := by nlinarith
                have hq3 : 2 * W.card ≤ 2 * (subCliqueNum G W) ^ 3 := by
                  calc 2 * W.card ≤ subCliqueNum G W * (subCliqueNum G W + 3) := hquad
                    _ ≤ subCliqueNum G W * (2 * (subCliqueNum G W) ^ 2) :=
                      Nat.mul_le_mul_left _ hq2
                    _ = 2 * (subCliqueNum G W) ^ 3 := by ring
                omega
              · have hcl1 : subCliqueNum G W = 1 := by
                  have h1 : 1 ≤ subCliqueNum G W := by exact_mod_cast h1_le_cl
                  omega
                rw [hcl1] at hquad
                have hW2 : W.card = 2 := by omega
                have hM2 : M₁ = 2 := by omega
                exfalso
                rw [hW2, hM2] at hact
                push_cast at hact
                have hpos2 : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
                nlinarith
            have hcub_r : (W.card : ℝ) ≤ (subCliqueNum G W : ℝ) ^ (3 : ℕ) := by exact_mod_cast hcub
            have hw_rpow : (W.card : ℝ) ^ (1 / 3 : ℝ) ≤ (subCliqueNum G W : ℝ) := by
              have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hcub_r (by norm_num : (0 : ℝ) ≤ 1 / 3)
              have hrhs : ((subCliqueNum G W : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) =
                  (subCliqueNum G W : ℝ) := by
                rw [← Real.rpow_natCast (subCliqueNum G W : ℝ) 3,
                  ← Real.rpow_mul (Nat.cast_nonneg _)]
                norm_num
              rwa [hrhs] at h1
            have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
            calc (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hW_ge1 hc_le
              _ ≤ (subCliqueNum G W : ℝ) := hw_rpow
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) := by
                  nlinarith [Nat.cast_nonneg (α := ℝ) (subCliqueNum G W)]
        · have hW_le_M₁ : (W.card : ℝ) ≤ (M₁ : ℝ) := by
            exact_mod_cast (not_le.mp hlarge).le
          calc (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hW_le_M₁ hc_pos.le
            _ ≤ ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * 1 := by
                nlinarith [Real.rpow_nonneg (Nat.cast_nonneg M₁) c]
            _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ) :=
                mul_le_mul_of_nonneg_left h1_le_cl (by positivity)
      · calc (W.card : ℝ) ^ c
            ≤ ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * 1 := by linarith [not_lt.mp hact]
          _ ≤ ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G W : ℝ) :=
              mul_le_mul_of_nonneg_left h1_le_cl (by positivity)
  intro W hWU₀ hW_ne
  exact hmain W.card W rfl hWU₀ hW_ne

/-- **Cascade `+ r` Block-Growth Floor Closure**:
Whenever an `(s' + 1)`-block complete blockade `B_ext : Fin (s' + 1) → Finset V` inside `W`
satisfies `s + r ≤ s'` (`1 ≤ s'`) and
`(W.card : ℝ) ^ c ≤ ((s + r + 1 : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)`,
`B_ext` satisfies the floor-equipped blockade sum condition immediately. -/
theorem cascadeBlockGrowth_closes_blockadeFloor_of_boundedRatio
    {V : Type*} (G : SimpleGraph V)
    {W : Finset V} {M₁ s r s' : ℕ} {c E : ℝ}
    {B_ext : Fin (s' + 1) → Finset V}
    (hs'_pos : 1 ≤ s')
    (hgrowth : s + r ≤ s')
    (hbound :
      (W.card : ℝ) ^ c ≤
        ((s + r + 1 : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)) :
    2 ≤ s' + 1 ∧
    (W.card : ℝ) ^ c ≤
      Finset.univ.sum (fun i : Fin (s' + 1) =>
        max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
          (((B_ext i).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext i) : ℝ)) ^ E)) := by
  refine ⟨by omega, ?_⟩
  have hle_cnt : ((s + r + 1 : ℕ) : ℝ) ≤ ((s' + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : s + r + 1 ≤ s' + 1)
  calc (W.card : ℝ) ^ c
      ≤ ((s + r + 1 : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := hbound
    _ ≤ ((s' + 1 : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) :=
        mul_le_mul_of_nonneg_right hle_cnt (by positivity)
    _ = ∑ _i : Fin (s' + 1), ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin (s' + 1),
          max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
            (((B_ext i).card : ℝ) ^ c *
              ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext i) : ℝ)) ^ E) :=
        Finset.sum_le_sum (fun _ _ => le_max_left _ _)

/-- **`32 κ c²`-Free Unconditional Local-Scale `|U_tail|^c` Sperner Blockade + Outer Floor
Accumulation for All `256 ≤ a`**:
For **every** `256 ≤ a` (`subIndepNum G W ≤ a`, `0 < c ≤ 1 / 192`, `0 ≤ E`, **with zero
`|W|^{32 κ c²} ≤ a` hypothesis!**) and any `(s' + 1)`-block complete blockade
`B_ext : Fin (s' + 1) → Finset V` inside `W` whose tail `U_tail = B_ext (Fin.last s')` satisfies
`U_tail.card < 512 * D_tail` (`1 ≤ D_tail`, `8 * a ≤ 3 * D_tail`,
`64 * a ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2`, `S_tail ⊆ U_tail`, `S_tail.Nonempty`,
`∀ u ∈ S_tail, D_tail ≤ nondeg_{S_tail}(u)`), **either**:
1. **Simultaneous Outer Floor / `α`-Weighted + Local-Scale `|U_tail|^c` Operadic `(s' + r)`-Block
   Complete Blockade**:
   `∃ (r : ℕ) (B_full : Fin (s' + r) → Finset V)` (`2 ≤ r`, `∀ i, B_full i ⊆ W ∧ (B_full i).Nonempty`,
   `IsCompleteBlockade G B_full`) such that
   `((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) + (U_tail.card : ℝ) ^ c ≤ ∑ i : Fin (s' + r), max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) (((B_full i).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E)`
   **and**
   `(∑ j : Fin s', ((B_ext j.castSucc).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) + (U_tail.card : ℝ) ^ c ≤ ∑ i : Fin (s' + r), ((B_full i).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E`, **or**
2. **Macroscopic `> D_tail / 4` (`> |U_tail| / 2048`) Disjoint Drop-Slice Packing Inside `S_tail`**. -/
theorem trueConstTail_unconditional_localScaleBlockade_or_multiSlice_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_tail : Finset V} {M₁ a s' D_tail : ℕ} {c E : ℝ}
    {B_ext : Fin (s' + 1) → Finset V}
    (ha_big : 256 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 192) (hE_nn : 0 ≤ E)
    (hB_props : ∀ i : Fin (s' + 1), B_ext i ⊆ W ∧ (B_ext i).Nonempty)
    (hB_blk : IsCompleteBlockade G B_ext)
    (hDt_pos : 1 ≤ D_tail)
    (hUt_512 : (B_ext (Fin.last s')).card < 512 * D_tail)
    (h8a_3D : 8 * a ≤ 3 * D_tail)
    (h64_9D2 : 64 * a ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2)
    (hSt_Ut : S_tail ⊆ B_ext (Fin.last s'))
    (hSt_ne : S_tail.Nonempty)
    (hSt_min : ∀ u ∈ S_tail, D_tail ≤ (S_tail.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) :
    let U_tail := B_ext (Fin.last s')
    (∃ (r : ℕ) (B_full : Fin (s' + r) → Finset V),
      2 ≤ r ∧
      (∀ i : Fin (s' + r), B_full i ⊆ W ∧ (B_full i).Nonempty) ∧
      IsCompleteBlockade G B_full ∧
      ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) + (U_tail.card : ℝ) ^ c ≤
        ∑ i : Fin (s' + r),
          max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
            (((B_full i).card : ℝ) ^ c *
              ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E) ∧
      (∑ j : Fin s',
          ((B_ext j.castSucc).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) +
        (U_tail.card : ℝ) ^ c ≤
        ∑ i : Fin (s' + r),
          ((B_full i).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E) ∨
    (∃ (M : ℕ) (Z : Fin M → Finset V) (p q : Fin M → V),
      1 ≤ M ∧
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z ∧
      (∀ j : Fin M,
        Z j ⊆ S_tail ∧ (Z j).Nonempty ∧
        p j ∈ S_tail ∧ q j ∈ S_tail ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
        (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
        (2 * subIndepNum G (Z j) ≤ a ∨
         subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) ∧
      D_tail < 4 * (Finset.univ.biUnion Z).card ∧
      U_tail.card < 2048 * (Finset.univ.biUnion Z).card) := by
  let U_tail := B_ext (Fin.last s')
  have hUt_W : U_tail ⊆ W := (hB_props (Fin.last s')).1
  have hUt_ne : U_tail.Nonempty := (hB_props (Fin.last s')).2
  have hUt_ind : subIndepNum G U_tail ≤ a := (subIndepNum_mono hUt_W).trans hW_ind
  let B₀ : Fin (0 + 1) → Finset V := fun _ => U_tail
  have hB₀_props : ∀ i : Fin (0 + 1), B₀ i ⊆ U_tail ∧ (B₀ i).Nonempty :=
    fun _ => ⟨Finset.Subset.refl _, hUt_ne⟩
  have hB₀_blk : IsCompleteBlockade G B₀ :=
    fun i j hne => (hne (Fin.ext (by omega))).elim
  have hscale0 : (U_tail.card : ℝ) ^ (1 - (0 : ℝ) * c) ≤ ((B₀ (Fin.last 0)).card : ℝ) := by
    dsimp only [B₀]
    rw [zero_mul, sub_zero, Real.rpow_one]
  have hsharp0 : (U_tail.card : ℝ) ^ (32 * (0 : ℝ) * c ^ (2 : ℕ)) ≤ (a : ℝ) := by
    rw [mul_zero, zero_mul, Real.rpow_zero]
    exact_mod_cast (by omega : 1 ≤ a)
  rcases trueConstTail_sharp32c2_globalBlockade_or_multiSlice_of_inducedFree_cycleGraph_six
      (W := U_tail) (s' := 0) (B_ext := B₀) (E := 0) (κ := 0)
      hfree ha_big hUt_ind hc_pos hc_le le_rfl le_rfl (by norm_num)
      hB₀_props hB₀_blk hscale0 hsharp0 hDt_pos hUt_512 h8a_3D h64_9D2 hSt_Ut hSt_ne hSt_min with
    ⟨r, _, B_loc, hr2, _, hBloc_props, hBloc_blk, _, _, hBloc_sum0⟩ | hmulti
  · left
    let e0 : Fin r ≃ Fin (0 + r) := finCongr (Nat.zero_add r).symm
    let X_loc : Fin r → Finset V := fun t => B_loc (e0 t)
    have hXloc_props : ∀ t : Fin r, X_loc t ⊆ B_ext (Fin.last s') ∧ (X_loc t).Nonempty :=
      fun t => hBloc_props (e0 t)
    have hXloc_blk : IsCompleteBlockade G X_loc :=
      fun t₁ t₂ hne => hBloc_blk (e0 t₁) (e0 t₂) (e0.injective.ne hne)
    have hXloc_sum : (U_tail.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X_loc t).card : ℝ) ^ c := by
      have h0 :
          (U_tail.card : ℝ) ^ c ≤
            ∑ i : Fin (0 + r),
              ((B_loc i).card : ℝ) ^ c *
                ((subIndepNum G U_tail : ℝ) / (subIndepNum G (B_loc i) : ℝ)) ^ (0 : ℝ) := by
        simpa using hBloc_sum0
      refine h0.trans (le_of_eq ?_)
      have h1 :
          (∑ i : Fin (0 + r),
              ((B_loc i).card : ℝ) ^ c *
                ((subIndepNum G U_tail : ℝ) / (subIndepNum G (B_loc i) : ℝ)) ^ (0 : ℝ)) =
            ∑ i : Fin (0 + r), ((B_loc i).card : ℝ) ^ c := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Real.rpow_zero, mul_one]
      rw [h1]
      exact (Equiv.sum_comp e0 (fun i => ((B_loc i).card : ℝ) ^ c)).symm
    obtain ⟨B_full, hBf_props, hleft, hright, hBf_blk, _, _⟩ :=
      completeBlockade_extend_last G hB_props hB_blk hXloc_props hXloc_blk
    have hcast_eq : ∀ j : Fin s', B_full (Fin.castAdd r j) = B_ext j.castSucc := by
      intro j
      have hj : Fin.castAdd r j = ⟨j.1, by omega⟩ := by ext; rfl
      rw [hj, hleft j]
    have hnat_eq : ∀ t : Fin r, B_full (Fin.natAdd s' t) = X_loc t := by
      intro t
      have ht : Fin.natAdd s' t = ⟨s' + t.1, by omega⟩ := by ext; rfl
      rw [ht, hright t]
    have hright_ge :
        (U_tail.card : ℝ) ^ c ≤
          ∑ t : Fin r,
            ((B_full (Fin.natAdd s' t)).card : ℝ) ^ c *
              ((subIndepNum G W : ℝ) /
                (subIndepNum G (B_full (Fin.natAdd s' t)) : ℝ)) ^ E := by
      refine hXloc_sum.trans (Finset.sum_le_sum (fun t _ => ?_))
      rw [hnat_eq t]
      have hXt_W : X_loc t ⊆ W := (hXloc_props t).1.trans hUt_W
      have hpos_ind : (0 : ℝ) < (subIndepNum G (X_loc t) : ℝ) := by
        have : (1 : ℝ) ≤ (subIndepNum G (X_loc t) : ℝ) := by
          exact_mod_cast one_le_subIndepNum (hXloc_props t).2
        linarith
      have h1_ratio : (1 : ℝ) ≤ (subIndepNum G W : ℝ) / (subIndepNum G (X_loc t) : ℝ) :=
        (one_le_div hpos_ind).mpr (by exact_mod_cast subIndepNum_mono hXt_W)
      have h1_rpow :
          (1 : ℝ) ≤ ((subIndepNum G W : ℝ) / (subIndepNum G (X_loc t) : ℝ)) ^ E :=
        Real.one_le_rpow h1_ratio hE_nn
      calc (((X_loc t).card : ℝ) ^ c)
          = (((X_loc t).card : ℝ) ^ c) * 1 := by ring
        _ ≤ (((X_loc t).card : ℝ) ^ c) *
              (((subIndepNum G W : ℝ) / (subIndepNum G (X_loc t) : ℝ)) ^ E) :=
            mul_le_mul_of_nonneg_left h1_rpow (by positivity)
    have halpha_bound :
        (∑ j : Fin s',
            ((B_ext j.castSucc).card : ℝ) ^ c *
              ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) +
          (U_tail.card : ℝ) ^ c ≤
        ∑ i : Fin (s' + r),
          ((B_full i).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E := by
      rw [Fin.sum_univ_add]
      have hleft_eq :
          (∑ j : Fin s',
              ((B_ext j.castSucc).card : ℝ) ^ c *
                ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) =
            ∑ j : Fin s',
              ((B_full (Fin.castAdd r j)).card : ℝ) ^ c *
                ((subIndepNum G W : ℝ) /
                  (subIndepNum G (B_full (Fin.castAdd r j)) : ℝ)) ^ E :=
        Finset.sum_congr rfl (fun j _ => by rw [hcast_eq j])
      rw [hleft_eq]
      exact add_le_add le_rfl hright_ge
    have hfloor_bound :
        ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) + (U_tail.card : ℝ) ^ c ≤
          ∑ i : Fin (s' + r),
            max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
              (((B_full i).card : ℝ) ^ c *
                ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E) := by
      rw [Fin.sum_univ_add]
      have hleft_ge :
          ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) ≤
            ∑ j : Fin s',
              max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
                (((B_full (Fin.castAdd r j)).card : ℝ) ^ c *
                  ((subIndepNum G W : ℝ) /
                    (subIndepNum G (B_full (Fin.castAdd r j)) : ℝ)) ^ E) := by
        calc ((s' : ℕ) : ℝ) * ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
            = ∑ _j : Fin s', ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ j : Fin s',
                max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
                  (((B_full (Fin.castAdd r j)).card : ℝ) ^ c *
                    ((subIndepNum G W : ℝ) /
                      (subIndepNum G (B_full (Fin.castAdd r j)) : ℝ)) ^ E) :=
                Finset.sum_le_sum (fun _ _ => le_max_left _ _)
      have hright_max :
          (U_tail.card : ℝ) ^ c ≤
            ∑ t : Fin r,
              max ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E)
                (((B_full (Fin.natAdd s' t)).card : ℝ) ^ c *
                  ((subIndepNum G W : ℝ) /
                    (subIndepNum G (B_full (Fin.natAdd s' t)) : ℝ)) ^ E) :=
        hright_ge.trans (Finset.sum_le_sum (fun _ _ => le_max_right _ _))
      exact add_le_add hleft_ge hright_max
    exact ⟨r, B_full, hr2, hBf_props, hBf_blk, hfloor_bound, halpha_bound⟩
  · exact Or.inr hmulti

end ClassicalBlockadeFloorAndLocalTailSection

end TruthMines.ErdosHajnal
