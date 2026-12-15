/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6TrueConstTailClosureAndConflictStar

/-!
# Coupled `α`-Weighted Complete-Blockade Potential Engine, Tower-Free Micro-`α` Ramsey Closure, `α`-Dropping Outer Peeling, and `32 κ c²` True-Exponent-`c` Tail Closure for Single-Forbidden `C_6`

This module advances the transition-peeling and subpolynomial-`α` wall toward unconditional
`HasErdosHajnalProperty (cycleGraph 6)`:

1. **Tower-Free Micro-`α` Ramsey Closure (`2 * α(W) * c ≤ 1`)**
   (`microIndep_ramsey_closes_activeClique_rpow`):
   * For **every** graph `G` and nonempty `W : Finset V`, whenever `0 < c`,
     `(2 : ℝ) ≤ (W.card : ℝ) ^ c`, and `2 * (subIndepNum G W : ℝ) * c ≤ 1` (covering all
     `subIndepNum G W ≤ ⌊1 / (2 * c)⌋`, and in particular all `subIndepNum G W ≤ 256` whenever
     `c ≤ 1 / 512`), `card_le_pow_subCliqueNum_add_one_of_subIndepNum_le` forces
     **`(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`** directly with **zero `2 ^ A₀` tower** in `M₁`.
2. **Coupled `α`-Weighted Complete-Blockade & Independence-Drop Potential Engine**
   (`subCliqueNum_rpow_of_alphaWeighted_completeBlockade_or_indepDrop`):
   * Upgrades `subCliqueNum_rpow_of_scaleFree_completeBlockade_or_indepDrop_of_activePotential`
     by preserving the inductive `(subIndepNum G (D' s) : ℝ) ^ E` denominator on every block
     `D' s` of a complete blockade `D' : Fin r → Finset V` (`2 ≤ r`), so active nodes `W` close
     as soon as the **simultaneous `α`-weighted sum** across all blocks reaches `(W.card : ℝ) ^ c`:
     `(W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E`.
3. **`α`-Dropping Outer-Block Iterated Max-Co-Degree Complete-Blockade Peeling**
   (`maxCoDeg_alphaDrop_iterated_completeBlockade_to_constCoDensity`):
   * Refines `coGood_iterated_completeBlockade_to_constCoDensity` by peeling the root non-neighbor
     shell `L₁` (rather than `B₁ = insert r_star L₁`) in the `Out₂` branch and `Y_left ⊆ L₁` in
     the midpoint branch, guaranteeing that **every peeled outer block `j : Fin s` satisfies strict
     independence drop `subIndepNum G (B_blk j.castSucc) + 1 ≤ subIndepNum G U₀`** while the first
     peeled block `B_blk 0` satisfies
     `(U₀.card : ℝ) < 2 * ((B_blk 0).card : ℝ) * (W.card : ℝ) ^ c ∨ 7 * U₀.card ≤ 64 * D_star * (B_blk 0).card`.
4. **`7×` Sharper `32 κ c²` True-Exponent-`c` Sperner / Multi-Slice Closure on True `512`-Constant
   Co-Density Tails**
   (`trueConstTail_sharp32c2_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six`,
   `trueConstTail_sharp32c2_globalBlockade_or_multiSlice_of_inducedFree_cycleGraph_six`,
   `alphaWeighted_outerAndTail_blockade_witness`):
   * On any `(s' + 1)`-block complete blockade `B_ext : Fin (s' + 1) → Finset V` inside `W` whose
     tail `U_tail = B_ext (Fin.last s')` satisfies `U_tail.card < 512 * D_tail` at relative scale
     `(W.card : ℝ) ^ (1 - κ * c) ≤ (U_tail.card : ℝ)` (`0 ≤ κ`, `κ * c ≤ 1 / 2`, `0 < c ≤ 1 / 192`,
     `256 ≤ a`), **`(W.card : ℝ) ^ (32 * κ * c ^ 2) ≤ (a : ℝ)`** (`7×` sharper than `224 * c ^ 2` at
     `κ = 1`) suffices to either flatten `B_ext` into an `(s' + r)`-block complete blockade `B_full`
     closing **true exponent `c`** (`(W.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X t).card : ℝ) ^ c`) while
     simultaneously accumulating all `α`-weighted outer-block terms, or pack disjoint drop-slices
     covering `D_tail < 4 * (Finset.univ.biUnion Z).card`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Tower-Free Micro-`α` Ramsey Closure & Coupled `α`-Weighted Potential Engine -/

section ClassicalAlphaWeightedPotentialSection

open Classical

/-- **Tower-Free Micro-`α` Ramsey Closure (`2 * α(W) * c ≤ 1` and `2 ≤ |W|^c`)**:
For **any** simple graph `G` and nonempty `W : Finset V`, whenever `0 < c`,
`(2 : ℝ) ≤ (W.card : ℝ) ^ c`, and `2 * (subIndepNum G W : ℝ) * c ≤ 1` (covering all
`subIndepNum G W ≤ ⌊1 / (2 * c)⌋`, and in particular every `subIndepNum G W ≤ 256` when
`c ≤ 1 / 512`), the polynomial Erdős-Szekeres bound `W.card ≤ (subCliqueNum G W + 1) ^ (subIndepNum G W)`
forces `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)` directly without any `2 ^ A₀` tower in `M₁`. -/
theorem microIndep_ramsey_closes_activeClique_rpow
    {V : Type*} (G : SimpleGraph V) {W : Finset V} {c : ℝ}
    (hW_ne : W.Nonempty) (_hc_pos : 0 < c)
    (h2_le_Wc : (2 : ℝ) ≤ (W.card : ℝ) ^ c)
    (hmicro : 2 * (subIndepNum G W : ℝ) * c ≤ 1) :
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) := by
  by_contra hlt
  push Not at hlt
  set w := subCliqueNum G W
  set a := subIndepNum G W
  have hw_ge1 : 1 ≤ w := one_le_subCliqueNum hW_ne
  have ha_ge1 : 1 ≤ a := one_le_subIndepNum hW_ne
  have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
  have hram : W.card ≤ (w + 1) ^ a :=
    card_le_pow_subCliqueNum_add_one_of_subIndepNum_le G w a le_rfl le_rfl
  have hram_r : (W.card : ℝ) ≤ ((w + 1 : ℕ) : ℝ) ^ a := by exact_mod_cast hram
  have hw1_le_2w : ((w + 1 : ℕ) : ℝ) ≤ 2 * (w : ℝ) := by
    have : w + 1 ≤ 2 * w := by omega
    exact_mod_cast this
  have hWc_pos : (0 : ℝ) < (W.card : ℝ) ^ c := by linarith
  have hw1_lt : ((w + 1 : ℕ) : ℝ) < (W.card : ℝ) ^ (2 * c) := by
    have hmul : 2 * (w : ℝ) < (W.card : ℝ) ^ c * (W.card : ℝ) ^ c := by
      calc 2 * (w : ℝ) < 2 * (W.card : ℝ) ^ c :=
            mul_lt_mul_of_pos_left hlt (by norm_num)
        _ ≤ (W.card : ℝ) ^ c * (W.card : ℝ) ^ c :=
            mul_le_mul_of_nonneg_right h2_le_Wc hWc_pos.le
    have hadd_rpow : (W.card : ℝ) ^ c * (W.card : ℝ) ^ c = (W.card : ℝ) ^ (2 * c) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (W.card : ℝ))]
      ring_nf
    linarith
  have hpow_lt :
      ((w + 1 : ℕ) : ℝ) ^ a < ((W.card : ℝ) ^ (2 * c)) ^ a :=
    pow_lt_pow_left₀ hw1_lt (Nat.cast_nonneg _) (by omega : a ≠ 0)
  have hrhs_eq :
      ((W.card : ℝ) ^ (2 * c)) ^ a = (W.card : ℝ) ^ (2 * (a : ℝ) * c) := by
    rw [← Real.rpow_natCast ((W.card : ℝ) ^ (2 * c)) a,
      ← Real.rpow_mul (Nat.cast_nonneg W.card)]
    ring_nf
  have hrhs_le : (W.card : ℝ) ^ (2 * (a : ℝ) * c) ≤ (W.card : ℝ) := by
    calc (W.card : ℝ) ^ (2 * (a : ℝ) * c)
        ≤ (W.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW_ge1 hmicro
      _ = (W.card : ℝ) := Real.rpow_one _
  linarith

/-- **Coupled `α`-Weighted Complete-Blockade & Independence-Drop Potential Induction Engine**:
Suppose `0 < c ≤ 1 / 3`, `0 < E`, `1 ≤ M₁`, and every active node `W ⊆ U₀` (`M₁ ≤ W.card`,
`3 ≤ subIndepNum G W`, `(M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E < (W.card : ℝ) ^ c`) satisfies
one of:
1. **Direct Polynomial Clique**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`,
2. **Coupled `α`-Weighted Complete Blockade**: `∃ (r : ℕ) (D' : Fin r → Finset V)` with `2 ≤ r`,
   `(∀ s, D' s ⊆ W ∧ (D' s).Nonempty)`, `IsCompleteBlockade G D'`, and
   `(W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((D' s).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E`,
3. **Proper Independence-Drop / Potential Step**: `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card` and
   `(W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`.

Then every nonempty `W ⊆ U₀` satisfies
`(W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E * (subCliqueNum G W : ℝ)`. -/
theorem subCliqueNum_rpow_of_alphaWeighted_completeBlockade_or_indepDrop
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
            ((D' s).card : ℝ) ^ c *
              ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E)) ∨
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
                  ((D' s).card : ℝ) ^ c *
                    ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E ≤
                    ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ) := by
                intro s
                have h1 := ih (D' s).card (hDs_lt s) (D' s) rfl
                  ((hD'_props s).1.trans hWU₀) (hD'_props s).2
                have hDs_ind_pos : (0 : ℝ) < (subIndepNum G (D' s) : ℝ) := by
                  have : (1 : ℝ) ≤ (subIndepNum G (D' s) : ℝ) := by
                    exact_mod_cast one_le_subIndepNum (hD'_props s).2
                  linarith
                have hDs_rpow_pos : (0 : ℝ) < (subIndepNum G (D' s) : ℝ) ^ E :=
                  Real.rpow_pos_of_pos hDs_ind_pos E
                have hratio_eq :
                    ((subIndepNum G W : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ E =
                      (subIndepNum G W : ℝ) ^ E / (subIndepNum G (D' s) : ℝ) ^ E :=
                  Real.div_rpow (Nat.cast_nonneg _) hDs_ind_pos.le E
                rw [hratio_eq]
                have hmul := mul_le_mul_of_nonneg_right h1
                  (div_nonneg (by positivity : (0 : ℝ) ≤ (subIndepNum G W : ℝ) ^ E) hDs_rpow_pos.le)
                have hcancel :
                    ((M₁ : ℝ) ^ c * (subIndepNum G (D' s) : ℝ) ^ E * (subCliqueNum G (D' s) : ℝ)) *
                      ((subIndepNum G W : ℝ) ^ E / (subIndepNum G (D' s) : ℝ) ^ E) =
                      ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G (D' s) : ℝ) := by
                  field_simp [hDs_rpow_pos.ne']
                rwa [hcancel] at hmul
              have hcl_sup :
                  (∑ s : Fin r, (subCliqueNum G (D' s) : ℝ)) ≤ (subCliqueNum G W : ℝ) := by
                exact_mod_cast sum_subCliqueNum_le_of_isCompleteBlockade
                  (fun s => (hD'_props s).1) hD'_comp
              calc (W.card : ℝ) ^ c
                  ≤ ∑ s : Fin r,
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
            · have ihZ := ih Z.card (by omega) Z rfl (hZW.trans hWU₀) hZ_ne
              have hclZ : (subCliqueNum G Z : ℝ) ≤ (subCliqueNum G W : ℝ) := by
                exact_mod_cast subCliqueNum_mono hZW
              have hZ_ind_pos : (0 : ℝ) < (subIndepNum G Z : ℝ) ^ E := by
                have h1 : (1 : ℝ) ≤ (subIndepNum G Z : ℝ) := by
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
          · have hα2 : subIndepNum G W ≤ 2 := by omega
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
            have : W.card ≤ M₁ := (not_le.mp hlarge).le
            exact_mod_cast this
          have hWc_le : (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hW_le_M₁ hc_pos.le
          have : (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
            calc (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * 1 := by linarith
              _ ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E :=
                  mul_le_mul_of_nonneg_left h1_le_indE (by positivity)
          linarith
      · have hnot_act : (W.card : ℝ) ^ c ≤ (M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E :=
          not_lt.mp hact
        calc (W.card : ℝ) ^ c
            ≤ ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * 1 := by linarith
          _ ≤ ((M₁ : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E) * (subCliqueNum G W : ℝ) :=
              mul_le_mul_of_nonneg_left h1_le_cl (by positivity)
  intro W hWU₀ hW_ne
  exact hmain W.card W rfl hWU₀ hW_ne

/-- **Simultaneous Outer + Tail `α`-Weighted Potential Accumulation Under Operadic Flattening**:
When `B_blk : Fin (s + 1) → Finset V` inside `W` is flattened at its tail `B_blk (Fin.last s)` by
an `r`-block complete blockade `X : Fin r → Finset V` via `completeBlockade_extend_last` (`0 ≤ E`,
`0 < c`), the resulting `(s + r)`-block complete blockade `B_full : Fin (s + r) → Finset V`
simultaneously accumulates **both** all `s` `α`-weighted outer-block terms and all `r` tail terms:
`(∑ j : Fin s, |B_blk j|^c * (α(W) / α(B_blk j))^E) + (∑ t : Fin r, |X t|^c) ≤ ∑ i : Fin (s + r), |B_full i|^c * (α(W) / α(B_full i))^E`. -/
theorem alphaWeighted_completeBlockade_extend_last
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {W : Finset V} {s r : ℕ} {c E : ℝ}
    {B_blk : Fin (s + 1) → Finset V} {X : Fin r → Finset V}
    (_hc_pos : 0 < c) (hE_nn : 0 ≤ E)
    (hB_props : ∀ j : Fin (s + 1), B_blk j ⊆ W ∧ (B_blk j).Nonempty)
    (hB_blk : IsCompleteBlockade G B_blk)
    (hX_props : ∀ t : Fin r, X t ⊆ B_blk (Fin.last s) ∧ (X t).Nonempty)
    (hX_blk : IsCompleteBlockade G X) :
    ∃ B_full : Fin (s + r) → Finset V,
      (∀ i : Fin (s + r), B_full i ⊆ W ∧ (B_full i).Nonempty) ∧
      IsCompleteBlockade G B_full ∧
      s + (∑ t : Fin r, subCliqueNum G (X t)) ≤ subCliqueNum G W ∧
      (∑ j : Fin s,
          ((B_blk j.castSucc).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_blk j.castSucc) : ℝ)) ^ E) +
        (∑ t : Fin r, ((X t).card : ℝ) ^ c) ≤
      ∑ i : Fin (s + r),
        ((B_full i).card : ℝ) ^ c *
          ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E := by
  obtain ⟨B_full, hBf_props, hleft, hright, hBf_blk, _, hs_sum⟩ :=
    completeBlockade_extend_last G hB_props hB_blk hX_props hX_blk
  refine ⟨B_full, hBf_props, hBf_blk, hs_sum, ?_⟩
  rw [Fin.sum_univ_add]
  have hcast_eq : ∀ j : Fin s, B_full (Fin.castAdd r j) = B_blk j.castSucc := by
    intro j
    have hj : Fin.castAdd r j = ⟨j.1, by omega⟩ := by ext; rfl
    rw [hj, hleft j]
  have hnat_eq : ∀ t : Fin r, B_full (Fin.natAdd s t) = X t := by
    intro t
    have ht : Fin.natAdd s t = ⟨s + t.1, by omega⟩ := by ext; rfl
    rw [ht, hright t]
  have hsum_left :
      (∑ j : Fin s,
          ((B_blk j.castSucc).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_blk j.castSucc) : ℝ)) ^ E) =
        ∑ j : Fin s,
          ((B_full (Fin.castAdd r j)).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_full (Fin.castAdd r j)) : ℝ)) ^ E := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hcast_eq j]
  have hsum_right :
      (∑ t : Fin r, ((X t).card : ℝ) ^ c) ≤
        ∑ t : Fin r,
          ((B_full (Fin.natAdd s t)).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_full (Fin.natAdd s t)) : ℝ)) ^ E := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [hnat_eq t]
    have hXt_W : X t ⊆ W := (hX_props t).1.trans (hB_props (Fin.last s)).1
    have h1_le_Xt : (1 : ℝ) ≤ (subIndepNum G (X t) : ℝ) := by
      exact_mod_cast one_le_subIndepNum (hX_props t).2
    have hXt_le_W : (subIndepNum G (X t) : ℝ) ≤ (subIndepNum G W : ℝ) := by
      exact_mod_cast subIndepNum_mono hXt_W
    have h1_le_div : (1 : ℝ) ≤ (subIndepNum G W : ℝ) / (subIndepNum G (X t) : ℝ) :=
      (one_le_div (by linarith)).mpr hXt_le_W
    have h1_le_rpow :
        (1 : ℝ) ≤ ((subIndepNum G W : ℝ) / (subIndepNum G (X t) : ℝ)) ^ E :=
      Real.one_le_rpow h1_le_div hE_nn
    calc ((X t).card : ℝ) ^ c
        = ((X t).card : ℝ) ^ c * 1 := (mul_one _).symm
      _ ≤ ((X t).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (X t) : ℝ)) ^ E :=
          mul_le_mul_of_nonneg_left h1_le_rpow (by positivity)
  linarith

/-! ## Part 2: `α`-Dropping Outer-Block Iterated Max-Co-Degree Complete-Blockade Peeling -/

/-- **`α`-Dropping Outer-Block Iterated Max-Co-Degree Complete-Blockade Peeling**:
Refines `coGood_iterated_completeBlockade_to_constCoDensity` by peeling the root non-neighbor shell
`L₁` (`L₁.card = Δ ≥ 1`, `IsCompletePair G L₁ Out₂`, `subIndepNum G L₁ + 1 ≤ subIndepNum G U`)
rather than `B₁ = insert r_star L₁` in the `Out₂` branch, and `Y_left ⊆ L₁` in the midpoint branch.
Consequently, **either** `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`, **or** we obtain `1 ≤ s` and
an `(s + 1)`-block complete blockade `B_blk : Fin (s + 1) → Finset V` inside `U₀` such that:
1. **Strict Independence Drop on Every Outer Block**:
   `∀ j : Fin s, subIndepNum G (B_blk j.castSucc) + 1 ≤ subIndepNum G U₀`,
2. **Macroscopic Head-Block Quantitative Bound**:
   `(U₀.card : ℝ) < 2 * ((B_blk 0).card : ℝ) * (W.card : ℝ) ^ c ∨ 7 * U₀.card ≤ 64 * D_star * (B_blk 0).card`,
3. **Constant-Co-Density Tail Landing**:
   `10 * D_star < (B_blk (Fin.last s)).card` and `(B_blk (Fin.last s)).card < 8 * (4 * D_star + 1)`. -/
theorem maxCoDeg_alphaDrop_iterated_completeBlockade_to_constCoDensity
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
      (∀ j : Fin s, subIndepNum G (B_blk j.castSucc) + 1 ≤ subIndepNum G U₀) ∧
      ((U₀.card : ℝ) < 2 * ((B_blk 0).card : ℝ) * (W.card : ℝ) ^ c ∨
       7 * U₀.card ≤ 64 * D_star * (B_blk 0).card) ∧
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
        (∀ j : Fin s, subIndepNum G (B_blk j.castSucc) + 1 ≤ subIndepNum G U) ∧
        ((U.card : ℝ) < 2 * ((B_blk 0).card : ℝ) * (W.card : ℝ) ^ c ∨
         7 * U.card ≤ 64 * D_star * (B_blk 0).card) ∧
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
      · have hU_lt_clq : (U.card : ℝ) < (W.card : ℝ) ^ c * ((Δ + 1 : ℕ) : ℝ) :=
          not_le.mp hclq
        have hΔ_pos : 1 ≤ Δ := by
          by_contra h0
          have hΔ0 : Δ = 0 := by omega
          have h4D_lt_U : 4 * (D_star : ℝ) < (U.card : ℝ) := by
            have : 4 * D_star < U.card := by omega
            exact_mod_cast this
          rw [hΔ0] at hU_lt_clq
          push_cast at hU_lt_clq
          linarith
        have h8Δ_U : 8 * (Δ + 1) ≤ U.card := by omega
        obtain ⟨hind_L₁, _, hbranches⟩ := hsplit hΔ_pos h8Δ_U
        let L₁ := U.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)
        have hL₁_U : L₁ ⊆ U := Finset.filter_subset _ U
        have hL₁_card : L₁.card = Δ := hr_eq
        have hex_step : ∃ X_head U_next : Finset V,
            X_head ⊆ U ∧ U_next ⊆ U ∧ X_head.Nonempty ∧
            subIndepNum G X_head + 1 ≤ subIndepNum G U ∧
            ((U.card : ℝ) < 2 * (X_head.card : ℝ) * (W.card : ℝ) ^ c ∨
             7 * U.card ≤ 64 * D_star * X_head.card) ∧
            5 * U.card < 16 * U_next.card ∧
            IsCompletePair G X_head U_next := by
          rcases hbranches with
            ⟨Out₂, hOut_U, h7U_16Out, _, hcomp_B₁_Out, _⟩ |
            ⟨Y_left, _, U_right, hYL₁, _, hUr_U', _, _, _, h5U_16Ur, h7U_16ΔY, h1_Y, hind_Y, hcomp_YU, _⟩
          · have hcomp_L₁_Out : IsCompletePair G L₁ Out₂ :=
              hcomp_mono (Finset.subset_insert r_star L₁) (Finset.Subset.refl Out₂) hcomp_B₁_Out
            have hhead_bound : (U.card : ℝ) < 2 * (L₁.card : ℝ) * (W.card : ℝ) ^ c := by
              rw [hL₁_card]
              have hΔ1_le : ((Δ + 1 : ℕ) : ℝ) ≤ 2 * (Δ : ℝ) := by
                have : Δ + 1 ≤ 2 * Δ := by omega
                exact_mod_cast this
              have hWc_nn : (0 : ℝ) ≤ (W.card : ℝ) ^ c := by positivity
              calc (U.card : ℝ) < (W.card : ℝ) ^ c * ((Δ + 1 : ℕ) : ℝ) := hU_lt_clq
                _ ≤ (W.card : ℝ) ^ c * (2 * (Δ : ℝ)) :=
                    mul_le_mul_of_nonneg_left hΔ1_le hWc_nn
                _ = 2 * (Δ : ℝ) * (W.card : ℝ) ^ c := by ring
            exact ⟨L₁, Out₂, hL₁_U, hOut_U, Finset.card_pos.mp (by omega), hind_L₁,
              Or.inl hhead_bound, by omega, hcomp_L₁_Out⟩
          · have hhead_bound2 : 7 * U.card ≤ 64 * D_star * Y_left.card := by
              calc 7 * U.card ≤ 16 * Δ * Y_left.card := h7U_16ΔY
                _ ≤ 16 * (4 * D_star) * Y_left.card :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hΔ_le_4D)
                _ = 64 * D_star * Y_left.card := by ring
            exact ⟨Y_left, U_right, hYL₁.trans hL₁_U, hUr_U'.trans Finset.sdiff_subset,
              Finset.card_pos.mp h1_Y, hind_Y, Or.inr hhead_bound2, h5U_16Ur, hcomp_YU⟩
        obtain ⟨X_head, U_next, hX_U, hUn_U, hX_ne, hind_X, hhead_X, h5U_16Un, hcomp_XU⟩ := hex_step
        have hUn_ne : U_next.Nonempty := Finset.card_pos.mp (by omega)
        have hcard_sum : X_head.card + U_next.card ≤ U.card := by
          rw [← Finset.card_union_of_disjoint hcomp_XU.1]
          exact Finset.card_le_card (Finset.union_subset hX_U hUn_U)
        have hX_pos : 1 ≤ X_head.card := Finset.card_pos.mpr hX_ne
        have hUn_fuel : U_next.card ≤ fuel := by omega
        by_cases hstop : U_next.card < 8 * (4 * D_star + 1)
        · right
          let B_blk : Fin 2 → Finset V := Fin.cases X_head (fun _ : Fin 1 => U_next)
          have hprops : ∀ j : Fin 2, B_blk j ⊆ U ∧ (B_blk j).Nonempty :=
            Fin.cases ⟨hX_U, hX_ne⟩ (fun _ => ⟨hUn_U, hUn_ne⟩)
          have hblk : IsCompleteBlockade G B_blk := by
            refine Fin.cases ?_ ?_
            · refine Fin.cases (fun h => (h rfl).elim) (fun _ _ => hcomp_XU)
            · intro i₀
              refine Fin.cases (fun _ => hcomp_symm hcomp_XU) (fun i₁ h => ?_)
              exact (h (congrArg Fin.succ (Subsingleton.elim i₀ i₁))).elim
          have hdrop_all : ∀ j : Fin 1, subIndepNum G (B_blk j.castSucc) + 1 ≤ subIndepNum G U := by
            intro j
            have hj0 : j.castSucc = (0 : Fin 2) := by
              have : j = 0 := Subsingleton.elim j 0
              subst this; rfl
            rw [hj0]; exact hind_X
          have hB0_eq : B_blk 0 = X_head := rfl
          have hlast_eq : B_blk (Fin.last 1) = U_next := rfl
          refine ⟨1, B_blk, le_rfl, hprops, hblk, hdrop_all, ?_, ?_, ?_⟩
          · rwa [hB0_eq]
          · rw [hlast_eq]; omega
          · rw [hlast_eq]; exact hstop
        · have h8_Un : 8 * (4 * D_star + 1) ≤ U_next.card := not_lt.mp hstop
          rcases ih U_next (hUn_U.trans hU_sub) h8_Un hUn_fuel with
            hclq_next | ⟨s', B_tail, _, htail_props, htail_blk, htail_drop, _, h10_last, hlt_last⟩
          · left
            exact hclq_next.trans (by exact_mod_cast subCliqueNum_mono hUn_U)
          · right
            let B_blk : Fin ((s' + 1) + 1) → Finset V := Fin.cases X_head B_tail
            have hprops : ∀ j : Fin ((s' + 1) + 1), B_blk j ⊆ U ∧ (B_blk j).Nonempty :=
              Fin.cases ⟨hX_U, hX_ne⟩ (fun j =>
                ⟨(htail_props j).1.trans hUn_U, (htail_props j).2⟩)
            have hblk : IsCompleteBlockade G B_blk := by
              refine Fin.cases ?_ ?_
              · refine Fin.cases (fun h => (h rfl).elim) (fun j _ =>
                  hcomp_mono (Finset.Subset.refl X_head) (htail_props j).1 hcomp_XU)
              · intro i
                refine Fin.cases (fun _ =>
                  hcomp_symm (hcomp_mono (Finset.Subset.refl X_head) (htail_props i).1 hcomp_XU))
                  (fun j hij => htail_blk i j (fun h => hij (congrArg Fin.succ h)))
            have hdrop_all :
                ∀ j : Fin (s' + 1), subIndepNum G (B_blk j.castSucc) + 1 ≤ subIndepNum G U := by
              refine Fin.cases ?_ ?_
              · exact hind_X
              · intro j
                have hsucc_eq : (j.succ).castSucc = (j.castSucc).succ := by ext; rfl
                rw [hsucc_eq]
                change subIndepNum G (B_tail j.castSucc) + 1 ≤ subIndepNum G U
                exact (htail_drop j).trans (subIndepNum_mono hUn_U)
            have hB0_eq : B_blk 0 = X_head := rfl
            have hlast_eq : B_blk (Fin.last (s' + 1)) = B_tail (Fin.last s') := by
              have hl : Fin.last (s' + 1) = (Fin.last s').succ := by ext; simp [Fin.last]
              rw [hl]; rfl
            refine ⟨s' + 1, B_blk, by omega, hprops, hblk, hdrop_all, ?_, ?_, ?_⟩
            · rwa [hB0_eq]
            · rwa [hlast_eq]
            · rwa [hlast_eq]
  have h8_U₀ : 8 * (4 * D_star + 1) ≤ U₀.card := by omega
  rcases hiter U₀.card U₀ (Finset.Subset.refl U₀) h8_U₀ le_rfl with
    hclq_U₀ | ⟨s, B_blk, hs_pos, hprops, hblk, hdrop_all, hhead0, h10_last, hlt_last⟩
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
    exact ⟨s, B_blk, hs_pos, hprops, hblk, hdrop_all, hhead0, hsum_cl, hs_cl, h10_last, hlt_last⟩

/-! ## Part 3: `7×` Sharper `32 κ c²` True-Exponent-`c` Sperner / Multi-Slice Closure on True `512`-Constant Co-Density Tails -/

/-- **`32 κ c²` True-Exponent-`c` Sperner Blockade vs. Drop-Slice Step on True `512`-Constant Co-Density Tails**:
On any nonempty residual `R ⊆ S_tail ⊆ U_tail ⊆ W` (`U_tail.card < 512 * D_tail`, `3 * D_tail ≤ 4 * D'`,
`8 * a ≤ 3 * D_tail`, `64 * a ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2`, `256 ≤ a`, `subIndepNum G W ≤ a`,
`0 < c ≤ 1 / 192`) where `U_tail` sits at relative scale `(W.card : ℝ) ^ (1 - κ * c) ≤ (U_tail.card : ℝ)`
(`0 ≤ κ`, `κ * c ≤ 1 / 2`) and **`(W.card : ℝ) ^ (32 * κ * c ^ 2) ≤ (a : ℝ)`**, **either**:
1. **True-Exponent-`c` `r`-Block Complete Blockade Inside `R`** (`2 ≤ r`):
   `∃ (r : ℕ) (X : Fin r → Finset V), 2 ≤ r ∧ (∀ t, X t ⊆ R ∧ (X t).Nonempty) ∧ IsCompleteBlockade G X ∧ (W.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X t).card : ℝ) ^ c`, **or**
2. **Non-Edge-Anchored `(1 / 2)`-Drop or `(⌊a^{1 / 16}⌋ + 1)`-Chain-Drop Slice in `R`**:
   `∃ (Z : Finset V) (p q : V), Z ⊆ R ∧ Z.Nonempty ∧ p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ ¬ G.Adj p q ∧ (∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z) ∧ (2 * subIndepNum G Z ≤ a ∨ subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)`. -/
theorem trueConstTail_sharp32c2_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_tail S_tail R : Finset V} {a D_tail D' : ℕ} {c κ : ℝ}
    (ha_big : 256 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 192)
    (_hκ_nn : 0 ≤ κ) (_hκc_le : κ * c ≤ 1 / 2)
    (hUt_scale : (W.card : ℝ) ^ (1 - κ * c) ≤ (U_tail.card : ℝ))
    (hsharp : (W.card : ℝ) ^ (32 * κ * c ^ 2) ≤ (a : ℝ))
    (hR_St : R ⊆ S_tail) (hSt_Ut : S_tail ⊆ U_tail) (hUt_W : U_tail ⊆ W)
    (hR_ne : R.Nonempty)
    (hUt_512 : U_tail.card < 512 * D_tail)
    (h3_4 : 3 * D_tail ≤ 4 * D')
    (h8a_3D : 8 * a ≤ 3 * D_tail)
    (h64_9D2 : 64 * a ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2)
    (hR_minD : ∀ u ∈ R, D' ≤ (R.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) :
    (∃ (r : ℕ) (X : Fin r → Finset V),
      2 ≤ r ∧
      (∀ t : Fin r, X t ⊆ R ∧ (X t).Nonempty) ∧
      IsCompleteBlockade G X ∧
      (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun t : Fin r => ((X t).card : ℝ) ^ c)) ∨
    (∃ (Z : Finset V) (p q : V),
      Z ⊆ R ∧ Z.Nonempty ∧
      p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ ¬ G.Adj p q ∧
      (∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z) ∧
      (2 * subIndepNum G Z ≤ a ∨
       subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) := by
  have ha_pos : 1 ≤ a := by omega
  have hR_Ut : R ⊆ U_tail := hR_St.trans hSt_Ut
  have hR_W : R ⊆ W := hR_Ut.trans hUt_W
  have hR_ind_a : subIndepNum G R ≤ a := (subIndepNum_mono hR_W).trans hW_ind
  have h2a_le_D' : 2 * a ≤ D' := by omega
  have hD'_pos : 1 ≤ D' := by omega
  have hUt_1024 : U_tail.card < 1024 * D' := by omega
  have h4a2R_le_D'2 : 4 * a ^ 2 * R.card ≤ D' ^ 2 := by
    have hR_le_St : R.card ≤ S_tail.card := Finset.card_le_card hR_St
    have h1 : 16 * (4 * a ^ 2 * R.card) ≤ 16 * D' ^ 2 := by
      calc 16 * (4 * a ^ 2 * R.card)
          = 64 * a ^ 2 * R.card := by ring
        _ ≤ 64 * a ^ 2 * S_tail.card := Nat.mul_le_mul_left _ hR_le_St
        _ ≤ 9 * D_tail ^ 2 := h64_9D2
        _ = (3 * D_tail) ^ 2 := by ring
        _ ≤ (4 * D') ^ 2 := Nat.pow_le_pow_left h3_4 2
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
  obtain ⟨A_star, Δ, hA_star_A, hA_star_ne, hΔ_pos, _, hA_star_bounds, hStot_le⟩ :=
    exists_truncated_dyadic_regularized_probe_zone A B.card degB
      (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)) hStot_pos
  by_cases hhalf_drop : 2 * subIndepNum G A_star ≤ a
  · right
    refine ⟨A_star, v, u, hA_star_A.trans (Finset.filter_subset _ R), hA_star_ne,
      hvR, huR, huv_ne.symm, fun h => hnot_uv h.symm, ?_, Or.inl hhalf_drop⟩
    intro z hz
    have hzA := (Finset.mem_filter.mp (hA_star_A hz)).2
    exact ⟨hzA.2.1, hzA.1, hzA.2.2.2, hzA.2.2.1⟩
  · let L_1024 := Nat.log 2 (8 * 1024 ^ 3 * a ^ 3) + 3
    have hR_le_Ut : R.card ≤ U_tail.card := Finset.card_le_card hR_Ut
    have hA_le_Ut : A.card ≤ U_tail.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hR_le_Ut
    have hB_le_Ut : B.card ≤ U_tail.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hR_le_Ut
    have hAstar_le_Ut : A_star.card ≤ U_tail.card :=
      (Finset.card_le_card hA_star_A).trans hA_le_Ut
    have hUt3_le : U_tail.card ^ 3 ≤ 1024 ^ 3 * D' ^ 3 := by
      calc U_tail.card ^ 3 ≤ (1024 * D') ^ 3 := Nat.pow_le_pow_left hUt_1024.le 3
        _ = 1024 ^ 3 * D' ^ 3 := by ring
    have hquot_le : (A.card * B.card) / S_tot ≤ 8 * 1024 ^ 3 * a ^ 3 := by
      have h1 : ((A.card * B.card) / S_tot) * S_tot ≤ U_tail.card ^ 2 := by
        calc ((A.card * B.card) / S_tot) * S_tot
            ≤ A.card * B.card := Nat.div_mul_le_self _ _
          _ ≤ U_tail.card * U_tail.card := Nat.mul_le_mul hA_le_Ut hB_le_Ut
          _ = U_tail.card ^ 2 := (sq U_tail.card).symm
      have h2 : D' ^ 3 ≤ 8 * a ^ 3 * U_tail.card * S_tot :=
        hD3_cross.trans (Nat.mul_le_mul_right S_tot (Nat.mul_le_mul_left (8 * a ^ 3) hR_le_Ut))
      have h3 : (((A.card * B.card) / S_tot) * D' ^ 3) * S_tot ≤
          (8 * 1024 ^ 3 * a ^ 3 * D' ^ 3) * S_tot := by
        calc (((A.card * B.card) / S_tot) * D' ^ 3) * S_tot
            = ((A.card * B.card) / S_tot) * S_tot * D' ^ 3 := by ring
          _ ≤ U_tail.card ^ 2 * (8 * a ^ 3 * U_tail.card * S_tot) := Nat.mul_le_mul h1 h2
          _ = 8 * a ^ 3 * U_tail.card ^ 3 * S_tot := by ring
          _ ≤ 8 * a ^ 3 * (1024 ^ 3 * D' ^ 3) * S_tot :=
              Nat.mul_le_mul_right S_tot (Nat.mul_le_mul_left (8 * a ^ 3) hUt3_le)
          _ = (8 * 1024 ^ 3 * a ^ 3 * D' ^ 3) * S_tot := by ring
      have h3' := Nat.le_of_mul_le_mul_right h3 hStot_pos
      exact Nat.le_of_mul_le_mul_right (by linarith) hD3_pos
    have hL_ge : Nat.log 2 ((A.card * B.card) / S_tot) + 3 ≤ L_1024 :=
      Nat.add_le_add_right (Nat.log_mono_right hquot_le) 3
    have hD3_Astar_Δ : D' ^ 3 ≤ 16 * a ^ 3 * L_1024 * U_tail.card * A_star.card * Δ := by
      calc D' ^ 3 ≤ 8 * a ^ 3 * R.card * S_tot := hD3_cross
        _ ≤ 8 * a ^ 3 * U_tail.card *
              (2 * (Nat.log 2 ((A.card * B.card) / S_tot) + 3) * A_star.card * Δ) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hR_le_Ut) hStot_le
        _ ≤ 8 * a ^ 3 * U_tail.card * (2 * L_1024 * A_star.card * Δ) := by
            refine Nat.mul_le_mul_left _ ?_
            exact Nat.mul_le_mul_right Δ
              (Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_left 2 hL_ge))
        _ = 16 * a ^ 3 * L_1024 * U_tail.card * A_star.card * Δ := by ring
    have hUt_pos : 1 ≤ U_tail.card := le_trans hR_ne.card_pos hR_le_Ut
    have hUt2_pos : 1 ≤ U_tail.card ^ 2 := Nat.one_le_pow 2 U_tail.card hUt_pos
    have hUt_le_Δ : U_tail.card ≤ 16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ := by
      have h1 : U_tail.card * U_tail.card ^ 2 ≤
          (16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ) * U_tail.card ^ 2 := by
        calc U_tail.card * U_tail.card ^ 2 = U_tail.card ^ 3 := by ring
          _ ≤ 1024 ^ 3 * D' ^ 3 := hUt3_le
          _ ≤ 1024 ^ 3 * (16 * a ^ 3 * L_1024 * U_tail.card * A_star.card * Δ) :=
              Nat.mul_le_mul_left _ hD3_Astar_Δ
          _ ≤ 1024 ^ 3 * (16 * a ^ 3 * L_1024 * U_tail.card * U_tail.card * Δ) := by
              refine Nat.mul_le_mul_left _ ?_
              exact Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ hAstar_le_Ut)
          _ = (16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ) * U_tail.card ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h1 hUt2_pos
    have hL_le : L_1024 ≤ 16 * 1024 ^ 3 * a ^ 3 := by
      have hlog_le : Nat.log 2 (8 * 1024 ^ 3 * a ^ 3) ≤ 8 * 1024 ^ 3 * a ^ 3 :=
        Nat.log_le_self 2 _
      have ha3_pos : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha_pos
      dsimp only [L_1024]; omega
    have hUt_le_a6Δ : U_tail.card ≤ (256 * 1024 ^ 6) * a ^ 6 * Δ := by
      calc U_tail.card ≤ 16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ := hUt_le_Δ
        _ ≤ 16 * 1024 ^ 3 * a ^ 3 * (16 * 1024 ^ 3 * a ^ 3) * Δ :=
            Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ hL_le)
        _ = (256 * 1024 ^ 6) * a ^ 6 * Δ := by ring
    let k := subIndepNum G A_star
    have hk_gt : a < 2 * k := not_le.mp hhalf_drop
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
      calc (2 : ℝ) = ((2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ (a : ℝ) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow (by positivity) ha_big_r (by positivity)
    have hp13_ge48 : (48 : ℝ) ≤ p_a ^ (13 : ℕ) := by
      have hp12_ge64 : (64 : ℝ) ≤ p_a ^ (12 : ℕ) := by
        calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
          _ ≤ (p_a ^ (2 : ℕ)) ^ (6 : ℕ) := pow_le_pow_left₀ (by positivity) h2_le_p2 6
          _ = p_a ^ (12 : ℕ) := by ring
      have hp12_nonneg : 0 ≤ p_a ^ (12 : ℕ) := pow_nonneg hp_nonneg 12
      calc (48 : ℝ) ≤ 64 * 1 := by norm_num
        _ ≤ p_a ^ (12 : ℕ) * p_a :=
            mul_le_mul hp12_ge64 h1_le_p (by norm_num) hp12_nonneg
        _ = p_a ^ (13 : ℕ) := by ring
    have hp16_eq : p_a ^ (16 : ℕ) = (a : ℝ) := by
      rw [← Real.rpow_natCast p_a 16, ← Real.rpow_mul (Nat.cast_nonneg a)]
      norm_num
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
      have : 1 ≤ W.card := le_trans hUt_pos (Finset.card_le_card hUt_W)
      exact_mod_cast this
    have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
    have hratio_rpow_le : ((W.card : ℝ) / (Δ : ℝ)) ^ c ≤ 2 * p_a := by
      have hW_decomp : (W.card : ℝ) = (W.card : ℝ) ^ (κ * c) * (W.card : ℝ) ^ (1 - κ * c) := by
        rw [← Real.rpow_add hW_pos]
        have hadd : κ * c + (1 - κ * c) = 1 := by ring
        rw [hadd, Real.rpow_one]
      have hUt_r : (U_tail.card : ℝ) ≤ (2 : ℝ) ^ (192 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (Δ : ℝ) := by
        have h1 : (U_tail.card : ℝ) ≤
            ((256 * 1024 ^ 6 : ℕ) : ℝ) * (a : ℝ) ^ (6 : ℕ) * (Δ : ℝ) := by
          exact_mod_cast hUt_le_a6Δ
        have h2 : ((256 * 1024 ^ 6 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (192 : ℕ) := by norm_num
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (by positivity)) hΔ_pos_r.le)
      have hdiv_le :
          (W.card : ℝ) / (Δ : ℝ) ≤
            (W.card : ℝ) ^ (κ * c) * ((2 : ℝ) ^ (192 : ℕ) * (a : ℝ) ^ (6 : ℕ)) := by
        rw [div_le_iff₀ hΔ_pos_r]
        calc (W.card : ℝ)
            = (W.card : ℝ) ^ (κ * c) * (W.card : ℝ) ^ (1 - κ * c) := hW_decomp
          _ ≤ (W.card : ℝ) ^ (κ * c) * (U_tail.card : ℝ) :=
              mul_le_mul_of_nonneg_left hUt_scale (by positivity)
          _ ≤ (W.card : ℝ) ^ (κ * c) * ((2 : ℝ) ^ (192 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (Δ : ℝ)) :=
              mul_le_mul_of_nonneg_left hUt_r (by positivity)
          _ = (W.card : ℝ) ^ (κ * c) * ((2 : ℝ) ^ (192 : ℕ) * (a : ℝ) ^ (6 : ℕ)) * (Δ : ℝ) := by
              ring
      have hrpow_prod :
          ((W.card : ℝ) ^ (κ * c) * ((2 : ℝ) ^ (192 : ℕ) * (a : ℝ) ^ (6 : ℕ))) ^ c =
            (W.card : ℝ) ^ (κ * c ^ 2) *
              (((2 : ℝ) ^ (192 : ℕ)) ^ c * ((a : ℝ) ^ (6 : ℕ)) ^ c) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hW_pos.le]
        ring_nf
      have hf1 : (W.card : ℝ) ^ (κ * c ^ 2) ≤ (a : ℝ) ^ (1 / 32 : ℝ) := by
        have heq : (W.card : ℝ) ^ (κ * c ^ 2) =
            ((W.card : ℝ) ^ (32 * κ * c ^ 2)) ^ (1 / 32 : ℝ) := by
          rw [← Real.rpow_mul hW_pos.le]; ring_nf
        rw [heq]
        exact Real.rpow_le_rpow (by positivity) hsharp (by positivity)
      have hf2 : ((2 : ℝ) ^ (192 : ℕ)) ^ c ≤ 2 := by
        calc ((2 : ℝ) ^ (192 : ℕ)) ^ c
            ≤ ((2 : ℝ) ^ (192 : ℕ)) ^ (1 / 192 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le
          _ = 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hf3 : ((a : ℝ) ^ (6 : ℕ)) ^ c ≤ (a : ℝ) ^ (1 / 32 : ℝ) := by
        have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ (6 : ℕ) :=
          one_le_pow₀ (by exact_mod_cast ha_pos)
        calc ((a : ℝ) ^ (6 : ℕ)) ^ c
            ≤ ((a : ℝ) ^ (6 : ℕ)) ^ (1 / 192 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ha1 hc_le
          _ = (a : ℝ) ^ (1 / 32 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
              norm_num
      have hprod_p :
          (a : ℝ) ^ (1 / 32 : ℝ) * (2 * (a : ℝ) ^ (1 / 32 : ℝ)) = 2 * p_a := by
        have ha_pos_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
        calc (a : ℝ) ^ (1 / 32 : ℝ) * (2 * (a : ℝ) ^ (1 / 32 : ℝ))
            = 2 * ((a : ℝ) ^ (1 / 32 : ℝ) * (a : ℝ) ^ (1 / 32 : ℝ)) := by ring
          _ = 2 * (a : ℝ) ^ ((1 / 32 : ℝ) + (1 / 32 : ℝ)) := by
              rw [← Real.rpow_add ha_pos_r]
          _ = 2 * p_a := by dsimp only [p_a]; norm_num
      calc ((W.card : ℝ) / (Δ : ℝ)) ^ c
          ≤ ((W.card : ℝ) ^ (κ * c) * ((2 : ℝ) ^ (192 : ℕ) * (a : ℝ) ^ (6 : ℕ))) ^ c :=
            Real.rpow_le_rpow (by positivity) hdiv_le hc_pos.le
        _ = (W.card : ℝ) ^ (κ * c ^ 2) *
              (((2 : ℝ) ^ (192 : ℕ)) ^ c * ((a : ℝ) ^ (6 : ℕ)) ^ c) := hrpow_prod
        _ ≤ (a : ℝ) ^ (1 / 32 : ℝ) * (2 * (a : ℝ) ^ (1 / 32 : ℝ)) := by
            refine mul_le_mul hf1 (mul_le_mul hf2 hf3 (by positivity) (by norm_num))
              (by positivity) (by positivity)
        _ = 2 * p_a := hprod_p
    let r : ℕ := max 2 (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c))
    have hr_ge2 : 2 ≤ r := le_max_left 2 _
    have hratio_le_r : ((W.card : ℝ) / (Δ : ℝ)) ^ c ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have hr_le_3p : (r : ℝ) ≤ 3 * p_a := by
      have hlt := (Nat.ceil_lt_add_one (by positivity :
        0 ≤ ((W.card : ℝ) / (Δ : ℝ)) ^ c)).le
      have hmax_r : (r : ℝ) = max (2 : ℝ) (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c) : ℝ) := by
        dsimp only [r]; exact_mod_cast rfl
      rw [hmax_r]
      exact max_le (by linarith) (by linarith)
    let d₀ : ℕ := Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1
    have hd₀_ge2 : 2 ≤ d₀ := by
      have hfl : 1 ≤ Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) :=
        Nat.le_floor (by rw [Nat.cast_one]; exact h1_le_p)
      dsimp only [d₀]; omega
    have hd₀_sub_le : ((d₀ - 1 : ℕ) : ℝ) ≤ p_a := by
      have heq : d₀ - 1 = Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) := by dsimp only [d₀]; omega
      rw [heq]; exact Nat.floor_le hp_nonneg
    have h4d2r_le_k : 2 * (4 * (d₀ - 1) ^ 2 * r) ≤ k := by
      have h_real : ((2 * (4 * (d₀ - 1) ^ 2 * r) : ℕ) : ℝ) ≤ (k : ℝ) := by
        have hcast : ((2 * (4 * (d₀ - 1) ^ 2 * r) : ℕ) : ℝ) =
            8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r : ℝ) := by push_cast; ring
        rw [hcast]
        have hd_sq : ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ p_a ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hd₀_sub_le 2
        have hprod : 8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r : ℝ) ≤ 24 * p_a ^ (3 : ℕ) := by
          calc 8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r : ℝ)
              ≤ 8 * p_a ^ (2 : ℕ) * (3 * p_a) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd_sq (by norm_num))
                  hr_le_3p (Nat.cast_nonneg _) (by positivity)
            _ = 24 * p_a ^ (3 : ℕ) := by ring
        have hp3_nonneg : 0 ≤ p_a ^ (3 : ℕ) := pow_nonneg hp_nonneg 3
        have h48_le_p16 : 48 * p_a ^ (3 : ℕ) ≤ p_a ^ (16 : ℕ) := by
          calc 48 * p_a ^ (3 : ℕ) ≤ p_a ^ (13 : ℕ) * p_a ^ (3 : ℕ) :=
                mul_le_mul_of_nonneg_right hp13_ge48 hp3_nonneg
            _ = p_a ^ (16 : ℕ) := by ring
        have ha_lt_2k_r : (a : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk_gt
        linarith
      exact_mod_cast h_real
    have hd₀_le_k : d₀ ≤ k := by
      have hr_pos : 1 ≤ r := by omega
      have hsq : d₀ - 1 ≤ (d₀ - 1) ^ 2 := Nat.le_self_pow (by decide) _
      have hmul : d₀ - 1 ≤ (d₀ - 1) ^ 2 * r :=
        hsq.trans (Nat.le_mul_of_pos_right _ hr_pos)
      have h4 : 4 * (d₀ - 1) ≤ 4 * (d₀ - 1) ^ 2 * r := by
        calc 4 * (d₀ - 1) ≤ 4 * ((d₀ - 1) ^ 2 * r) := Nat.mul_le_mul_left 4 hmul
          _ = 4 * (d₀ - 1) ^ 2 * r := by ring
      omega
    have hk_pos : 1 ≤ k := by omega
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
      rw [hsym]; exact (hA_star_bounds (I i) (hI_star i)).1
    let S₁ := ∑ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card
    have hkΔ_le_2S₁ : k * Δ ≤ 2 * S₁ := by
      calc k * Δ = ∑ _i : Fin k, Δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin k, 2 * (B.filter (fun y => ¬ G.Adj y (I i))).card := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
                B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
            rw [hsym]; exact (hA_star_bounds (I i) (hI_star i)).2
        _ = 2 * S₁ := by rw [← Finset.mul_sum]
    have hS₁_large : 4 * (d₀ - 1) ^ 2 * r * Δ ≤ S₁ := by
      have h2 : 2 * (4 * (d₀ - 1) ^ 2 * r * Δ) ≤ 2 * S₁ := by
        calc 2 * (4 * (d₀ - 1) ^ 2 * r * Δ)
            = (2 * (4 * (d₀ - 1) ^ 2 * r)) * Δ := by ring
          _ ≤ k * Δ := Nat.mul_le_mul_right Δ h4d2r_le_k
          _ ≤ 2 * S₁ := hkΔ_le_2S₁
      omega
    rcases uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six
      hfree (U := R) hnot_uv hd₀_ge2 hd₀_le_k hΔ_pos I hI_inj hI_A hI_ind hI_upper hS₁_large with
      ⟨_, X, _, _, hX_props, hX_blk⟩ | ⟨hS₁_le_Bge, hBge_drop⟩
    · left
      have hB_R : B ⊆ R := Finset.filter_subset _ R
      refine ⟨r, X, hr_ge2, fun t => ⟨(hX_props t).1.trans hB_R,
        Finset.card_pos.mp (hΔ_pos.trans (hX_props t).2.1)⟩, hX_blk, ?_⟩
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
            exact Real.rpow_le_rpow hΔ_pos_r.le
              (by exact_mod_cast (hX_props t).2.1) hc_pos.le
    · right
      let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
      have hk_Δ_4 : k * Δ ≤ k * (4 * B_ge.card) := by
        calc k * Δ ≤ 2 * S₁ := hkΔ_le_2S₁
          _ ≤ 2 * (2 * k * B_ge.card) := Nat.mul_le_mul_left 2 hS₁_le_Bge
          _ = k * (4 * B_ge.card) := by ring
      have hΔ_le_4B : Δ ≤ 4 * B_ge.card := Nat.le_of_mul_le_mul_left hk_Δ_4 hk_pos
      have hBge_ne : B_ge.Nonempty := Finset.card_pos.mp (by omega)
      have hBge_R : B_ge ⊆ R := (Finset.filter_subset _ B).trans (Finset.filter_subset _ R)
      have hdrop_a : subIndepNum G B_ge + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a := by
        have h1 : subIndepNum G B_ge + d₀ ≤ a := hBge_drop.trans hR_ind_a
        dsimp only [d₀] at h1; omega
      refine ⟨B_ge, u, v, hBge_R, hBge_ne, huR, hvR, huv_ne, hnot_uv, ?_, Or.inr hdrop_a⟩
      intro z hz
      have hzB := (Finset.mem_filter.mp ((Finset.filter_subset _ B) hz)).2
      exact ⟨hzB.1, hzB.2.1, hzB.2.2.1, hzB.2.2.2⟩

/-- **`32 κ c²` True-Exponent-`c` Operadic Complete-Blockade Closure vs. `> D_tail / 4` Multi-Slice
Packing on True `512`-Constant Co-Density Tails**:
Iterates `trueConstTail_sharp32c2_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six` on any
`(s' + 1)`-block complete blockade `B_ext : Fin (s' + 1) → Finset V` inside `W` whose tail
`U_tail = B_ext (Fin.last s')` satisfies `U_tail.card < 512 * D_tail` at relative scale
`(W.card : ℝ) ^ (1 - κ * c) ≤ (U_tail.card : ℝ)` (`0 ≤ κ`, `κ * c ≤ 1 / 2`, `0 < c ≤ 1 / 192`,
`0 ≤ E`, `256 ≤ a`, `subIndepNum G W ≤ a`, `1 ≤ D_tail`, `8 * a ≤ 3 * D_tail`,
`64 * a ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2`, `S_tail ⊆ U_tail`,
`∀ u ∈ S_tail, D_tail ≤ nondeg_{S_tail}(u)`). Whenever **`(W.card : ℝ) ^ (32 * κ * c ^ 2) ≤ (a : ℝ)`**,
**either**:
1. **Simultaneous Outer + Tail True-Exponent-`c` Operadic `(s' + r)`-Block Complete Blockade**:
   `∃ (r : ℕ) (X : Fin r → Finset V) (B_full : Fin (s' + r) → Finset V)` (`2 ≤ r`) with
   `IsCompleteBlockade G B_full`, `(∀ i, B_full i ⊆ W ∧ (B_full i).Nonempty)`,
   `s' + (∑ t, subCliqueNum G (X t)) ≤ subCliqueNum G W`,
   **`(W.card : ℝ) ^ c ≤ ∑ t : Fin r, ((X t).card : ℝ) ^ c`**, and
   `(W.card : ℝ) ^ c + ∑ j : Fin s', ((B_ext j.castSucc).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E ≤ ∑ i : Fin (s' + r), ((B_full i).card : ℝ) ^ c * ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E`, **or**
2. **Macroscopic `> D_tail / 4` (`> |U_tail| / 2048`) Disjoint Drop-Slice Packing Inside `S_tail`**:
   `∃ (M : ℕ) (Z : Fin M → Finset V) (p q : Fin M → V)` (`1 ≤ M`) pairwise-disjoint inside `S_tail`
   with `D_tail < 4 * (Finset.univ.biUnion Z).card`, `U_tail.card < 2048 * (Finset.univ.biUnion Z).card`,
   and `(2 * subIndepNum G (Z j) ≤ a ∨ subIndepNum G (Z j) + ⌊a^{1/16}⌋ + 1 ≤ a)` on every slice. -/
theorem trueConstTail_sharp32c2_globalBlockade_or_multiSlice_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_tail : Finset V} {a s' D_tail : ℕ} {c E κ : ℝ}
    {B_ext : Fin (s' + 1) → Finset V}
    (ha_big : 256 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 192) (hE_nn : 0 ≤ E)
    (hκ_nn : 0 ≤ κ) (hκc_le : κ * c ≤ 1 / 2)
    (hB_props : ∀ i : Fin (s' + 1), B_ext i ⊆ W ∧ (B_ext i).Nonempty)
    (hB_blk : IsCompleteBlockade G B_ext)
    (hUt_scale : (W.card : ℝ) ^ (1 - κ * c) ≤ ((B_ext (Fin.last s')).card : ℝ))
    (hsharp : (W.card : ℝ) ^ (32 * κ * c ^ 2) ≤ (a : ℝ))
    (_hDt_pos : 1 ≤ D_tail)
    (hUt_512 : (B_ext (Fin.last s')).card < 512 * D_tail)
    (h8a_3D : 8 * a ≤ 3 * D_tail)
    (h64_9D2 : 64 * a ^ 2 * S_tail.card ≤ 9 * D_tail ^ 2)
    (hSt_Ut : S_tail ⊆ B_ext (Fin.last s'))
    (hSt_ne : S_tail.Nonempty)
    (hSt_min : ∀ u ∈ S_tail, D_tail ≤ (S_tail.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) :
    let U_tail := B_ext (Fin.last s')
    (∃ (r : ℕ) (X : Fin r → Finset V) (B_full : Fin (s' + r) → Finset V),
      2 ≤ r ∧
      (∀ t : Fin r, X t ⊆ S_tail ∧ (X t).Nonempty) ∧
      (∀ i : Fin (s' + r), B_full i ⊆ W ∧ (B_full i).Nonempty) ∧
      IsCompleteBlockade G B_full ∧
      s' + (∑ t : Fin r, subCliqueNum G (X t)) ≤ subCliqueNum G W ∧
      (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun t : Fin r => ((X t).card : ℝ) ^ c) ∧
      (W.card : ℝ) ^ c +
        (∑ j : Fin s',
          ((B_ext j.castSucc).card : ℝ) ^ c *
            ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) ≤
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
  have hUt_eq : U_tail.card = (B_ext (Fin.last s')).card := rfl
  have hUt_W : U_tail ⊆ W := (hB_props (Fin.last s')).1
  obtain ⟨u₀, hu₀_St⟩ := hSt_ne
  have hDt_le_St : D_tail ≤ S_tail.card :=
    (hSt_min u₀ hu₀_St).trans (Finset.card_le_card (Finset.filter_subset _ S_tail))
  have hres_setup : ∀ {U_cov : Finset V},
      U_cov ⊆ S_tail → 4 * U_cov.card ≤ D_tail →
      (S_tail \ U_cov).Nonempty ∧
      3 * D_tail ≤ 4 * (D_tail - U_cov.card) ∧
      (∀ u ∈ S_tail \ U_cov,
        D_tail - U_cov.card ≤ ((S_tail \ U_cov).filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) := by
    intro U_cov hU_St h4U_le
    have hcard_add : (S_tail \ U_cov).card + U_cov.card = S_tail.card :=
      Finset.card_sdiff_add_card_eq_card hU_St
    refine ⟨Finset.card_pos.mp (by omega), by omega, fun u hu => ?_⟩
    have huSt : u ∈ S_tail := (Finset.mem_sdiff.mp hu).1
    have hsub : S_tail.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) ⊆
        (S_tail \ U_cov).filter (fun w => u ≠ w ∧ ¬ G.Adj u w) ∪ U_cov := by
      intro w hw
      obtain ⟨hwSt, hcond⟩ := Finset.mem_filter.mp hw
      by_cases hwU : w ∈ U_cov
      · exact Finset.mem_union_right _ hwU
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwSt, hwU⟩, hcond⟩)
    have hle := (hSt_min u huSt).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    omega
  have hloop : ∀ (fuel M : ℕ) (Z : Fin M → Finset V) (p q : Fin M → V),
      ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z →
      (∀ j : Fin M,
        Z j ⊆ S_tail ∧ (Z j).Nonempty ∧
        p j ∈ S_tail ∧ q j ∈ S_tail ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
        (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
        (2 * subIndepNum G (Z j) ≤ a ∨
         subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) →
      S_tail.card - (Finset.univ.biUnion Z).card ≤ fuel →
      (∃ (r : ℕ) (X : Fin r → Finset V) (B_full : Fin (s' + r) → Finset V),
        2 ≤ r ∧
        (∀ t : Fin r, X t ⊆ S_tail ∧ (X t).Nonempty) ∧
        (∀ i : Fin (s' + r), B_full i ⊆ W ∧ (B_full i).Nonempty) ∧
        IsCompleteBlockade G B_full ∧
        s' + (∑ t : Fin r, subCliqueNum G (X t)) ≤ subCliqueNum G W ∧
        (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun t : Fin r => ((X t).card : ℝ) ^ c) ∧
        (W.card : ℝ) ^ c +
          (∑ j : Fin s',
            ((B_ext j.castSucc).card : ℝ) ^ c *
              ((subIndepNum G W : ℝ) / (subIndepNum G (B_ext j.castSucc) : ℝ)) ^ E) ≤
          ∑ i : Fin (s' + r),
            ((B_full i).card : ℝ) ^ c *
              ((subIndepNum G W : ℝ) / (subIndepNum G (B_full i) : ℝ)) ^ E) ∨
      (∃ (M' : ℕ) (Z' : Fin M' → Finset V) (p' q' : Fin M' → V),
        1 ≤ M' ∧
        ((Finset.univ : Finset (Fin M')) : Set (Fin M')).PairwiseDisjoint Z' ∧
        (∀ j : Fin M',
          Z' j ⊆ S_tail ∧ (Z' j).Nonempty ∧
          p' j ∈ S_tail ∧ q' j ∈ S_tail ∧ p' j ≠ q' j ∧ ¬ G.Adj (p' j) (q' j) ∧
          (∀ z ∈ Z' j, z ≠ p' j ∧ z ≠ q' j ∧ G.Adj (p' j) z ∧ ¬ G.Adj (q' j) z) ∧
          (2 * subIndepNum G (Z' j) ≤ a ∨
           subIndepNum G (Z' j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) ∧
        D_tail < 4 * (Finset.univ.biUnion Z').card ∧
        U_tail.card < 2048 * (Finset.univ.biUnion Z').card) := by
    intro fuel
    induction fuel with
    | zero =>
      intro M Z p q hdisj hprops hfuel
      right
      have hU_sub : Finset.univ.biUnion Z ⊆ S_tail :=
        Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
      have hle_S := Finset.card_le_card hU_sub
      have hDt_lt : D_tail < 4 * (Finset.univ.biUnion Z).card := by omega
      have hM_pos : 1 ≤ M := by
        by_contra hM0
        have hm0 : M = 0 := by omega
        subst hm0
        simp at hDt_lt
      exact ⟨M, Z, p, q, hM_pos, hdisj, hprops, hDt_lt, by omega⟩
    | succ fuel ih =>
      intro M Z p q hdisj hprops hfuel
      have hU_sub : Finset.univ.biUnion Z ⊆ S_tail :=
        Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
      by_cases hdone : D_tail < 4 * (Finset.univ.biUnion Z).card
      · right
        have hM_pos : 1 ≤ M := by
          by_contra hM0
          have hm0 : M = 0 := by omega
          subst hm0
          simp at hdone
        exact ⟨M, Z, p, q, hM_pos, hdisj, hprops, hdone, by omega⟩
      · obtain ⟨hR_ne, h3_4, hR_minD⟩ := hres_setup hU_sub (not_lt.mp hdone)
        rcases trueConstTail_sharp32c2_spernerStep_or_dropSlice_of_inducedFree_cycleGraph_six
            hfree ha_big hW_ind hc_pos hc_le hκ_nn hκc_le hUt_scale hsharp
            Finset.sdiff_subset hSt_Ut hUt_W hR_ne hUt_512 h3_4 h8a_3D h64_9D2 hR_minD with
          ⟨r, X, hr2, hX_R, hX_blk, hX_sum⟩ |
          ⟨Z_new, p_new, q_new, hZ_R, hZ_ne, hpR, hqR, hpq, hnot_pq, hanc, hdrop⟩
        · left
          have hX_St : ∀ t : Fin r, X t ⊆ S_tail ∧ (X t).Nonempty :=
            fun t => ⟨(hX_R t).1.trans Finset.sdiff_subset, (hX_R t).2⟩
          have hX_Ut : ∀ t : Fin r, X t ⊆ B_ext (Fin.last s') ∧ (X t).Nonempty :=
            fun t => ⟨(hX_St t).1.trans hSt_Ut, (hX_St t).2⟩
          obtain ⟨B_full, hBf_props, hBf_blk, hs'_sum, hacc⟩ :=
            alphaWeighted_completeBlockade_extend_last G hc_pos hE_nn hB_props hB_blk hX_Ut hX_blk
          exact ⟨r, X, B_full, hr2, hX_St, hBf_props, hBf_blk, hs'_sum, hX_sum, by linarith⟩
        · let Z' : Fin (M + 1) → Finset V := Fin.snoc Z Z_new
          let p' : Fin (M + 1) → V := Fin.snoc p p_new
          let q' : Fin (M + 1) → V := Fin.snoc q q_new
          have hdisj_new : ∀ j : Fin M, Disjoint (Z j) Z_new := by
            intro j
            refine Finset.disjoint_left.mpr (fun x hxZ hxNew => ?_)
            exact (Finset.mem_sdiff.mp (hZ_R hxNew)).2
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxZ⟩)
          have hdisj' : ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint Z' := by
            intro i _ j _ hij
            change Disjoint (Z' i) (Z' j)
            induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last => exact (hij rfl).elim
              | cast j₀ =>
                simp only [Z', Fin.snoc_last, Fin.snoc_castSucc]
                exact (hdisj_new j₀).symm
            | cast i₀ =>
              induction j using Fin.lastCases with
              | last =>
                simp only [Z', Fin.snoc_last, Fin.snoc_castSucc]
                exact hdisj_new i₀
              | cast j₀ =>
                simp only [Z', Fin.snoc_castSucc]
                exact hdisj (Finset.mem_univ i₀) (Finset.mem_univ j₀)
                  (fun h => hij (congrArg Fin.castSucc h))
          have hprops' : ∀ j : Fin (M + 1),
              Z' j ⊆ S_tail ∧ (Z' j).Nonempty ∧
              p' j ∈ S_tail ∧ q' j ∈ S_tail ∧ p' j ≠ q' j ∧ ¬ G.Adj (p' j) (q' j) ∧
              (∀ z ∈ Z' j, z ≠ p' j ∧ z ≠ q' j ∧ G.Adj (p' j) z ∧ ¬ G.Adj (q' j) z) ∧
              (2 * subIndepNum G (Z' j) ≤ a ∨
               subIndepNum G (Z' j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) := by
            intro j
            induction j using Fin.lastCases with
            | last =>
              simp only [Z', p', q', Fin.snoc_last]
              exact ⟨hZ_R.trans Finset.sdiff_subset, hZ_ne,
                Finset.sdiff_subset hpR, Finset.sdiff_subset hqR,
                hpq, hnot_pq, hanc, hdrop⟩
            | cast j₀ =>
              simp only [Z', p', q', Fin.snoc_castSucc]
              exact hprops j₀
          have hbi_eq : Finset.univ.biUnion Z' = Finset.univ.biUnion Z ∪ Z_new := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨j, hj⟩
              induction j using Fin.lastCases with
              | last =>
                simp only [Z', Fin.snoc_last] at hj
                exact Or.inr hj
              | cast j₀ =>
                simp only [Z', Fin.snoc_castSucc] at hj
                exact Or.inl ⟨j₀, hj⟩
            · rintro (⟨j₀, hj₀⟩ | hx)
              · exact ⟨j₀.castSucc, by simp [Z', hj₀]⟩
              · exact ⟨Fin.last M, by simp [Z', hx]⟩
          have hdisj_bi : Disjoint (Finset.univ.biUnion Z) Z_new := by
            refine Finset.disjoint_left.mpr (fun x hxBi hxNew => ?_)
            obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxBi
            exact Finset.disjoint_left.mp (hdisj_new j) hxj hxNew
          have hlt_bi : (Finset.univ.biUnion Z).card < (Finset.univ.biUnion Z').card := by
            rw [hbi_eq, Finset.card_union_of_disjoint hdisj_bi]
            have := hZ_ne.card_pos
            omega
          exact ih (M + 1) Z' p' q' hdisj' hprops' (by omega)
  exact hloop S_tail.card 0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) (fun j => Fin.elim0 j) (by simp)

end ClassicalAlphaWeightedPotentialSection

/-! ## Part 4: Concrete `Fin 9` Cograph (`\overline{K_3} ⋈ (K_2 ⊔ K_1) ⋈ (K_2 ⊔ K_1)`) Coupled `α`-Weighted Blockade Witness -/

private def cograph9Part (u : Fin 9) : Nat :=
  u.1 / 3

private def cograph9AdjBool (u v : Fin 9) : Bool :=
  (cograph9Part u != cograph9Part v) ||
  ((u.1 == 3 && v.1 == 4) || (u.1 == 4 && v.1 == 3) ||
   (u.1 == 6 && v.1 == 7) || (u.1 == 7 && v.1 == 6))

private def cograph9Graph : SimpleGraph (Fin 9) where
  Adj u v := cograph9AdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableCograph9Adj : DecidableRel cograph9Graph.Adj :=
  fun u v => by
    change Decidable (cograph9AdjBool u v = true)
    infer_instance

private theorem cograph9_samePart_of_not_adj {u v : Fin 9}
    (hn : ¬ cograph9Graph.Adj u v) : cograph9Part u = cograph9Part v := by
  revert u v hn; decide

private theorem cograph9_part_card_eq_three (p : Fin 3) :
    (Finset.univ.filter (fun u : Fin 9 => cograph9Part u = p.1)).card = 3 := by
  revert p; decide

private theorem cograph9_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) cograph9Graph := by
  refine ⟨fun emb => ?_⟩
  have hn02 : ¬ cograph9Graph.Adj (emb 0) (emb 2) :=
    fun h => (by decide : ¬ (cycleGraph 6).Adj 0 2) (emb.map_rel_iff.mp h)
  have hn04 : ¬ cograph9Graph.Adj (emb 0) (emb 4) :=
    fun h => (by decide : ¬ (cycleGraph 6).Adj 0 4) (emb.map_rel_iff.mp h)
  have hn14 : ¬ cograph9Graph.Adj (emb 1) (emb 4) :=
    fun h => (by decide : ¬ (cycleGraph 6).Adj 1 4) (emb.map_rel_iff.mp h)
  have hp02 : cograph9Part (emb 0) = cograph9Part (emb 2) := cograph9_samePart_of_not_adj hn02
  have hp04 : cograph9Part (emb 0) = cograph9Part (emb 4) := cograph9_samePart_of_not_adj hn04
  have hp14 : cograph9Part (emb 1) = cograph9Part (emb 4) := cograph9_samePart_of_not_adj hn14
  let p : Fin 3 := ⟨cograph9Part (emb 0), by
    have := (emb 0).2; dsimp only [cograph9Part]; omega⟩
  let S : Finset (Fin 6) :=
    Finset.univ.filter (fun i : Fin 6 => i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 4)
  have hS_card : (S.image emb).card = 4 := by
    rw [Finset.card_image_of_injective _ emb.injective]
    decide
  have hS_sub : S.image emb ⊆ Finset.univ.filter (fun u : Fin 9 => cograph9Part u = p.1) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 := by
      have hm := (Finset.mem_filter.mp hi).2
      rcases hm with h | h | h | h <;>
        [exact Or.inl (Fin.ext h);
         exact Or.inr (Or.inl (Fin.ext h));
         exact Or.inr (Or.inr (Or.inl (Fin.ext h)));
         exact Or.inr (Or.inr (Or.inr (Fin.ext h)))]
    rcases hi4 with rfl | rfl | rfl | rfl
    · rfl
    · exact hp14.trans hp04.symm
    · exact hp02.symm
    · exact hp04.symm
  have hle := Finset.card_le_card hS_sub
  rw [hS_card, cograph9_part_card_eq_three p] at hle
  omega

/-- **Concrete `Fin 9` Coupled `α`-Weighted Outer + Tail Blockade Witness**:
Certifies an `InducedFree (cycleGraph 6)` cograph `G = \overline{K_3} ⋈ (K_2 ⊔ K_1) ⋈ (K_2 ⊔ K_1)`
on `W = Finset.univ : Finset (Fin 9)` (`|W| = 9`, `subIndepNum G univ = 3`,
`subCliqueNum G univ = 5`) where peeling the max-non-degree root `r_star = 0` produces the
`3`-block complete blockade `D' = ![[1, 2], [3, 4, 5], [6, 7, 8]]` (`|D' 0| = 2`, `|D' 1| = 3`,
`|D' 2| = 3`) in which **every** block drops independence number (`subIndepNum G (D' s) = 2 < 3`),
so the unweighted sum `∑_s |D' s|^1 = 8 < 9 = |W|^1` strictly fails while the coupled `α`-weighted
sum `∑_s |D' s|^c * (α(W) / α(D' s))^E` strictly exceeds `|W|^c` (e.g. at `c = 1/3, E = 1`). -/
theorem alphaWeighted_outerAndTail_blockade_witness :
    ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj)
      (D' : Fin 3 → Finset (Fin 9)),
      InducedFree (cycleGraph 6) G ∧
      subIndepNum G Finset.univ = 3 ∧
      5 ≤ subCliqueNum G Finset.univ ∧
      (∀ s : Fin 3, (D' s).Nonempty ∧ subIndepNum G (D' s) = 2) ∧
      IsCompleteBlockade G D' ∧
      (∑ s : Fin 3, (D' s).card) < (Finset.univ : Finset (Fin 9)).card ∧
      ((Finset.univ : Finset (Fin 9)).card : ℝ) ^ (1 / 3 : ℝ) <
        ∑ s : Fin 3,
          ((D' s).card : ℝ) ^ (1 / 3 : ℝ) *
            ((subIndepNum G Finset.univ : ℝ) / (subIndepNum G (D' s) : ℝ)) ^ (1 : ℝ) := by
  let D0 : Finset (Fin 9) := Finset.univ.filter (fun u : Fin 9 => 1 ≤ u.1 ∧ u.1 < 3)
  let D1 : Finset (Fin 9) := Finset.univ.filter (fun u : Fin 9 => 3 ≤ u.1 ∧ u.1 < 6)
  let D2 : Finset (Fin 9) := Finset.univ.filter (fun u : Fin 9 => 6 ≤ u.1)
  let D' : Fin 3 → Finset (Fin 9) := ![D0, D1, D2]
  have hind_univ : subIndepNum cograph9Graph Finset.univ = 3 := by
    apply le_antisymm
    · obtain ⟨I, _, hI_ind, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum cograph9Graph Finset.univ
      rw [← hI_card]
      by_cases hI_ne : I.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hI_ne
        let p : Fin 3 := ⟨cograph9Part x₀, by
          have := x₀.2; dsimp only [cograph9Part]; omega⟩
        have hsub : I ⊆ Finset.univ.filter (fun u : Fin 9 => cograph9Part u = p.1) := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
          by_cases hux : u = x₀
          · subst hux; rfl
          · exact cograph9_samePart_of_not_adj (hI_ind hu hx₀ hux)
        exact (Finset.card_le_card hsub).trans (cograph9_part_card_eq_three p).le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hI_ne]; decide
    · let I0 : Finset (Fin 9) := Finset.univ.filter (fun u : Fin 9 => u.1 < 3)
      have h012_ind : cograph9Graph.IsIndepSet (I0 : Set (Fin 9)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hle := card_le_subIndepNum_of_subset (Finset.subset_univ I0) h012_ind
      have hc : I0.card = 3 := by decide
      omega
  have hD'_blk : IsCompleteBlockade cograph9Graph D' := by
    intro i j hij
    refine ⟨?_, ?_⟩
    · revert i j hij; decide
    · intro u hu v hv; revert i j u v hij hu hv; decide
  have hD0_ind : subIndepNum cograph9Graph D0 = 2 := by
    apply le_antisymm
    · obtain ⟨I, hI_sub, _, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum cograph9Graph D0
      rw [← hI_card]
      exact (Finset.card_le_card hI_sub).trans (by decide : D0.card ≤ 2)
    · have hind : cograph9Graph.IsIndepSet (D0 : Set (Fin 9)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hle := card_le_subIndepNum_of_subset (Finset.Subset.refl D0) hind
      have hc : D0.card = 2 := by decide
      omega
  have hD1_ind : subIndepNum cograph9Graph D1 = 2 := by
    apply le_antisymm
    · obtain ⟨I, hI_sub, hI_ind, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum cograph9Graph D1
      rw [← hI_card]
      by_contra hgt
      have h3 : D1.card ≤ I.card := by
        have hc : D1.card = 3 := by decide
        omega
      have heq : I = D1 := Finset.eq_of_subset_of_card_le hI_sub h3
      subst heq
      exact hI_ind (by decide : (3 : Fin 9) ∈ D1) (by decide : (4 : Fin 9) ∈ D1)
        (by decide) (by decide)
    · let I1 : Finset (Fin 9) := Finset.univ.filter (fun u : Fin 9 => u.1 = 3 ∨ u.1 = 5)
      have hind : cograph9Graph.IsIndepSet (I1 : Set (Fin 9)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hsub : I1 ⊆ D1 := by decide
      have hle := card_le_subIndepNum_of_subset hsub hind
      have hc : I1.card = 2 := by decide
      omega
  have hD2_ind : subIndepNum cograph9Graph D2 = 2 := by
    apply le_antisymm
    · obtain ⟨I, hI_sub, hI_ind, hI_card⟩ :=
        exists_isIndepSet_card_eq_subIndepNum cograph9Graph D2
      rw [← hI_card]
      by_contra hgt
      have h3 : D2.card ≤ I.card := by
        have hc : D2.card = 3 := by decide
        omega
      have heq : I = D2 := Finset.eq_of_subset_of_card_le hI_sub h3
      subst heq
      exact hI_ind (by decide : (6 : Fin 9) ∈ D2) (by decide : (7 : Fin 9) ∈ D2)
        (by decide) (by decide)
    · let I2 : Finset (Fin 9) := Finset.univ.filter (fun u : Fin 9 => u.1 = 6 ∨ u.1 = 8)
      have hind : cograph9Graph.IsIndepSet (I2 : Set (Fin 9)) := by
        intro x hx y hy hne; revert x y hx hy hne; decide
      have hsub : I2 ⊆ D2 := by decide
      have hle := card_le_subIndepNum_of_subset hsub hind
      have hc : I2.card = 2 := by decide
      omega
  have hD'_ind : ∀ s : Fin 3, (D' s).Nonempty ∧ subIndepNum cograph9Graph (D' s) = 2 := by
    intro s
    rcases (by omega : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2) with hs | hs | hs
    · have hse : s = 0 := Fin.ext hs
      subst hse; exact ⟨by decide, hD0_ind⟩
    · have hse : s = 1 := Fin.ext hs
      subst hse; exact ⟨by decide, hD1_ind⟩
    · have hse : s = 2 := Fin.ext hs
      subst hse; exact ⟨by decide, hD2_ind⟩
  have hclq_univ : 5 ≤ subCliqueNum cograph9Graph Finset.univ := by
    let C5 : Finset (Fin 9) :=
      Finset.univ.filter (fun u : Fin 9 => u.1 = 0 ∨ u.1 = 3 ∨ u.1 = 4 ∨ u.1 = 6 ∨ u.1 = 7)
    have hclq : cograph9Graph.IsClique (C5 : Set (Fin 9)) := by
      intro x hx y hy hne; revert x y hx hy hne; decide
    have hle := card_le_subCliqueNum_of_subset (Finset.subset_univ C5) hclq
    have hc : C5.card = 5 := by decide
    omega
  have hsum_rpow :
      ((Finset.univ : Finset (Fin 9)).card : ℝ) ^ (1 / 3 : ℝ) <
        ∑ s : Fin 3,
          ((D' s).card : ℝ) ^ (1 / 3 : ℝ) *
            ((subIndepNum cograph9Graph Finset.univ : ℝ) /
              (subIndepNum cograph9Graph (D' s) : ℝ)) ^ (1 : ℝ) := by
    have h9_lt : (9 : ℝ) ^ (1 / 3 : ℝ) < (9 / 2 : ℝ) := by
      have hcube : ((9 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (9 / 2 : ℝ) ^ (3 : ℕ) := by
        have hlhs : ((9 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 9 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hlhs]; norm_num
      by_contra hge
      have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 2) (not_lt.mp hge) 3
      linarith
    have hge_each : ∀ s : Fin 3,
        (3 / 2 : ℝ) ≤
          ((D' s).card : ℝ) ^ (1 / 3 : ℝ) *
            ((subIndepNum cograph9Graph Finset.univ : ℝ) /
              (subIndepNum cograph9Graph (D' s) : ℝ)) ^ (1 : ℝ) := by
      intro s
      rw [hind_univ, (hD'_ind s).2, Real.rpow_one]
      have h1 : (1 : ℝ) ≤ ((D' s).card : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (hD'_ind s).1.card_pos) (by norm_num)
      nlinarith
    have hsum_ge :
        (9 / 2 : ℝ) ≤
          ∑ s : Fin 3,
            ((D' s).card : ℝ) ^ (1 / 3 : ℝ) *
              ((subIndepNum cograph9Graph Finset.univ : ℝ) /
                (subIndepNum cograph9Graph (D' s) : ℝ)) ^ (1 : ℝ) := by
      calc (9 / 2 : ℝ) = ∑ _s : Fin 3, (3 / 2 : ℝ) := by norm_num
        _ ≤ ∑ s : Fin 3,
              ((D' s).card : ℝ) ^ (1 / 3 : ℝ) *
                ((subIndepNum cograph9Graph Finset.univ : ℝ) /
                  (subIndepNum cograph9Graph (D' s) : ℝ)) ^ (1 : ℝ) :=
            Finset.sum_le_sum (fun s _ => hge_each s)
    have hcard9 : ((Finset.univ : Finset (Fin 9)).card : ℝ) = 9 := by simp
    rw [hcard9]
    exact lt_of_lt_of_le h9_lt hsum_ge
  exact ⟨cograph9Graph, instDecidableCograph9Adj, D', cograph9_inducedFree_cycleGraph_six,
    hind_univ, hclq_univ, hD'_ind, hD'_blk, by decide, hsum_rpow⟩

end TruthMines.ErdosHajnal
