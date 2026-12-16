/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.SellerOptimalWaterfill
public import TruthMines.AdditiveEFX.TwoZerosSpillover

/-!
# `m₀ = 2` Scarce Three-Agent Sub-Favorite Boundary and Post-Peeling Low-Surplus Reduction

This module proves two load-bearing results for closing `m 0 = 2` in four-agent three-type
complete `EFX₀` existence:

1. **Unconditional `m = (2, 2, M₂)` Complete `EFX₀` Existence When `|A| = 3`
   (`exists_typeCount_efx0_two_zeros_scarce_three_group`)**:
   When `m 0 = 2`, `3 ≤ |N₀|`, `max_worst ≤ 2`, and `(|A|, m 1) = (3, 2)` (with `2 ≤ m 2`), or
   symmetrically `(|B|, m 2) = (3, 2)` (with `2 ≤ m 1`), a complete `IsTypeCountEFX0 w` allocation
   `x` with `∀ i, x i 0 ≤ 1` exists unconditionally via four explicit constructions:
   - `F = N₀ ∩ A` two-frozen equitable heterogeneous split on `(A \ N₀) ∪ B`,
   - Shapley–Shubik disjoint unit-demand water-filling on `S₀ = {a₀, b₃}`, `S₁ = {a₁, a₂}`,
   - Explicit-price Walrasian water-filling on `[(1,0,0), (1,0,0), (0,2,0), (0,0,0)]` when
     `max (β a₀) (β a₁) ≤ β a₂`, and
   - Explicit-price 1-overlap Walrasian water-filling on `[(1,1,0), (1,0,0), (0,1,0), (0,0,0)]`
     when `β a₂ < max (β a₀) (β a₁)`.
2. **Post-Peeling `m₀ = 2` Reduction to Unfreezable Pure-Axis-Catching Low-Surplus
   (`two_zeros_reduces_to_low_surplus`)**:
   Combines sub-favorite round peeling (`Nat.find` on `two_zeros_catch_dichotomy`),
   `exists_typeCount_efx0_two_zeros_min_subfav_le_one`,
   `exists_typeCount_efx0_two_zeros_scarce_three_group`,
   `exists_efx0_or_frozen_envies_two_types`, and
   `exists_typeCount_efx0_two_zeros_no_pure_axis`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section TwoZerosScarceThreeGroup

/-- Branch A (`ss012`) helper for `exists_scarce_three_group_canonical_sorted`:
when `max (β 0) (β 1) ≤ β 2` and `α 3 < min (α 0) (α 1)`, explicit-price water-filling on
`[(1,0,0), (1,0,0), (0,2,0), (0,0,0)]` with `P = (am, am, 2 * β 2, 0)` yields `IsTypeCountEFX0 w`. -/
private theorem exists_ss012_scarce_three_group
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₂ : ℕ} (hM₂ : 2 ≤ M₂)
    (h0 : w 0 2 < w 0 1 ∧ w 0 1 < w 0 0)
    (h1 : w 1 2 < w 1 1 ∧ w 1 1 < w 1 0)
    (h2 : w 2 0 < w 2 2 ∧ w 2 2 < w 2 1)
    (h3 : w 3 1 < w 3 2 ∧ w 3 2 < w 3 0)
    (hα3_lt_am :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      w 3 0 * σ 3 < min (w 0 0 * σ 0) (w 1 0 * σ 1))
    (hβ2_ge :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      max (w 0 1 * σ 0) (w 1 1 * σ 1) ≤ w 2 1 * σ 2) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then 2 else M₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i : Fin 4, x i 0 ≤ 1) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  let am : ℤ := min (α 0) (α 1)
  change α 3 < am at hα3_lt_am
  change max (β 0) (β 1) ≤ β 2 at hβ2_ge
  have hD_lt_α3 : D < α 3 := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3.2 (hσ_pos 3)
  have hα2_lt_D : α 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2.1 (hσ_pos 2)
  have hD_lt_β2 : D < β 2 := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2.2 (hσ_pos 2)
  have hβ3_lt_D : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3.1 (hσ_pos 3)
  have hD_lt_am : D < am := lt_trans hD_lt_α3 hα3_lt_am
  have ham_le0 : am ≤ α 0 := min_le_left _ _
  have ham_le1 : am ≤ α 1 := min_le_right _ _
  have hβ0_le2 : β 0 ≤ β 2 := le_trans (le_max_left _ _) hβ2_ge
  have hβ1_le2 : β 1 ≤ β 2 := le_trans (le_max_right _ _) hβ2_ge
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = 0 ∨ i = 1 then (if k = 0 then 1 else 0)
    else if i = 2 then (if k = 1 then 2 else 0)
    else 0
  let P : Fin 4 → ℤ := fun i =>
    if i = 0 ∨ i = 1 then am else if i = 2 then 2 * β 2 else 0
  have hy_scaled : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i =
        if j = 0 ∨ j = 1 then α i else if j = 2 then 2 * β i else 0 := by
    intro i j
    fin_cases j <;> rw [typeVal_fin3] <;> dsimp [y, α, β] <;> ring
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i; rw [hy_scaled i i]; fin_cases i <;> simp [P] <;> linarith
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i := by
    intro i j; rw [hy_scaled i j, hy_scaled i i]
    fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
  rcases exists_explicit_walrasian_waterfill 1 (fun i => hpos i 2) y P M₂ hsurp hwal with
    ⟨c, hc_sum, hx_alloc, hc_water, _, _, hefx_mk⟩
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  refine ⟨x, ?_, hefx_mk ?_, fun i => by fin_cases i <;> simp [x, y]⟩
  · intro k
    have hk := hx_alloc k
    change ∑ i : Fin 4, x i k = (∑ i : Fin 4, y i k) + if k = 2 then M₂ else 0 at hk
    rw [hk]
    fin_cases k <;> rw [Fin.sum_univ_four] <;> simp [y]
  · intro i j k
    have hx_val : ∀ u l : Fin 4,
        typeVal (w u) (x l) = typeVal (w u) (y l) + (c l : ℤ) * w u 2 := by
      intro u l
      change typeVal (w u) (fun r => y l r + if r = 2 then c l else 0) = _
      rw [typeVal_add]; congr 1; unfold typeVal; simp
    constructor
    · intro hcj0 hyjk
      change typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)
      rw [hx_val i i]
      have hci_nn : (0 : ℤ) ≤ (c i : ℤ) * w i 2 :=
        mul_nonneg (Nat.cast_nonneg _) (hw_nn i 2)
      have hyi_nn : 0 ≤ typeVal (w i) (y i) := typeVal_nonneg (hw_nn i) (y i)
      fin_cases j <;> fin_cases k <;> dsimp only at hcj0 hyjk ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hcj0 hyjk ⊢
      · have h0_eq : typeVal (w i) (y 0) - w i 0 = 0 := by rw [typeVal_fin3]; simp [y]
        linarith
      · simp [y] at hyjk
      · simp [y] at hyjk
      · have h1_eq : typeVal (w i) (y 1) - w i 0 = 0 := by rw [typeVal_fin3]; simp [y]
        linarith
      · simp [y] at hyjk
      · simp [y] at hyjk
      · simp [y] at hyjk
      · have hy2_val : typeVal (w i) (y 2) - w i 1 = w i 1 := by
          rw [typeVal_fin3]; dsimp [y]; ring
        rw [hy2_val]
        fin_cases i <;> dsimp only at hci_nn ⊢ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci_nn ⊢
        · rw [typeVal_fin3]; simp [y]; linarith [h0.2]
        · rw [typeVal_fin3]; simp [y]; linarith [h1.2]
        · rw [typeVal_fin3]; simp [y]; linarith [hpos 2 1]
        · have hc3_pos : 1 ≤ c 3 := by
            by_contra hc30
            have hc3_eq : c 3 = 0 := by omega
            have hsum01 : 2 ≤ c 0 + c 1 := by
              have hs := hc_sum; rw [Fin.sum_univ_four] at hs; omega
            by_cases hc0 : 1 ≤ c 0
            · have hw0 := hc_water 3 0 hc0
              change P 0 + ((c 0 - 1 : ℕ) : ℤ) * D ≤ P 3 + (c 3 : ℤ) * D at hw0
              simp [P, hc3_eq] at hw0
              have hnn : (0 : ℤ) ≤ ((c 0 - 1 : ℕ) : ℤ) * D :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
              linarith
            · have hc1 : 1 ≤ c 1 := by omega
              have hw1 := hc_water 3 1 hc1
              change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P 3 + (c 3 : ℤ) * D at hw1
              simp [P, hc3_eq] at hw1
              have hnn : (0 : ℤ) ≤ ((c 1 - 1 : ℕ) : ℤ) * D :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
              linarith
          have hc3z : (1 : ℤ) ≤ (c 3 : ℤ) := by exact_mod_cast hc3_pos
          have hm3 : 1 * w 3 2 ≤ (c 3 : ℤ) * w 3 2 :=
            mul_le_mul_of_nonneg_right hc3z (hw_nn 3 2)
          rw [typeVal_fin3]; simp [y]; linarith [h3.1]
      · simp [y] at hyjk
      · simp [y] at hyjk
      · simp [y] at hyjk
      · simp [y] at hyjk
    · intro hcj hkb hyjk
      right; left
      change (typeVal (w i) (y j) - w i k) * σ i + D ≤
        P j + (typeVal (w i) (y i) * σ i - P i)
      have hsurp_i := hsurp i
      fin_cases j <;> fin_cases k <;> dsimp only at hkb hyjk ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
      · have hy0 : (typeVal (w i) (y 0) - w i 0) * σ i = 0 := by rw [typeVal_fin3]; dsimp [y]; ring
        rw [hy0]; have hP0 : P 0 = am := by simp [P]
        rw [hP0]; linarith
      · simp [y] at hyjk
      · exact False.elim (hkb rfl)
      · have hy1 : (typeVal (w i) (y 1) - w i 0) * σ i = 0 := by rw [typeVal_fin3]; dsimp [y]; ring
        rw [hy1]; have hP1 : P 1 = am := by simp [P]
        rw [hP1]; linarith
      · simp [y] at hyjk
      · exact False.elim (hkb rfl)
      · simp [y] at hyjk
      · have hy2 : (typeVal (w i) (y 2) - w i 1) * σ i = β i := by
          rw [typeVal_fin3]; dsimp [y, β]; ring
        rw [hy2]; have hP2 : P 2 = 2 * β 2 := by simp [P]
        rw [hP2]
        have hβi_le : β i ≤ β 2 := by
          fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
            linarith
        linarith
      · exact False.elim (hkb rfl)
      · simp [y] at hyjk
      · simp [y] at hyjk
      · exact False.elim (hkb rfl)

/-- Branch B (`ov1_unified`, sorted `β 1 ≤ β 0`) helper for `exists_scarce_three_group_canonical_sorted`:
when `0` has `β 1 ≤ β 0`, `β 2 ≤ β 0`, `α 3 < min (α 0) (α 1)`, `α 3 < (M₂ - M₂ / 2) * D`, and
`α 3 < min (α 0) (α 1) + min 0 (β 2 - β 1)`, explicit-price water-filling on
`(0 ↦ (1,1,0), 1 ↦ (1,0,0), 2 ↦ (0,1,0), 3 ↦ (0,0,0))` yields `IsTypeCountEFX0 w`. -/
private theorem exists_ov1_zero_hi_scarce_three_group
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    (M₂ : ℕ)
    (h1 : w 1 2 < w 1 1 ∧ w 1 1 < w 1 0)
    (h2 : w 2 0 < w 2 2 ∧ w 2 2 < w 2 1)
    (h3 : w 3 1 < w 3 2 ∧ w 3 2 < w 3 0)
    (hβ1_le0 :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      w 1 1 * σ 1 ≤ w 0 1 * σ 0)
    (hβ2_le0 :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      w 2 1 * σ 2 ≤ w 0 1 * σ 0)
    (hα3_lt_am :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      w 3 0 * σ 3 < min (w 0 0 * σ 0) (w 1 0 * σ 1))
    (hα3_lt_cM₂ :
      let D : ℤ := ∏ l : Fin 4, w l 2
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      w 3 0 * σ 3 < ((M₂ - M₂ / 2 : ℕ) : ℤ) * D)
    (hα3_lt_Plo :
      let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
      w 3 0 * σ 3 < min (w 0 0 * σ 0) (w 1 0 * σ 1) + min 0 (w 2 1 * σ 2 - w 1 1 * σ 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then 2 else M₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i : Fin 4, x i 0 ≤ 1) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  let am : ℤ := min (α 0) (α 1)
  let Plo : ℤ := am + min 0 (β 2 - β 1)
  change β 1 ≤ β 0 at hβ1_le0
  change β 2 ≤ β 0 at hβ2_le0
  change α 3 < am at hα3_lt_am
  change α 3 < ((M₂ - M₂ / 2 : ℕ) : ℤ) * D at hα3_lt_cM₂
  change α 3 < Plo at hα3_lt_Plo
  have hD_lt_α3 : D < α 3 := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3.2 (hσ_pos 3)
  have hα2_lt_D : α 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2.1 (hσ_pos 2)
  have hD_lt_β2 : D < β 2 := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2.2 (hσ_pos 2)
  have hβ3_lt_D : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3.1 (hσ_pos 3)
  have hD_lt_β1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1.1 (hσ_pos 1)
  have hβ1_lt_α1 : β 1 < α 1 := mul_lt_mul_of_pos_right h1.2 (hσ_pos 1)
  have hD_lt_am : D < am := lt_trans hD_lt_α3 hα3_lt_am
  have ham_le0 : am ≤ α 0 := min_le_left _ _
  have ham_le1 : am ≤ α 1 := min_le_right _ _
  have hPlo_le_am : Plo ≤ am := by dsimp [Plo]; linarith [min_le_left (0 : ℤ) (β 2 - β 1)]
  have hPlo_le_sub : Plo ≤ am + (β 2 - β 1) := by
    dsimp [Plo]; linarith [min_le_right (0 : ℤ) (β 2 - β 1)]
  have hPlo_ge_hi : am + (β 2 - β 0) ≤ Plo := by
    dsimp [Plo]
    rcases le_total (0 : ℤ) (β 2 - β 1) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = 0 then (if k = 0 ∨ k = 1 then 1 else 0)
    else if i = 1 then (if k = 0 then 1 else 0)
    else if i = 2 then (if k = 1 then 1 else 0)
    else 0
  let P : Fin 4 → ℤ := fun i =>
    if i = 0 then am + β 2 else if i = 1 then Plo else if i = 2 then β 2 else 0
  have hy_scaled : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i =
        if j = 0 then α i + β i else if j = 1 then α i else if j = 2 then β i else 0 := by
    intro i j; fin_cases j <;> rw [typeVal_fin3] <;> dsimp [y, α, β] <;> ring
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i; rw [hy_scaled i i]; fin_cases i <;> simp [P] <;> linarith
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i := by
    intro i j; rw [hy_scaled i j, hy_scaled i i]
    fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
  rcases exists_explicit_walrasian_waterfill 1 (fun i => hpos i 2) y P M₂ hsurp hwal with
    ⟨c, hc_sum, hx_alloc, hc_water, _, _, hefx_mk⟩
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 2 then c i else 0
  refine ⟨x, ?_, hefx_mk ?_, fun i => by fin_cases i <;> simp [x, y]⟩
  · intro k
    have hk := hx_alloc k
    change ∑ i : Fin 4, x i k = (∑ i : Fin 4, y i k) + if k = 2 then M₂ else 0 at hk
    rw [hk]
    fin_cases k <;> rw [Fin.sum_univ_four] <;> simp [y]
  · have hα3_le_c3D : c 0 = 0 → α 3 ≤ (c 3 : ℤ) * D := by
      intro hc00
      by_contra hlt; push Not at hlt
      have hc3_lt : c 3 < M₂ - M₂ / 2 := by
        have hm : (c 3 : ℤ) * D < ((M₂ - M₂ / 2 : ℕ) : ℤ) * D := lt_trans hlt hα3_lt_cM₂
        have hz : (c 3 : ℤ) < ((M₂ - M₂ / 2 : ℕ) : ℤ) :=
          lt_of_mul_lt_mul_right hm (le_of_lt hD_pos)
        exact_mod_cast hz
      have hc10 : c 1 = 0 := by
        by_contra hne
        have hw1 := hc_water 3 1 (by omega : 1 ≤ c 1)
        change P 1 + ((c 1 - 1 : ℕ) : ℤ) * D ≤ P 3 + (c 3 : ℤ) * D at hw1
        simp [P] at hw1
        have hnn : (0 : ℤ) ≤ ((c 1 - 1 : ℕ) : ℤ) * D :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
        linarith
      have hc23 : c 2 + c 3 = M₂ := by
        have hs := hc_sum; rw [Fin.sum_univ_four] at hs; omega
      have hc2_pos : 1 ≤ c 2 ∧ c 3 ≤ c 2 - 1 := by omega
      have hw2 := hc_water 3 2 hc2_pos.1
      change P 2 + ((c 2 - 1 : ℕ) : ℤ) * D ≤ P 3 + (c 3 : ℤ) * D at hw2
      simp [P] at hw2
      have hle_mul : (c 3 : ℤ) * D ≤ ((c 2 - 1 : ℕ) : ℤ) * D :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc2_pos.2) (le_of_lt hD_pos)
      linarith
    intro i j k
    have hx_val : ∀ u l : Fin 4,
        typeVal (w u) (x l) = typeVal (w u) (y l) + (c l : ℤ) * w u 2 := by
      intro u l
      change typeVal (w u) (fun r => y l r + if r = 2 then c l else 0) = _
      rw [typeVal_add]; congr 1; unfold typeVal; simp
    constructor
    · intro hcj0 hyjk
      change typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)
      rw [hx_val i i]
      have hci_nn : (0 : ℤ) ≤ (c i : ℤ) * w i 2 :=
        mul_nonneg (Nat.cast_nonneg _) (hw_nn i 2)
      have hyi_nn : 0 ≤ typeVal (w i) (y i) := typeVal_nonneg (hw_nn i) (y i)
      fin_cases j <;> fin_cases k <;> dsimp only at hcj0 hyjk ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hcj0 hyjk ⊢
      · -- `j = 0, k = 0` (`c 0 = 0`):
        have hw30_le : w 3 0 ≤ (c 3 : ℤ) * w 3 2 := by
          have hm : w 3 0 * σ 3 ≤ ((c 3 : ℤ) * w 3 2) * σ 3 := by
            rw [mul_assoc, hσD 3]; exact hα3_le_c3D hcj0
          exact le_of_mul_le_mul_right hm (hσ_pos 3)
        fin_cases i <;> dsimp only at hci_nn ⊢ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci_nn ⊢ <;>
          simp_rw [typeVal_fin3] <;> simp [y] <;>
          linarith [hpos 0 0, h1.2, h3.1, h3.2, hw30_le]
      · -- `j = 0, k = 1` (`c 0 = 0`):
        have hw30_le : w 3 0 ≤ (c 3 : ℤ) * w 3 2 := by
          have hm : w 3 0 * σ 3 ≤ ((c 3 : ℤ) * w 3 2) * σ 3 := by
            rw [mul_assoc, hσD 3]; exact hα3_le_c3D hcj0
          exact le_of_mul_le_mul_right hm (hσ_pos 3)
        fin_cases i <;> dsimp only at hci_nn ⊢ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci_nn ⊢ <;>
          simp_rw [typeVal_fin3] <;> simp [y] <;>
          linarith [hpos 0 1, h2.1, h2.2, hw30_le]
      · simp [y] at hyjk
      · have h1_eq : typeVal (w i) (y 1) - w i 0 = 0 := by rw [typeVal_fin3]; simp [y]
        linarith
      · simp [y] at hyjk
      · simp [y] at hyjk
      · simp [y] at hyjk
      · have h2_eq : typeVal (w i) (y 2) - w i 1 = 0 := by rw [typeVal_fin3]; simp [y]
        linarith
      · simp [y] at hyjk
      · simp [y] at hyjk
      · simp [y] at hyjk
      · simp [y] at hyjk
    · intro hcj hkb hyjk
      right; left
      change (typeVal (w i) (y j) - w i k) * σ i + D ≤
        P j + (typeVal (w i) (y i) * σ i - P i)
      have hsurp_i := hsurp i
      rw [hy_scaled i i] at hsurp_i ⊢
      fin_cases j <;> fin_cases k <;> dsimp only at hkb hyjk ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
      · have hy0 : (typeVal (w i) (y 0) - w i 0) * σ i = β i := by
          rw [typeVal_fin3]; dsimp [y, β]; ring
        rw [hy0]; have hP0 : P 0 = am + β 2 := by simp [P]
        rw [hP0]
        fin_cases i <;> dsimp only at hsurp_i ⊢ <;>
          simp only [P, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] at hsurp_i ⊢ <;>
          linarith
      · have hy01 : (typeVal (w i) (y 0) - w i 1) * σ i = α i := by
          rw [typeVal_fin3]; dsimp [y, α]; ring
        rw [hy01]; have hP0 : P 0 = am + β 2 := by simp [P]
        rw [hP0]
        fin_cases i <;> dsimp only at hsurp_i ⊢ <;>
          simp only [P, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] at hsurp_i ⊢ <;>
          linarith
      · exact False.elim (hkb rfl)
      · have hy1 : (typeVal (w i) (y 1) - w i 0) * σ i = 0 := by
          rw [typeVal_fin3]; dsimp [y]; ring
        rw [hy1]; have hP1 : P 1 = Plo := by simp [P]
        rw [hP1]; linarith
      · simp [y] at hyjk
      · exact False.elim (hkb rfl)
      · simp [y] at hyjk
      · have hy2 : (typeVal (w i) (y 2) - w i 1) * σ i = 0 := by
          rw [typeVal_fin3]; dsimp [y]; ring
        rw [hy2]; have hP2 : P 2 = β 2 := by simp [P]
        rw [hP2]; linarith
      · exact False.elim (hkb rfl)
      · simp [y] at hyjk
      · simp [y] at hyjk
      · exact False.elim (hkb rfl)

/-- Canonical sorted core of `exists_typeCount_efx0_two_zeros_scarce_three_group`:
agents `0, 1 ∈ N₀ ∩ A` satisfy `α 1 - β 1 ≤ α 0 - β 0`, agent `2 ∈ A \ N₀` satisfies
`w 2 0 < w 2 2 < w 2 1`, and agent `3 ∈ N₀ ∩ B` satisfies `w 3 1 < w 3 2 < w 3 0`. -/
private theorem exists_scarce_three_group_canonical_sorted
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₂ : ℕ} (hM₂ : 2 ≤ M₂)
    (h0 : w 0 2 < w 0 1 ∧ w 0 1 < w 0 0)
    (h1 : w 1 2 < w 1 1 ∧ w 1 1 < w 1 0)
    (h2 : w 2 0 < w 2 2 ∧ w 2 2 < w 2 1)
    (h3 : w 3 1 < w 3 2 ∧ w 3 2 < w 3 0)
    (hord01 :
      w 1 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) -
        w 1 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 2) ≤
      w 0 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2) -
        w 0 1 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 2)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then 2 else M₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i : Fin 4, x i 0 ≤ 1) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let m : Fin 3 → ℕ := fun k => if k = 0 then 2 else if k = 1 then 2 else M₂
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  change α 1 - β 1 ≤ α 0 - β 0 at hord01
  have hD_lt_β0 : D < β 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h0.1 (hσ_pos 0)
  have hβ0_lt_α0 : β 0 < α 0 := mul_lt_mul_of_pos_right h0.2 (hσ_pos 0)
  have hD_lt_β1 : D < β 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h1.1 (hσ_pos 1)
  have hβ1_lt_α1 : β 1 < α 1 := mul_lt_mul_of_pos_right h1.2 (hσ_pos 1)
  have hα2_lt_D : α 2 < D := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2.1 (hσ_pos 2)
  have hD_lt_β2 : D < β 2 := by rw [← hσD 2]; exact mul_lt_mul_of_pos_right h2.2 (hσ_pos 2)
  have hβ3_lt_D : β 3 < D := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3.1 (hσ_pos 3)
  have hD_lt_α3 : D < α 3 := by rw [← hσD 3]; exact mul_lt_mul_of_pos_right h3.2 (hσ_pos 3)
  have hα2_pos : 0 < α 2 := mul_pos (hpos 2 0) (hσ_pos 2)
  have hβ3_pos : 0 < β 3 := mul_pos (hpos 3 1) (hσ_pos 3)

  -- Step 1: Test `F = {0, 1}` frozen singletons with `2 ↦ (0, 1, M₂ / 2)` and `3 ↦ (0, 1, M₂ - M₂ / 2)`!
  let cM₂ : ℕ := M₂ - M₂ / 2
  let fM₂ : ℕ := M₂ / 2
  have hcM₂_pos : 1 ≤ cM₂ := by dsimp [cM₂]; omega
  have hfM₂_pos : 1 ≤ fM₂ := by dsimp [fM₂]; omega
  by_cases hfroz01 : ((cM₂ - 1 : ℕ) : ℤ) * D ≤ α 1 - β 1
  · let F : Finset (Fin 4) := {0, 1}
    have hF_card : F.card = 2 := by decide
    let u₂ : {i : Fin 4 // i ∉ F} := ⟨2, by decide⟩
    let u₃ : {i : Fin 4 // i ∉ F} := ⟨3, by decide⟩
    have hu_ne : u₂ ≠ u₃ := by decide
    have hcov_F : ∀ a : {i : Fin 4 // i ∉ F}, a = u₂ ∨ a = u₃ := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact False.elim (hi (by decide))
      · exact False.elim (hi (by decide))
      · exact Or.inl rfl
      · exact Or.inr rfl
    let b₂ : Fin 3 → ℕ := fun k => if k = 0 then 0 else if k = 1 then 2 - 2 / 2 else fM₂
    let b₃ : Fin 3 → ℕ := fun k => if k = 0 then 0 else if k = 1 then 2 / 2 else cM₂
    let xA : {i : Fin 4 // i ∉ F} → Fin 3 → ℕ := twoAgentPairAlloc u₂ b₂ b₃
    have hxA_efx : IsTypeCountEFX0 (fun a : {i : Fin 4 // i ∉ F} => w a.1) xA :=
      isTypeCountEFX0_two_agent_equitable_hetero (fun a k => hw_nn a.1 k) hu_ne hcov_F
        (le_of_lt h2.2) (le_of_lt h3.1) 2 M₂
    have hxA_alloc : IsTypeCountAlloc
        (fun k : Fin 3 => m k - if k = 0 then F.card else 0) xA := by
      have ha := isTypeCountAlloc_twoAgentPairAlloc hu_ne hcov_F
        (b₀ := b₂) (b₁ := b₃) (M₁ := 2) (M₂ := M₂)
        rfl rfl rfl (by dsimp [b₂, b₃, cM₂, fM₂]; omega)
      intro k; have hk := ha k; fin_cases k <;> simpa [m, hF_card] using hk
    refine ⟨extendWithFrozenSingletons F 0 xA,
      isTypeCountAlloc_extendWithFrozenSingletons (by simp [hF_card]) hxA_alloc,
      isTypeCountEFX0_extendWithFrozenSingletons hw_nn hxA_efx ?_,
      fun i => by
        dsimp [extendWithFrozenSingletons, xA, twoAgentPairAlloc, b₂, b₃]
        split_ifs <;> simp⟩
    intro s hsF a k hxk
    have hs01 : s = 0 ∨ s = 1 := by simpa [F] using hsF
    have hdiff_s : ((cM₂ - 1 : ℕ) : ℤ) * D ≤ α s - β s := by
      rcases hs01 with rfl | rfl <;> linarith
    have hf_le_c : (fM₂ : ℤ) ≤ (cM₂ : ℤ) := by dsimp [fM₂, cM₂]; omega
    have hc_sub1 : ((cM₂ - 1 : ℕ) : ℤ) = (cM₂ : ℤ) - 1 := by omega
    have hf_le_cm1_add1 : (fM₂ : ℤ) - 1 ≤ ((cM₂ - 1 : ℕ) : ℤ) := by omega
    have hws21 : D < β s := by rcases hs01 with rfl | rfl <;> assumption
    suffices hmul : (typeVal (w s) (xA a) - w s k) * σ s ≤ w s 0 * σ s from
      le_of_mul_le_mul_right hmul (hσ_pos s)
    rcases hcov_F a with rfl | rfl
    · have hx2 : xA u₂ = b₂ := by simp [xA, twoAgentPairAlloc]
      rw [hx2] at hxk ⊢
      have hv : typeVal (w s) b₂ * σ s = β s + (fM₂ : ℤ) * D := by
        rw [typeVal_fin3]; dsimp [b₂]; ring_nf
        simp only [β]; rw [mul_assoc (fM₂ : ℤ), hσD s]; ring
      fin_cases k <;> dsimp only at hxk ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
      · simp [b₂] at hxk
      · rw [sub_mul, hv]
        have hm : (fM₂ : ℤ) * D ≤ ((cM₂ - 1 : ℕ) : ℤ) * D + D := by
          have : (fM₂ : ℤ) ≤ ((cM₂ - 1 : ℕ) : ℤ) + 1 := by omega
          nlinarith
        change β s + (fM₂ : ℤ) * D - β s ≤ α s
        linarith
      · rw [sub_mul, hv, hσD s]
        have hm : ((fM₂ : ℤ) - 1) * D ≤ ((cM₂ - 1 : ℕ) : ℤ) * D :=
          mul_le_mul_of_nonneg_right hf_le_cm1_add1 (le_of_lt hD_pos)
        linarith
    · have hx3 : xA u₃ = b₃ := by simp [xA, twoAgentPairAlloc, hu_ne.symm]
      rw [hx3] at hxk ⊢
      have hv : typeVal (w s) b₃ * σ s = β s + (cM₂ : ℤ) * D := by
        rw [typeVal_fin3]; dsimp [b₃]; ring_nf
        simp only [β]; rw [mul_assoc (cM₂ : ℤ), hσD s]; ring
      fin_cases k <;> dsimp only at hxk ⊢ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
      · simp [b₃] at hxk
      · rw [sub_mul, hv]
        have hm : (cM₂ : ℤ) * D = ((cM₂ - 1 : ℕ) : ℤ) * D + D := by
          rw [hc_sub1]; ring
        change β s + (cM₂ : ℤ) * D - β s ≤ α s
        linarith
      · rw [sub_mul, hv, hσD s]
        have hm : ((cM₂ - 1 : ℕ) : ℤ) * D = (cM₂ : ℤ) * D - D := by
          rw [hc_sub1]; ring
        linarith

  -- Step 1 failed: `α 1 - β 1 < (cM₂ - 1) * D`, so `(α 1 - β 1) + D < cM₂ * D`!
  push Not at hfroz01
  have hcM₂_sub_mul : ((cM₂ - 1 : ℕ) : ℤ) * D + D = (cM₂ : ℤ) * D := by
    have : ((cM₂ - 1 : ℕ) : ℤ) = (cM₂ : ℤ) - 1 := by omega
    rw [this]; ring
  have hdiff1_lt_cM₂ : (α 1 - β 1) + D < (cM₂ : ℤ) * D := by linarith

  -- Step 2: Test `DisjointWalrasian` on `S₀ = {0, 3}`, `S₁ = {1, 2}`!
  by_cases hdisj03 : α 1 - β 1 ≤ α 3 - β 3 ∧ (α 1 - β 1) + D ≤ α 3
  · let S₀ : Finset (Fin 4) := {0, 3}
    let S₁ : Finset (Fin 4) := {1, 2}
    have hcard₀ : S₀.card = m 0 := rfl
    have hcard₁ : S₁.card = m 1 := rfl
    have hdisj : Disjoint S₀ S₁ := by decide
    let A₀ : ℤ := min (α 0) (α 3)
    let B₁ : ℤ := min (β 1) (β 2)
    let U : ℤ := min (α 0 - β 0) (α 3 - β 3)
    let L : ℤ := α 1 - β 1
    let p₀ : ℤ := min A₀ (B₁ + U)
    let p₁ : ℤ := min B₁ (A₀ - L)
    have hA₀_ge_L_D : L + D ≤ A₀ := by
      dsimp [A₀, L]
      exact le_min (by linarith) hdisj03.2
    have hD_le_p₀ : D ≤ p₀ := by
      dsimp [p₀, A₀, B₁, U]
      refine le_min (le_min (by linarith) (by linarith)) ?_
      have hB : D ≤ min (β 1) (β 2) := le_min (by linarith) (by linarith)
      have hU : 0 ≤ min (α 0 - β 0) (α 3 - β 3) := le_min (by linarith) (by linarith)
      linarith
    have hD_le_p₁ : D ≤ p₁ := by
      dsimp [p₁, B₁]
      exact le_min (le_min (by linarith) (by linarith)) (by linarith)
    have hLU : L ≤ U := by
      dsimp [L, U]; exact le_min hord01 hdisj03.1
    refine exists_typeCount_efx0_disjoint_walrasian hw_nn (fun i => hpos i 2) m
      hcard₀ hcard₁ hdisj (fun _ => hD_le_p₀) (fun _ => hD_le_p₁) ?_ ?_
    · intro i
      change (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0) ≤
        (if i ∈ S₀ then α i else if i ∈ S₁ then β i else 0)
      have hp₀A : p₀ ≤ min (α 0) (α 3) := min_le_left _ _
      have hp₁B : p₁ ≤ min (β 1) (β 2) := min_le_left _ _
      have ha0 : min (α 0) (α 3) ≤ α 0 := min_le_left _ _
      have ha3 : min (α 0) (α 3) ≤ α 3 := min_le_right _ _
      have hb1 : min (β 1) (β 2) ≤ β 1 := min_le_left _ _
      have hb2 : min (β 1) (β 2) ≤ β 2 := min_le_right _ _
      fin_cases i <;> simp only [S₀, S₁, Finset.mem_insert, Finset.mem_singleton,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, or_self, or_false,
        false_or, ↓reduceIte] <;> linarith
    · intro i j
      change (if j ∈ S₀ then α i else if j ∈ S₁ then β i else 0) -
          (if j ∈ S₀ then p₀ else if j ∈ S₁ then p₁ else 0) ≤
        (if i ∈ S₀ then α i else if i ∈ S₁ then β i else 0) -
          (if i ∈ S₀ then p₀ else if i ∈ S₁ then p₁ else 0)
      have hp₀_1 : p₀ ≤ min (α 0) (α 3) := min_le_left _ _
      have hp₀_2 : p₀ ≤ min (β 1) (β 2) + min (α 0 - β 0) (α 3 - β 3) := min_le_right _ _
      have hp₁_1 : p₁ ≤ min (β 1) (β 2) := min_le_left _ _
      have hp₁_2 : p₁ ≤ min (α 0) (α 3) - (α 1 - β 1) := min_le_right _ _
      have ha0 : min (α 0) (α 3) ≤ α 0 := min_le_left _ _
      have ha3 : min (α 0) (α 3) ≤ α 3 := min_le_right _ _
      have hb1 : min (β 1) (β 2) ≤ β 1 := min_le_left _ _
      have hb2 : min (β 1) (β 2) ≤ β 2 := min_le_right _ _
      have hu0 : min (α 0 - β 0) (α 3 - β 3) ≤ α 0 - β 0 := min_le_left _ _
      have hu3 : min (α 0 - β 0) (α 3 - β 3) ≤ α 3 - β 3 := min_le_right _ _
      have hp₀_sub_p₁ : p₀ - p₁ ≤ U := by
        dsimp [p₀, p₁]
        rcases le_total B₁ (A₀ - L) with hB | hA
        · rw [min_eq_left hB]; linarith [min_le_right A₀ (B₁ + U)]
        · rw [min_eq_right hA]; linarith [min_le_left A₀ (B₁ + U), hLU]
      have hp₁_sub_p₀ : L ≤ p₀ - p₁ := by
        dsimp [p₀, p₁]
        rcases le_total A₀ (B₁ + U) with hA | hB
        · rw [min_eq_left hA]; linarith [min_le_right B₁ (A₀ - L)]
        · rw [min_eq_right hB]; linarith [min_le_left B₁ (A₀ - L), hLU]
      fin_cases i <;> fin_cases j <;>
        simp only [S₀, S₁, Finset.mem_insert, Finset.mem_singleton,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, or_self, or_false,
          false_or, ↓reduceIte] <;>
        dsimp [U, L] at hp₀_sub_p₁ hp₁_sub_p₀ <;> linarith

  -- Step 2 failed: deduce `α 3 < (α 1 - β 1) + D`, `α 3 < min (α 0) (α 1)`, and `α 3 < cM₂ * D`!
  have hα3_lt_bound : α 3 < (α 1 - β 1) + D := by
    by_cases h1 : α 1 - β 1 ≤ α 3 - β 3
    · have h2 : ¬((α 1 - β 1) + D ≤ α 3) := fun h => hdisj03 ⟨h1, h⟩
      linarith
    · linarith
  let am : ℤ := min (α 0) (α 1)
  have hα3_lt_α1 : α 3 < α 1 := by linarith
  have hα3_lt_α0 : α 3 < α 0 := by linarith
  have hα3_lt_am : α 3 < am := lt_min hα3_lt_α0 hα3_lt_α1
  have hD_lt_am : D < am := by linarith
  have ham_le0 : am ≤ α 0 := min_le_left _ _
  have ham_le1 : am ≤ α 1 := min_le_right _ _
  have hα3_lt_cM₂ : α 3 < (cM₂ : ℤ) * D := lt_trans hα3_lt_bound hdiff1_lt_cM₂

  -- Step 3: Split on `max (β 0) (β 1) ≤ β 2` vs `β 2 < max (β 0) (β 1)`!
  by_cases hβ2_ge : max (β 0) (β 1) ≤ β 2
  · exact exists_ss012_scarce_three_group hpos hM₂ h0 h1 h2 h3 hα3_lt_am hβ2_ge
  · push Not at hβ2_ge
    by_cases hβ10 : β 1 ≤ β 0
    · have hβ20 : β 2 ≤ β 0 := by
        have : max (β 0) (β 1) = β 0 := max_eq_left hβ10
        linarith
      have hPlo : α 3 < am + min 0 (β 2 - β 1) := by
        rcases le_total 0 (β 2 - β 1) with h0le | hle0
        · rw [min_eq_left h0le]; linarith
        · rw [min_eq_right hle0]
          have hα1_le0 : α 1 ≤ α 0 := by linarith
          have ham_eq : am = α 1 := min_eq_right hα1_le0
          linarith
      exact exists_ov1_zero_hi_scarce_three_group hpos M₂ h1 h2 h3 hβ10 hβ20
        hα3_lt_am hα3_lt_cM₂ hPlo
    · -- `β 0 < β 1`: swap agents `0` and `1` and apply `exists_ov1_zero_hi_scarce_three_group`!
      push Not at hβ10
      have hβ21 : β 2 ≤ β 1 := by
        have : max (β 0) (β 1) = β 1 := max_eq_right (le_of_lt hβ10)
        linarith
      have hPlo' : α 3 < am + min 0 (β 2 - β 0) := by
        rcases le_total 0 (β 2 - β 0) with h0le | hle0
        · rw [min_eq_left h0le]; linarith
        · rw [min_eq_right hle0]
          rcases le_total (α 0) (α 1) with h01 | h10
          · have ham_eq : am = α 0 := min_eq_left h01
            linarith
          · have ham_eq : am = α 1 := min_eq_right h10
            linarith
      let π : Equiv.Perm (Fin 4) := Equiv.swap 0 1
      let w' : Fin 4 → Fin 3 → ℤ := fun i => w (π i)
      have hpos' : IsPosTypeProfile w' := fun i k => hpos (π i) k
      let σ' : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w' l 2
      have hD_eq : (∏ l : Fin 4, w' l 2) = D :=
        Equiv.Perm.prod_comp π Finset.univ (fun l => w l 2) (by simp)
      have hσ_eq : ∀ i : Fin 4, σ' i = σ (π i) := by
        intro i
        have h1_eq : w' i 2 * σ' i = ∏ l : Fin 4, w' l 2 :=
          Finset.mul_prod_erase Finset.univ (fun l => w' l 2) (Finset.mem_univ i)
        have h2_eq : w (π i) 2 * σ (π i) = D := hσD (π i)
        exact mul_left_cancel₀ (ne_of_gt (hpos (π i) 2)) (by dsimp [w'] at h1_eq; linarith)
      have h1' : w' 1 2 < w' 1 1 ∧ w' 1 1 < w' 1 0 := by simpa [w', π] using h0
      have hp0 : π 0 = 1 := by decide
      have hp1 : π 1 = 0 := by decide
      have hp2 : π 2 = 2 := by decide
      have hp3 : π 3 = 3 := by decide
      have h2' : w' 2 0 < w' 2 2 ∧ w' 2 2 < w' 2 1 := by dsimp [w']; rw [hp2]; exact h2
      have h3' : w' 3 1 < w' 3 2 ∧ w' 3 2 < w' 3 0 := by dsimp [w']; rw [hp3]; exact h3
      have ham_eq' : min (w' 0 0 * σ' 0) (w' 1 0 * σ' 1) = am := by
        rw [hσ_eq 0, hσ_eq 1]; dsimp [w', am, α]; rw [hp0, hp1, min_comm]
      rcases exists_ov1_zero_hi_scarce_three_group hpos' M₂ h1' h2' h3'
        (by change w' 1 1 * σ' 1 ≤ w' 0 1 * σ' 0; rw [hσ_eq 0, hσ_eq 1]; dsimp [w']; rw [hp0, hp1]; exact le_of_lt hβ10)
        (by change w' 2 1 * σ' 2 ≤ w' 0 1 * σ' 0; rw [hσ_eq 0, hσ_eq 2]; dsimp [w']; rw [hp0, hp2]; exact hβ21)
        (by change w' 3 0 * σ' 3 < min (w' 0 0 * σ' 0) (w' 1 0 * σ' 1); rw [ham_eq', hσ_eq 3]; dsimp [w']; rw [hp3]; exact hα3_lt_am)
        (by change w' 3 0 * σ' 3 < ((M₂ - M₂ / 2 : ℕ) : ℤ) * ∏ l : Fin 4, w' l 2; rw [hD_eq, hσ_eq 3]; dsimp [w']; rw [hp3]; exact hα3_lt_cM₂)
        (by change w' 3 0 * σ' 3 < min (w' 0 0 * σ' 0) (w' 1 0 * σ' 1) + min 0 (w' 2 1 * σ' 2 - w' 1 1 * σ' 1);
            rw [ham_eq', hσ_eq 1, hσ_eq 2, hσ_eq 3]; dsimp [w']; rw [hp1, hp2, hp3]; exact hPlo')
        with ⟨x', hx'_alloc, hx'_efx, hx'_le1⟩
      refine ⟨fun i => x' (π.symm i), ?_, ?_, fun i => hx'_le1 (π.symm i)⟩
      · intro k
        rw [Equiv.Perm.sum_comp π.symm Finset.univ (fun l => x' l k) (by simp)]
        exact hx'_alloc k
      · intro i j k hxk
        have h := hx'_efx (π.symm i) (π.symm j) k hxk
        simpa [w'] using h
/-- Unsorted canonical wrapper: swaps `0` and `1` if `α 0 - β 0 < α 1 - β 1`. -/
private theorem exists_scarce_three_group_canonical
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₂ : ℕ} (hM₂ : 2 ≤ M₂)
    (h0 : w 0 2 < w 0 1 ∧ w 0 1 < w 0 0)
    (h1 : w 1 2 < w 1 1 ∧ w 1 1 < w 1 0)
    (h2 : w 2 0 < w 2 2 ∧ w 2 2 < w 2 1)
    (h3 : w 3 1 < w 3 2 ∧ w 3 2 < w 3 0) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then 2 else M₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i : Fin 4, x i 0 ≤ 1) := by
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  by_cases hord : w 1 0 * σ 1 - w 1 1 * σ 1 ≤ w 0 0 * σ 0 - w 0 1 * σ 0
  · exact exists_scarce_three_group_canonical_sorted hpos hM₂ h0 h1 h2 h3 hord
  · push Not at hord
    let π : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let w' : Fin 4 → Fin 3 → ℤ := fun i => w (π i)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos (π i) k
    let σ' : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w' l 2
    have hσ_eq : ∀ i : Fin 4, σ' i = σ (π i) := by
      intro i
      have hD_eq : (∏ l : Fin 4, w' l 2) = ∏ l : Fin 4, w l 2 :=
        Equiv.Perm.prod_comp π Finset.univ (fun l => w l 2) (by simp)
      have h1_eq : w' i 2 * σ' i = ∏ l : Fin 4, w' l 2 :=
        Finset.mul_prod_erase Finset.univ (fun l => w' l 2) (Finset.mem_univ i)
      have h2_eq : w (π i) 2 * σ (π i) = ∏ l : Fin 4, w l 2 :=
        Finset.mul_prod_erase Finset.univ (fun l => w l 2) (Finset.mem_univ (π i))
      exact mul_left_cancel₀ (ne_of_gt (hpos (π i) 2)) (by dsimp [w'] at h1_eq; linarith)
    have h0' : w' 0 2 < w' 0 1 ∧ w' 0 1 < w' 0 0 := by simpa [w', π] using h1
    have h1' : w' 1 2 < w' 1 1 ∧ w' 1 1 < w' 1 0 := by simpa [w', π] using h0
    have h2' : w' 2 0 < w' 2 2 ∧ w' 2 2 < w' 2 1 := by
      have hp2 : π 2 = 2 := by decide
      simpa [w', hp2] using h2
    have h3' : w' 3 1 < w' 3 2 ∧ w' 3 2 < w' 3 0 := by
      have hp3 : π 3 = 3 := by decide
      simpa [w', hp3] using h3
    have hord' : w' 1 0 * σ' 1 - w' 1 1 * σ' 1 ≤ w' 0 0 * σ' 0 - w' 0 1 * σ' 0 := by
      rw [hσ_eq 0, hσ_eq 1]
      have hp0 : π 0 = 1 := by decide
      have hp1 : π 1 = 0 := by decide
      dsimp [w']
      rw [hp0, hp1]
      linarith
    rcases exists_scarce_three_group_canonical_sorted hpos' hM₂ h0' h1' h2' h3' hord' with
      ⟨x', hx'_alloc, hx'_efx, hx'_le1⟩
    refine ⟨fun i => x' (π.symm i), ?_, ?_, fun i => hx'_le1 (π.symm i)⟩
    · intro k
      rw [Equiv.Perm.sum_comp π.symm Finset.univ (fun l => x' l k) (by simp)]
      exact hx'_alloc k
    · intro i j k hxk
      have h := hx'_efx (π.symm i) (π.symm j) k hxk
      simpa [w'] using h

/-- **Unconditional `m = (2, 2, M₂)` / `(2, M₁, 2)` Scarce Three-Group Complete `EFX₀` Theorem**:
Whenever `m 0 = 2`, `3 ≤ |N₀|`, `max_worst ≤ 2`, and either `|A| = 3 ∧ m 1 = 2 ∧ 2 ≤ m 2` or
`|B| = 3 ∧ m 2 = 2 ∧ 2 ≤ m 1`, a complete `IsTypeCountEFX0 w` allocation `x` with
`∀ i : Fin 4, x i 0 ≤ 1` exists unconditionally. -/
theorem exists_typeCount_efx0_two_zeros_scarce_three_group
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 2)
    (hN₀_ge3 : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hcase :
      ((Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card = 3 ∧ m 1 = 2 ∧ 2 ≤ m 2) ∨
      ((Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card = 3 ∧ m 2 = 2 ∧ 2 ≤ m 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x ∧ (∀ i : Fin 4, x i 0 ≤ 1) := by
  -- Helper for the oriented `|A| = 3 ∧ m 1 = 2 ∧ 2 ≤ m 2` case:
  have horiented : ∀ (w₀ : Fin 4 → Fin 3 → ℤ) (m₀ : Fin 3 → ℕ),
      IsPosTypeProfile w₀ → IsStrictTypeOrder w₀ →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w₀ i c ≤ w₀ i k)).card ≤ 2) →
      m₀ 0 = 2 →
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)).card →
      (Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)).card = 3 →
      m₀ 1 = 2 → 2 ≤ m₀ 2 →
      ∃ x : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc m₀ x ∧ IsTypeCountEFX0 w₀ x ∧ (∀ i : Fin 4, x i 0 ≤ 1) := by
    intro w₀ m₀ hpos₀ hstrict₀ hmw₀ hm₀0 hN₀0 hA3 hm₀1 hm₀2
    have hdich := two_zeros_profile_dichotomy hstrict₀ hmw₀ hN₀0
    let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)
    let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)
    let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)
    change A.card = 3 at hA3
    have hB1 : B.card = 1 := by have hsum : A.card + B.card = 4 := hdich.1; omega
    rcases hdich.2.2.2.2.2.2.2.2 hA3 with ⟨hB_sub, hNA_card, hA_notN⟩
    rcases Finset.card_eq_two.mp hNA_card with ⟨a₀, a₁, ha₀₁, hNA_eq⟩
    rcases Finset.card_eq_one.mp hB1 with ⟨b₃, hB_eq⟩
    have hA_sdiff_card : (A \ (N₀ ∩ A)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hNA_card, hA3]
    rcases Finset.card_eq_one.mp hA_sdiff_card with ⟨a₂, ha₂_eq⟩
    have ha₀_NA : a₀ ∈ N₀ ∩ A := by rw [hNA_eq]; simp
    have ha₁_NA : a₁ ∈ N₀ ∩ A := by rw [hNA_eq]; simp
    have ha₂_sd : a₂ ∈ A \ (N₀ ∩ A) := by rw [ha₂_eq]; simp
    have hb₃_B : b₃ ∈ B := by rw [hB_eq]; simp
    have hb₃_N₀ : b₃ ∈ N₀ := hB_sub hb₃_B
    have ha₂_A : a₂ ∈ A := (Finset.mem_sdiff.mp ha₂_sd).1
    have ha₂_notN : a₂ ∉ N₀ := fun hn =>
      (Finset.mem_sdiff.mp ha₂_sd).2 (Finset.mem_inter.mpr ⟨hn, ha₂_A⟩)
    have ha₀_N : a₀ ∈ N₀ := (Finset.mem_inter.mp ha₀_NA).1
    have ha₀_A : a₀ ∈ A := (Finset.mem_inter.mp ha₀_NA).2
    have ha₁_N : a₁ ∈ N₀ := (Finset.mem_inter.mp ha₁_NA).1
    have ha₁_A : a₁ ∈ A := (Finset.mem_inter.mp ha₁_NA).2
    have ha₀₂ : a₀ ≠ a₂ := fun h => ha₂_notN (h ▸ ha₀_N)
    have ha₁₂ : a₁ ≠ a₂ := fun h => ha₂_notN (h ▸ ha₁_N)
    have ha₀₃ : a₀ ≠ b₃ := fun h => Finset.disjoint_left.mp hdich.2.1 (h ▸ ha₀_A) hb₃_B
    have ha₁₃ : a₁ ≠ b₃ := fun h => Finset.disjoint_left.mp hdich.2.1 (h ▸ ha₁_A) hb₃_B
    have ha₂₃ : a₂ ≠ b₃ := fun h => Finset.disjoint_left.mp hdich.2.1 (h ▸ ha₂_A) hb₃_B
    let f : Fin 4 → Fin 4 := fun i =>
      if i = 0 then a₀ else if i = 1 then a₁ else if i = 2 then a₂ else b₃
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
        first | rfl | exact False.elim (ha₀₁ hij) | exact False.elim (ha₀₁ hij.symm) |
          exact False.elim (ha₀₂ hij) | exact False.elim (ha₀₂ hij.symm) |
          exact False.elim (ha₀₃ hij) | exact False.elim (ha₀₃ hij.symm) |
          exact False.elim (ha₁₂ hij) | exact False.elim (ha₁₂ hij.symm) |
          exact False.elim (ha₁₃ hij) | exact False.elim (ha₁₃ hij.symm) |
          exact False.elim (ha₂₃ hij) | exact False.elim (ha₂₃ hij.symm)
    let e : Fin 4 ≃ Fin 4 :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
    have he0 : e 0 = a₀ := rfl
    have he1 : e 1 = a₁ := rfl
    have he2 : e 2 = a₂ := rfl
    have he3 : e 3 = b₃ := rfl
    let w' : Fin 4 → Fin 3 → ℤ := fun i => w₀ (e i)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos₀ (e i) k
    have hc0 : w' 0 2 < w' 0 1 ∧ w' 0 1 < w' 0 0 :=
      ⟨(Finset.mem_filter.mp ha₀_A).2, (Finset.mem_filter.mp ha₀_N).2.1⟩
    have hc1 : w' 1 2 < w' 1 1 ∧ w' 1 1 < w' 1 0 :=
      ⟨(Finset.mem_filter.mp ha₁_A).2, (Finset.mem_filter.mp ha₁_N).2.1⟩
    have hc2 : w' 2 0 < w' 2 2 ∧ w' 2 2 < w' 2 1 := hA_notN a₂ ha₂_A ha₂_notN
    have hc3 : w' 3 1 < w' 3 2 ∧ w' 3 2 < w' 3 0 :=
      ⟨(Finset.mem_filter.mp hb₃_B).2, (Finset.mem_filter.mp hb₃_N₀).2.2⟩
    rcases exists_scarce_three_group_canonical hpos' hm₀2 hc0 hc1 hc2 hc3 with
      ⟨x', hx'_alloc, hx'_efx, hx'_le1⟩
    refine ⟨fun i => x' (e.symm i), ?_, ?_, fun i => hx'_le1 (e.symm i)⟩
    · intro k
      rw [Equiv.sum_comp e.symm (fun l => x' l k)]
      have hk := hx'_alloc k
      fin_cases k <;> simpa [hm₀0, hm₀1] using hk
    · intro i j k hxk
      have h := hx'_efx (e.symm i) (e.symm j) k hxk
      have hei : w' (e.symm i) = w₀ i := by dsimp [w']; rw [Equiv.apply_symm_apply]
      rwa [hei] at h
  rcases hcase with ⟨hA3, hm1, hm2⟩ | ⟨hB3, hm2, hm1⟩
  · exact horiented w m hpos hstrict hmw hm0 hN₀_ge3 hA3 hm1 hm2
  · -- Symmetric `|B| = 3 ∧ m 2 = 2 ∧ 2 ≤ m 1` via `1 ↔ 2` type swap!
    let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
    let e_sw : Fin 3 ≃ Fin 3 := ⟨sw, sw, hsw_inv, hsw_inv⟩
    let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
    let m' : Fin 3 → ℕ := fun k => m (sw k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
    have hstrict' : IsStrictTypeOrder w' := fun i k₁ k₂ hne =>
      hstrict i (fun hEq => hne (by rw [← hsw_inv k₁, hEq, hsw_inv]))
    have hmw' : ∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)).card ≤ 2 := by
      intro c
      have hEq : (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)) =
          Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i (sw c) ≤ w i k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w']
        exact ⟨fun h k => by simpa [hsw_inv k] using h (sw k), fun h k => h (sw k)⟩
      rw [hEq]; exact hmw (sw c)
    have hN₀' : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card := by
      have hEq : (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
          Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0) := by
        ext i; simp [w', sw, and_comm]
      rw [hEq]; exact hN₀_ge3
    have hA3' : (Finset.univ.filter (fun i : Fin 4 => w' i 2 < w' i 1)).card = 3 := by
      simpa [w', sw] using hB3
    rcases horiented w' m' hpos' hstrict' hmw' (by simpa [m', sw] using hm0)
      hN₀' hA3' (by simpa [m', sw] using hm2) (by simpa [m', sw] using hm1) with
      ⟨x', hx'_alloc, hx'_efx, hx'_le1⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k => x' i (sw k)
    have hx_val : ∀ i j : Fin 4, typeVal (w i) (x j) = typeVal (w' i) (x' j) := by
      intro i j; rw [typeVal_fin3, typeVal_fin3]; simp [w', x, sw]; ring
    refine ⟨x, ?_, ?_, fun i => by simpa [x, sw] using hx'_le1 i⟩
    · intro k; have hk := hx'_alloc (sw k); fin_cases k <;> simpa [x, m', sw] using hk
    · intro i j k hxk
      rw [hx_val i j, hx_val i i]
      simpa [w', hsw_inv k] using hx'_efx i j (sw k) hxk

/-- **Post-Peeling `m₀ = 2` Reduction to Unfreezable Pure-Axis-Catching Low-Surplus**:
Reduces arbitrary `m 0 = 2` four-agent three-type complete `EFX₀` existence to unfreezable base
instances `(2, M₁, M₂)` with `|A| ≤ M₁`, `|B| ≤ M₂`, `2 ≤ M₁`, `2 ≤ M₂`, at least one agent whose
pure axis catches up (`∃ i, w i 0 ≤ M₁ * w i 1 ∨ w i 0 ≤ M₂ * w i 2`), and a low-surplus agent
`zStar ∈ N₀` satisfying
`((M₁ - |A| : ℕ) : ℤ) * w zStar 1 + ((M₂ - |B| : ℕ) : ℤ) * w zStar 2 + max (w zStar 1) (w zStar 2) < 2 * w zStar 0`. -/
theorem two_zeros_reduces_to_low_surplus
    (hlow_solver : ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      3 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ M₁ →
      (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card ≤ M₂ →
      2 ≤ M₁ → 2 ≤ M₂ →
      (∀ S : Finset (Fin 4), S.card = 2 →
        ∃ s ∈ S, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2) →
      (∃ i : Fin 4, w i 0 ≤ (M₁ : ℤ) * w i 1 ∨ w i 0 ≤ (M₂ : ℤ) * w i 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
        ((M₁ - (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card : ℕ) : ℤ) * w zStar 1 +
        ((M₂ - (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card : ℕ) : ℤ) * w zStar 2 +
          max (w zStar 1) (w zStar 2) < 2 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y ∧
        (∀ i : Fin 4, y i 0 ≤ 1))
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 2)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  have hN₀_ge3 : 3 ≤ N₀.card := by change m 0 < N₀.card at hm0_lt; omega
  have hdich := two_zeros_profile_dichotomy hstrict hmw hN₀_ge3
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
  have hAB_sum : A.card + B.card = 4 := hdich.1
  have hAB_cases :
      (A.card = 2 ∧ B.card = 2) ∨ (A.card = 3 ∧ B.card = 1) ∨ (A.card = 1 ∧ B.card = 3) :=
    hdich.2.2.2.2.2.2.2.1
  have hA_pos : 1 ≤ A.card := by omega
  have hB_pos : 1 ≤ B.card := by omega
  let f : Fin 4 → Fin 3 := fun i => if w i 2 < w i 1 then 1 else 2
  let S12 : Set (Fin 3) := {k : Fin 3 | k = 1 ∨ k = 2}
  have hfS : ∀ j : Fin 4, f j ∈ S12 := by intro j; dsimp [f, S12]; split_ifs <;> simp
  have hfavS : ∀ i : Fin 4, ∀ k ∈ S12, w i k ≤ w i (f i) := by
    intro i k hk; dsimp [f]
    rcases hk with rfl | rfl
    · split_ifs with h <;> [exact le_refl _; exact le_of_not_gt h]
    · split_ifs with h <;> [exact le_of_lt h; exact le_refl _]
  have hf_max : ∀ i : Fin 4, w i (f i) = max (w i 1) (w i 2) := by
    intro i; dsimp [f]; split_ifs with h
    · exact (max_eq_left (le_of_lt h)).symm
    · exact (max_eq_right (le_of_not_gt h)).symm
  have hf0_card : (Finset.univ.filter (fun i : Fin 4 => f i = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; dsimp [f]; split_ifs <;> decide
  have hf_card1 : (Finset.univ.filter (fun i : Fin 4 => f i = 1)).card = A.card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, A]
    by_cases h : w i 2 < w i 1 <;> simp [h]
  have hf_card2 : (Finset.univ.filter (fun i : Fin 4 => f i = 2)).card = B.card := by
    congr 1; ext i
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, B]
    by_cases h : w i 2 < w i 1
    · simp [h, not_lt_of_gt h]
    · simp [h, lt_of_le_of_ne (le_of_not_gt h) hne]

  -- Remainder solver whenever `M₁ < A.card ∨ M₂ < B.card`:
  have hsolve_rem : ∀ M₁ M₂ : ℕ, (M₁ < A.card ∨ M₂ < B.card) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y ∧
        (∀ i : Fin 4, y i 0 ≤ 1) := by
    intro M₁ M₂ hrem
    let mR : Fin 3 → ℕ := fun k => if k = 0 then 2 else if k = 1 then M₁ else M₂
    by_cases hle1 : M₁ ≤ 1 ∨ M₂ ≤ 1
    · exact exists_typeCount_efx0_two_zeros_min_subfav_le_one hpos hstrict hmw (m := mR)
        rfl (by dsimp [mR]; change 2 < N₀.card; omega) hle1
    · push Not at hle1
      have hge2_1 : 2 ≤ M₁ := by omega
      have hge2_2 : 2 ≤ M₂ := by omega
      have hcase3 : (A.card = 3 ∧ M₁ = 2 ∧ 2 ≤ M₂) ∨ (B.card = 3 ∧ M₂ = 2 ∧ 2 ≤ M₁) := by
        rcases hAB_cases with ⟨hA2, hB2⟩ | ⟨hA3, hB1⟩ | ⟨hA1, hB3⟩ <;> omega
      exact exists_typeCount_efx0_two_zeros_scarce_three_group hpos hstrict hmw (m := mR)
        rfl hN₀_ge3 (by simpa [A, B, mR] using hcase3)

  -- Low-surplus base solver (with `∀ i, y i 0 ≤ 1`):
  have hsolve_low : ∀ M₁ M₂ : ℕ, A.card ≤ M₁ → B.card ≤ M₂ →
      (∃ zStar ∈ N₀,
        ((M₁ - A.card : ℕ) : ℤ) * w zStar 1 + ((M₂ - B.card : ℕ) : ℤ) * w zStar 2 +
          max (w zStar 1) (w zStar 2) < 2 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 2 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y ∧
        (∀ i : Fin 4, y i 0 ≤ 1) := by
    intro M₁ M₂ hM₁ hM₂ hlow
    let mR : Fin 3 → ℕ := fun k => if k = 0 then 2 else if k = 1 then M₁ else M₂
    by_cases hle1 : M₁ ≤ 1 ∨ M₂ ≤ 1
    · exact exists_typeCount_efx0_two_zeros_min_subfav_le_one hpos hstrict hmw (m := mR)
        rfl (by dsimp [mR]; change 2 < N₀.card; omega) hle1
    · push Not at hle1
      have h21 : 2 ≤ M₁ := by omega
      have h22 : 2 ≤ M₂ := by omega
      by_cases hnopure : ∀ i : Fin 4, (M₁ : ℤ) * w i 1 < w i 0 ∧ (M₂ : ℤ) * w i 2 < w i 0
      · exact exists_typeCount_efx0_two_zeros_no_pure_axis hpos hstrict hmw (m := mR)
          rfl h21 h22 hnopure
      · push Not at hnopure
        have hpure : ∃ i : Fin 4, w i 0 ≤ (M₁ : ℤ) * w i 1 ∨ w i 0 ≤ (M₂ : ℤ) * w i 2 := by
          rcases hnopure with ⟨i, hi⟩
          by_cases h1 : (M₁ : ℤ) * w i 1 < w i 0
          · exact ⟨i, Or.inr (hi h1)⟩
          · exact ⟨i, Or.inl (not_lt.mp h1)⟩
        by_cases hunf : ∀ S : Finset (Fin 4), S.card = 2 →
            ∃ s ∈ S, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2
        · exact hlow_solver w M₁ M₂ hpos hstrict hmw hN₀_ge3 hM₁ hM₂ h21 h22 hunf hpure hlow
        · push Not at hunf
          rcases hunf with ⟨S, hScard, hS_ge⟩
          -- Inline 2-frozen singleton check (`exists_efx0_or_frozen_envies_two_types` + `y i 0 ≤ 1`)!
          have hcomp_ne : Nonempty {i : Fin 4 // i ∉ S} := by
            have hlt4 : S.card < (Finset.univ : Finset (Fin 4)).card := by simp [hScard]
            rcases Finset.exists_mem_notMem_of_card_lt_card hlt4 with ⟨a, _, haS⟩
            exact ⟨⟨a, haS⟩⟩
          let w2 : {i : Fin 4 // i ∉ S} → Fin 2 → ℤ :=
            fun a k => if k.val = 0 then w a.1 1 else w a.1 2
          let m2 : Fin 2 → ℕ := fun k => if k.val = 0 then M₁ else M₂
          rcases exists_typeCount_efx0_two_types (w := w2)
            (fun a k => by dsimp [w2]; split_ifs <;> [exact hw_nn a.1 1; exact hw_nn a.1 2]) m2 with
            ⟨y2, hy2_alloc, hy2_efx⟩
          let xA : {i : Fin 4 // i ∉ S} → Fin 3 → ℕ :=
            fun a k => if k.val = 0 then 0 else if k.val = 1 then y2 a 0 else y2 a 1
          have hxA_val : ∀ (u : Fin 4) (a : {i : Fin 4 // i ∉ S}),
              typeVal (w u) (xA a) = (y2 a 0 : ℤ) * w u 1 + (y2 a 1 : ℤ) * w u 2 := by
            intro u a; rw [typeVal_fin3]; simp [xA]
          have hw2_val : ∀ a b : {i : Fin 4 // i ∉ S},
              typeVal (w2 a) (y2 b) = typeVal (w a.1) (xA b) := by
            intro a b; rw [hxA_val a.1 b]; unfold typeVal; rw [Fin.sum_univ_two]; simp [w2]
          have hxA_alloc : IsTypeCountAlloc
              (fun k : Fin 3 => mR k - if k = 0 then S.card else 0) xA := by
            intro k; fin_cases k
            · simp [xA, mR, hScard]
            · simpa [xA, mR, m2] using hy2_alloc 0
            · simpa [xA, mR, m2] using hy2_alloc 1
          have hxA_efx : IsTypeCountEFX0 (fun a : {i : Fin 4 // i ∉ S} => w a.1) xA := by
            intro a b k hbk; fin_cases k
            · simp [xA] at hbk
            · have h0 : 1 ≤ y2 b 0 := by simpa [xA] using hbk
              have h := hy2_efx a b 0 h0; rw [hw2_val a b, hw2_val a a] at h; simpa [w2] using h
            · have h1 : 1 ≤ y2 b 1 := by simpa [xA] using hbk
              have h := hy2_efx a b 1 h1; rw [hw2_val a b, hw2_val a a] at h; simpa [w2] using h
          have hnoenv : ∀ s ∈ S, ∀ a : {i : Fin 4 // i ∉ S}, ∀ k : Fin 3,
              1 ≤ xA a k → typeVal (w s) (xA a) - w s k ≤ w s 0 := by
            intro s hsS a k _
            have hy20 : y2 a 0 ≤ M₁ := by
              have hle := Finset.single_le_sum (f := fun b : {i : Fin 4 // i ∉ S} => y2 b 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
              have hs := hy2_alloc 0; dsimp [m2] at hs; omega
            have hy21 : y2 a 1 ≤ M₂ := by
              have hle := Finset.single_le_sum (f := fun b : {i : Fin 4 // i ∉ S} => y2 b 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
              have hs := hy2_alloc 1; dsimp [m2] at hs; omega
            have hm1 : (y2 a 0 : ℤ) * w s 1 ≤ (M₁ : ℤ) * w s 1 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hy20) (hw_nn s 1)
            have hm2 : (y2 a 1 : ℤ) * w s 2 ≤ (M₂ : ℤ) * w s 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hy21) (hw_nn s 2)
            rw [hxA_val s a]; linarith [hS_ge s hsS, hw_nn s k]
          exact ⟨extendWithFrozenSingletons S 0 xA,
            isTypeCountAlloc_extendWithFrozenSingletons (by simp [hScard]) hxA_alloc,
            isTypeCountEFX0_extendWithFrozenSingletons hw_nn hxA_efx hnoenv,
            fun i => by dsimp [extendWithFrozenSingletons, xA]; split_ifs <;> simp⟩

  -- Lifting predicate `H₂ q` and `Nat.find` peeling:
  let H₂ : ℕ → Prop := fun q =>
    ∀ iStar ∈ N₀,
      2 * w iStar 0 ≤
        ((m 1 - q * A.card : ℕ) : ℤ) * w iStar 1 +
        ((m 2 - q * B.card : ℕ) : ℤ) * w iStar 2 +
          max (w iStar 1) (w iStar 2)

  have hlift_of_H₂ : ∀ (q : ℕ),
      q * A.card ≤ m 1 → q * B.card ≤ m 2 → H₂ q →
      ∀ (y : Fin 4 → Fin 3 → ℕ),
        IsTypeCountAlloc
          (fun k : Fin 3 =>
            if k = 0 then 2 else if k = 1 then m 1 - q * A.card else m 2 - q * B.card) y →
        IsTypeCountEFX0 w y →
        (∀ i : Fin 4, y i 0 ≤ 1) →
        ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
    intro q hq1 hq2 hHq y hy_alloc hy_efx hy_le1
    rcases two_zeros_catch_dichotomy hpos hy_alloc hy_efx hy_le1 with hcatch | ⟨iStar, hiN, hlt⟩
    · refine ⟨fun i k => y i k + if k = f i then q else 0, ?_, ?_⟩
      · have ha := isTypeCountAlloc_add_subfavRound_mul hy_alloc f q
        intro k
        fin_cases k
        · have hk := ha 0
          simpa [hf0_card, hm0] using hk
        · have hk := ha 1
          dsimp only at hk
          simp only [(by decide : (1 : Fin 3) ≠ 0), ↓reduceIte, hf_card1] at hk
          exact hk.trans (Nat.sub_add_cancel hq1)
        · have hk := ha 2
          dsimp only at hk
          simp only [(by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte,
            hf_card2] at hk
          exact hk.trans (Nat.sub_add_cancel hq2)
      · refine isTypeCountEFX0_add_subfavRound_mul hfS hfavS hy_efx q (fun _ i j => ?_)
        rw [hf_max i]; exact hcatch i j
    · exact False.elim (not_lt.mpr (hHq iStar hiN) hlt)

  -- First handle `m 1 < A.card ∨ m 2 < B.card` directly without peeling (`q = 0`):
  by_cases hrem0 : m 1 < A.card ∨ m 2 < B.card
  · rcases hsolve_rem (m 1) (m 2) hrem0 with ⟨y, hy_alloc, hy_efx, _⟩
    refine ⟨y, ?_, hy_efx⟩
    intro k; have hk := hy_alloc k; fin_cases k <;> simpa [hm0] using hk
  · push Not at hrem0
    rcases hrem0 with ⟨hm1_ge, hm2_ge⟩
    let p : ℕ := min (m 1 / A.card) (m 2 / B.card)
    have hp1 : p * A.card ≤ m 1 :=
      le_trans (Nat.mul_le_mul_right A.card (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
    have hp2 : p * B.card ≤ m 2 :=
      le_trans (Nat.mul_le_mul_right B.card (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
    have hp_rem : m 1 - p * A.card < A.card ∨ m 2 - p * B.card < B.card := by
      by_cases hle : m 1 / A.card ≤ m 2 / B.card
      · left
        have hp_eq : p = m 1 / A.card := Nat.min_eq_left hle
        rw [hp_eq, mul_comm]
        have hdiv := Nat.div_add_mod (m 1) A.card
        have hmod := Nat.mod_lt (m 1) (by omega : 0 < A.card)
        omega
      · right
        have hp_eq : p = m 2 / B.card := Nat.min_eq_right (by omega)
        rw [hp_eq, mul_comm]
        have hdiv := Nat.div_add_mod (m 2) B.card
        have hmod := Nat.mod_lt (m 2) (by omega : 0 < B.card)
        omega
    by_cases hHp : H₂ p
    · rcases hsolve_rem (m 1 - p * A.card) (m 2 - p * B.card) hp_rem with
        ⟨y, hy_alloc, hy_efx, hy_le1⟩
      exact hlift_of_H₂ p hp1 hp2 hHp y hy_alloc hy_efx hy_le1
    · by_cases hH0 : H₂ 0
      · have hEx : ∃ q : ℕ, ¬H₂ q := ⟨p, hHp⟩
        let q_bad : ℕ := Nat.find hEx
        have hq_bad_not : ¬H₂ q_bad := Nat.find_spec hEx
        have hq_bad_le_p : q_bad ≤ p := Nat.find_min' hEx hHp
        have hq_bad_pos : 1 ≤ q_bad := by
          by_contra h0; have hEq : q_bad = 0 := by omega
          exact hq_bad_not (hEq ▸ hH0)
        let qStar : ℕ := q_bad - 1
        have hHqStar : H₂ qStar := by
          have h := Nat.find_min hEx (by dsimp [qStar]; omega : qStar < q_bad)
          push Not at h; exact h
        have hqS1 : (qStar + 1) * A.card ≤ m 1 :=
          le_trans (Nat.mul_le_mul_right A.card (by omega : qStar + 1 ≤ p)) hp1
        have hqS2 : (qStar + 1) * B.card ≤ m 2 :=
          le_trans (Nat.mul_le_mul_right B.card (by omega : qStar + 1 ≤ p)) hp2
        have hq1 : qStar * A.card ≤ m 1 := le_trans (Nat.mul_le_mul_right A.card (by omega)) hqS1
        have hq2 : qStar * B.card ≤ m 2 := le_trans (Nat.mul_le_mul_right B.card (by omega)) hqS2
        let M₁ : ℕ := m 1 - qStar * A.card
        let M₂ : ℕ := m 2 - qStar * B.card
        have hM₁_ge : A.card ≤ M₁ := by dsimp [M₁]; rw [add_mul, one_mul] at hqS1; omega
        have hM₂_ge : B.card ≤ M₂ := by dsimp [M₂]; rw [add_mul, one_mul] at hqS2; omega
        have hnot_next : ¬H₂ (qStar + 1) := by
          have hEq : qStar + 1 = q_bad := by omega
          rwa [hEq]
        dsimp [H₂] at hnot_next
        push Not at hnot_next
        rcases hnot_next with ⟨zStar, hzN₀, hz_lt⟩
        have hs1 : m 1 - (qStar + 1) * A.card = M₁ - A.card := by
          dsimp [M₁]; rw [add_mul, one_mul]; omega
        have hs2 : m 2 - (qStar + 1) * B.card = M₂ - B.card := by
          dsimp [M₂]; rw [add_mul, one_mul]; omega
        rw [hs1, hs2] at hz_lt
        rcases hsolve_low M₁ M₂ hM₁_ge hM₂_ge ⟨zStar, hzN₀, hz_lt⟩ with
          ⟨y, hy_alloc, hy_efx, hy_le1⟩
        exact hlift_of_H₂ qStar hq1 hq2 hHqStar y hy_alloc hy_efx hy_le1
      · dsimp [H₂] at hH0
        push Not at hH0
        rcases hH0 with ⟨zStar, hzN₀, hz_lt⟩
        simp only [zero_mul, Nat.sub_zero] at hz_lt
        have hm1_sub : ((m 1 - A.card : ℕ) : ℤ) * w zStar 1 ≤ (m 1 : ℤ) * w zStar 1 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m 1) A.card) (hw_nn zStar 1)
        have hm2_sub : ((m 2 - B.card : ℕ) : ℤ) * w zStar 2 ≤ (m 2 : ℤ) * w zStar 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m 2) B.card) (hw_nn zStar 2)
        rcases hsolve_low (m 1) (m 2) hm1_ge hm2_ge ⟨zStar, hzN₀, by linarith⟩ with
          ⟨y, hy_alloc, hy_efx, _⟩
        refine ⟨y, ?_, hy_efx⟩
        intro k; have hk := hy_alloc k; fin_cases k <;> simpa [hm0] using hk

end TwoZerosScarceThreeGroup

end TruthMines.AdditiveEFX
