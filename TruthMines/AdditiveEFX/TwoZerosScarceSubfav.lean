/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.DisjointWalrasian
public import TruthMines.AdditiveEFX.ThreeTypesReduction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-!
# Unconditional `m₀ = 2` Complete `EFX₀` Existence When `min (m 1) (m 2) ≤ 1`

For four agents (`Fin 4`) with strict positive valuations `w`, `max_worst ≤ 2`, `m 0 = 2 < |N₀|`
(so `3 ≤ |N₀|`), and `m 1 ≤ 1 ∨ m 2 ≤ 1`, this module proves
`exists_typeCount_efx0_two_zeros_min_subfav_le_one` unconditionally across all multiplicities of
the remaining good type by combining:

1. `exists_typeCount_efx0_three_types_of_zero_stock` when `m 1 = 0` or `m 2 = 0`,
2. Four-singleton assignment when `m = (2, 1, 1)`,
3. `exists_typeCount_efx0_disjoint_walrasian` when the Shapley–Shubik disjoint unit-demand prices
   for `(2, 1)` satisfy `D ≤ p₁` (`D ≤ p₀` holds unconditionally since `3 ≤ |N₀|`),
4. `exists_typeCount_efx0_separable_walrasian_disjoint` / `isTypeCountEFX0_of_walrasian_waterfill`
   (extended to allow `c a₁ = 0` when both non-`S₀` agents catch up to `(1, 1, 0)`), and
5. A closed-form balanced frozen-pair allocation `([1,0,0], [1,0,0], [0, 1, m₂/2], [0, 0, m₂ - m₂/2])`
   closed by a 3-line top-2 `α`-sum cross-inequality against `p₁_d < D`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section TwoZerosScarceSubfav

/-- If `S₀ : Finset ι` has `S₀.card = 2` and satisfies `∀ s ∈ S₀, ∀ o ∉ S₀, α o ≤ α s`, then any
two distinct elements `x ≠ y` satisfy `α x + α y ≤ ∑ s ∈ S₀, α s`. -/
private theorem add_le_sum_top_two {ι : Type*} [DecidableEq ι]
    {α : ι → ℤ} {S₀ : Finset ι} (hcard : S₀.card = 2)
    (htop : ∀ s ∈ S₀, ∀ o : ι, o ∉ S₀ → α o ≤ α s)
    {x y : ι} (hxy : x ≠ y) :
    α x + α y ≤ ∑ s ∈ S₀, α s := by
  rcases Finset.card_eq_two.mp hcard with ⟨s₁, s₂, hs₁₂, rfl⟩
  rw [Finset.sum_pair hs₁₂]
  have h1 : s₁ ∈ ({s₁, s₂} : Finset ι) := by simp
  have h2 : s₂ ∈ ({s₁, s₂} : Finset ι) := by simp
  by_cases hx : x ∈ ({s₁, s₂} : Finset ι)
  · by_cases hy : y ∈ ({s₁, s₂} : Finset ι)
    · rcases Finset.mem_insert.mp hx with rfl | hx2
      · rcases Finset.mem_insert.mp hy with rfl | hy2
        · exact False.elim (hxy rfl)
        · have hy_eq : y = s₂ := Finset.mem_singleton.mp hy2
          subst hy_eq; linarith
      · have hx_eq : x = s₂ := Finset.mem_singleton.mp hx2
        subst hx_eq
        rcases Finset.mem_insert.mp hy with rfl | hy2
        · linarith
        · have hy_eq : y = x := Finset.mem_singleton.mp hy2
          exact False.elim (hxy hy_eq.symm)
    · rcases Finset.mem_insert.mp hx with rfl | hx2
      · linarith [htop s₂ h2 y hy]
      · have hx_eq : x = s₂ := Finset.mem_singleton.mp hx2
        subst hx_eq
        linarith [htop s₁ h1 y hy]
  · by_cases hy : y ∈ ({s₁, s₂} : Finset ι)
    · rcases Finset.mem_insert.mp hy with rfl | hy2
      · linarith [htop s₂ h2 x hx]
      · have hy_eq : y = s₂ := Finset.mem_singleton.mp hy2
        subst hy_eq
        linarith [htop s₁ h1 x hx]
    · linarith [htop s₁ h1 x hx, htop s₂ h2 y hy]

/-- Overlap-tolerant specialization of `isTypeCountEFX0_of_walrasian_waterfill` when `S₁ = {a₁}`
is a singleton subset of `S₀` (`a₁ ∈ S₀`): even when `c a₁ = 0`, `x` satisfies `IsTypeCountEFX0 w`
provided every agent `i ≠ a₁` satisfies `w i 0 ≤ typeVal (w i) (x i)` and
`w i 1 ≤ typeVal (w i) (x i)`. -/
private theorem isTypeCountEFX0_of_singleton_overlap_waterfill
    {w : Fin 4 → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    {D : ℤ} {σ : Fin 4 → ℤ}
    (hσ_pos : ∀ i : Fin 4, 0 < σ i)
    (hσD : ∀ i : Fin 4, w i 2 * σ i = D)
    {S₀ : Finset (Fin 4)} {a₁ : Fin 4} (ha₁S₀ : a₁ ∈ S₀)
    {p₀ p₁ : ℤ}
    (hS₀_in : ∀ s ∈ S₀, p₀ ≤ w s 0 * σ s)
    (hS₀_out : ∀ j : Fin 4, j ∉ S₀ → w j 0 * σ j ≤ p₀)
    (hp₀_ge : D ≤ p₀)
    (ha₁_max : ∀ j : Fin 4, w j 1 * σ j ≤ p₁)
    (hp₁_eq : p₁ = w a₁ 1 * σ a₁)
    (hp₁_ge : D ≤ p₁)
    {c : Fin 4 → ℕ}
    (hwater : ∀ i j : Fin 4, 1 ≤ c j →
      ((if j ∈ S₀ then p₀ else 0) + (if j = a₁ then p₁ else 0)) + ((c j - 1 : ℕ) : ℤ) * D ≤
      ((if i ∈ S₀ then p₀ else 0) + (if i = a₁ then p₁ else 0)) + (c i : ℤ) * D)
    (hcatch_a₁ : c a₁ = 0 → ∀ i : Fin 4, i ≠ a₁ →
      w i 0 ≤ (if i ∈ S₀ then w i 0 else 0) + (c i : ℤ) * w i 2 ∧
      w i 1 ≤ (if i ∈ S₀ then w i 0 else 0) + (c i : ℤ) * w i 2) :
    IsTypeCountEFX0 w
      (fun i k =>
        if k.val = 0 then (if i ∈ S₀ then 1 else 0)
        else if k.val = 1 then (if i = a₁ then 1 else 0)
        else c i) := by
  let S₁ : Finset (Fin 4) := {a₁}
  have hS₁_eq : ∀ i : Fin 4, (i ∈ S₁) ↔ (i = a₁) := fun i => Finset.mem_singleton
  by_cases hca₁ : 1 ≤ c a₁
  · have hefx := isTypeCountEFX0_of_walrasian_waterfill hw hσ_pos hσD (S₀ := S₀) (S₁ := S₁)
      hS₀_in (fun j hj _ => hS₀_out j hj) (fun _ => hp₀_ge)
      (fun s hs => by
        have hsa : s = a₁ := Finset.mem_singleton.mp hs
        subst hsa; exact le_of_eq hp₁_eq)
      (fun j _ _ => ha₁_max j)
      (fun _ => hp₁_ge)
      (by
        intro i j hcj
        simpa [S₁] using hwater i j hcj)
      (fun j _ hj1 => by
        have hja : j = a₁ := Finset.mem_singleton.mp hj1
        subst hja; exact hca₁)
    simpa [S₁] using hefx
  · have hca₁_0 : c a₁ = 0 := by omega
    let x : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k.val = 0 then (if i ∈ S₀ then 1 else 0)
      else if k.val = 1 then (if i = a₁ then 1 else 0)
      else c i
    -- Build a dummy positive-waterfill witness when `j ≠ a₁` or handle `j = a₁, c a₁ = 0` directly:
    let α : Fin 4 → ℤ := fun i => w i 0 * σ i
    let β : Fin 4 → ℤ := fun i => w i 1 * σ i
    have hx_val : ∀ i l : Fin 4,
        typeVal (w i) (x l) =
          (if l ∈ S₀ then w i 0 else 0) + (if l = a₁ then w i 1 else 0) + (c l : ℤ) * w i 2 := by
      intro i l; rw [typeVal_fin3]
      by_cases hl0 : l ∈ S₀ <;> by_cases hl1 : l = a₁ <;> simp [x, hl0, hl1]
    have hx_scaled : ∀ i l : Fin 4,
        typeVal (w i) (x l) * σ i =
          (if l ∈ S₀ then α i else 0) + (if l = a₁ then β i else 0) + (c l : ℤ) * D := by
      intro i l
      rw [hx_val i l]
      have hDi := hσD i
      dsimp only [α, β]
      by_cases hl1 : l = a₁
      · subst l; simp only [ha₁S₀, ↓reduceIte]; nlinarith
      · by_cases hl0 : l ∈ S₀ <;> simp only [hl0, hl1, ↓reduceIte] <;> nlinarith
    have hwal₀ : ∀ i j : Fin 4,
        (if j ∈ S₀ then α i - p₀ else 0) ≤ (if i ∈ S₀ then α i - p₀ else 0) := by
      intro i j
      by_cases hi : i ∈ S₀ <;> by_cases hj : j ∈ S₀
      · simp [hi, hj]
      · simp [hi, hj]; linarith [hS₀_in i hi]
      · simp [hi, hj]; linarith [hS₀_out i hi]
      · simp [hi, hj]
    have hwal₁ : ∀ i j : Fin 4,
        (if j = a₁ then β i - p₁ else 0) ≤ (if i = a₁ then β i - p₁ else 0) := by
      intro i j
      by_cases hi : i = a₁ <;> by_cases hj : j = a₁
      · simp [hi, hj]
      · subst hi; simp [hj]; linarith [hp₁_eq]
      · subst hj; simp [hi]; linarith [ha₁_max i]
      · simp [hi, hj]
    intro i j k hxk
    by_cases hja : j = a₁
    · subst hja
      by_cases hia : i = j
      · subst hia
        have hwk_nn : 0 ≤ w i k := hw i k
        linarith
      · have hc_i := hcatch_a₁ hca₁_0 i hia
        rw [hx_val i j, hx_val i i]
        simp only [ha₁S₀, hca₁_0, hia, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
        fin_cases k
        · change (w i 0 + w i 1) - w i 0 ≤ (if i ∈ S₀ then w i 0 else 0) + (c i : ℤ) * w i 2
          linarith [hc_i.2]
        · change (w i 0 + w i 1) - w i 1 ≤ (if i ∈ S₀ then w i 0 else 0) + (c i : ℤ) * w i 2
          linarith [hc_i.1]
        · dsimp only [x] at hxk
          simp [hca₁_0] at hxk
    · -- `j ≠ a₁`: so `j` has `0` copies of type `1`, at most `1` copy of type `0`, and `c j` copies of type `2`!
      suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i by
        exact le_of_mul_le_mul_right hmul (hσ_pos i)
      rw [sub_mul, hx_scaled i j, hx_scaled i i]
      fin_cases k
      · have hj0 : j ∈ S₀ := by
          dsimp only [x] at hxk
          by_cases h : j ∈ S₀ <;> [exact h; simp [h] at hxk]
        change ((if j ∈ S₀ then α i else 0) + (if j = a₁ then β i else 0) + (c j : ℤ) * D) - α i ≤
          (if i ∈ S₀ then α i else 0) + (if i = a₁ then β i else 0) + (c i : ℤ) * D
        simp only [hj0, hja, ↓reduceIte, add_zero]
        by_cases hcj : 1 ≤ c j
        · have hw_ij := hwater i j hcj
          simp only [hj0, hja, ↓reduceIte, add_zero] at hw_ij
          have hw1 := hwal₁ i j
          simp only [hja, ↓reduceIte] at hw1
          have hi0_nn : 0 ≤ (if i ∈ S₀ then α i - p₀ else 0) := by
            by_cases hi : i ∈ S₀ <;> [ (simp [hi]; linarith [hS₀_in i hi]); simp [hi] ]
          have hsub_z : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
          rw [hsub_z] at hw_ij
          by_cases hi1 : i = a₁
          · subst i
            simp only [ha₁S₀, ↓reduceIte] at hw_ij hw1 hi0_nn ⊢
            nlinarith
          · by_cases hi0 : i ∈ S₀ <;>
              simp only [hi0, hi1, ↓reduceIte] at hw_ij hw1 hi0_nn ⊢ <;> nlinarith
        · have hcj0 : c j = 0 := by omega
          simp only [hcj0, Nat.cast_zero, zero_mul, add_zero, sub_self]
          have hα_nn : 0 ≤ α i := mul_nonneg (hw i 0) (le_of_lt (hσ_pos i))
          have hβ_nn : 0 ≤ β i := mul_nonneg (hw i 1) (le_of_lt (hσ_pos i))
          have hD_nn : 0 ≤ D := by rw [← hσD i]; exact mul_nonneg (hw i 2) (le_of_lt (hσ_pos i))
          have hcD_nn : 0 ≤ (c i : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) hD_nn
          by_cases hi1 : i = a₁
          · subst i; simp only [ha₁S₀, ↓reduceIte]; linarith
          · by_cases hi0 : i ∈ S₀ <;> simp only [hi0, hi1, ↓reduceIte] <;> linarith
      · dsimp only [x] at hxk
        simp [hja] at hxk
      · have hcj : 1 ≤ c j := by simpa [x] using hxk
        have hw_ij := hwater i j hcj
        have hw0 := hwal₀ i j
        have hw1 := hwal₁ i j
        have hsub_z : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
        rw [hsub_z] at hw_ij
        change ((if j ∈ S₀ then α i else 0) + (if j = a₁ then β i else 0) + (c j : ℤ) * D) -
            w i 2 * σ i ≤
          (if i ∈ S₀ then α i else 0) + (if i = a₁ then β i else 0) + (c i : ℤ) * D
        rw [hσD i]
        by_cases hi1 : i = a₁
        · subst i
          by_cases hj0 : j ∈ S₀ <;>
            simp only [ha₁S₀, hj0, hja, ↓reduceIte] at hw_ij hw0 hw1 ⊢ <;> nlinarith
        · by_cases hi0 : i ∈ S₀ <;> by_cases hj0 : j ∈ S₀ <;>
            simp only [hi0, hj0, hi1, hja, ↓reduceIte] at hw_ij hw0 hw1 ⊢ <;> nlinarith

/-- Closed-form balanced frozen-pair allocation of `(2, 1, m₂)` (`m₂ = k₁ + k₂`, `1 ≤ k₁ ≤ k₂ ≤ k₁ + 1`):
given four distinct agents `(s₁, s₂, xA, yB)` covering `Fin 4`, assigning `[1, 0, 0]` to `s₁` and `s₂`,
`[0, 1, k₁]` to `xA`, and `[0, 0, k₂]` to `yB` is a complete `IsTypeCountEFX0 w` allocation whenever
`w yB 1 < w yB 2` and `(s₁, s₂)` satisfy `(k₁ : ℤ) * w s 2 ≤ w s 0` and
`w s 1 + ((k₁ - 1 : ℕ) : ℤ) * w s 2 ≤ w s 0`. -/
private theorem exists_two_zeros_balanced_frozen_pair
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {m : Fin 3 → ℕ} (hm0 : m 0 = 2) (hm1 : m 1 = 1)
    {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk21 : k₂ ≤ k₁ + 1) (hm2 : m 2 = k₁ + k₂)
    {xA yB : Fin 4} (hxy : xA ≠ yB)
    (hyB_12 : w yB 1 < w yB 2)
    (hfroz : ∀ s : Fin 4, s ≠ xA → s ≠ yB →
      (k₁ : ℤ) * w s 2 ≤ w s 0 ∧ w s 1 + ((k₁ - 1 : ℕ) : ℤ) * w s 2 ≤ w s 0) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x ∧ (∀ i : Fin 4, x i 0 ≤ 1) := by
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if k = 0 then (if i ≠ xA ∧ i ≠ yB then 1 else 0)
    else if k = 1 then (if i = xA then 1 else 0)
    else if i = xA then k₁ else if i = yB then k₂ else 0
  have hx_val : ∀ i j : Fin 4,
      typeVal (w i) (x j) =
        if j = xA then w i 1 + (k₁ : ℤ) * w i 2
        else if j = yB then (k₂ : ℤ) * w i 2
        else w i 0 := by
    intro i j; rw [typeVal_fin3]
    by_cases hjx : j = xA
    · subst j; simp [x, hxy]
    · by_cases hjy : j = yB
      · subst j; simp [x, hjx]
      · simp [x, hjx, hjy]
  refine ⟨x, ?_, ?_, fun i => by dsimp only [x]; split_ifs <;> omega⟩
  · intro k
    fin_cases k
    · change (∑ i : Fin 4, if i ≠ xA ∧ i ≠ yB then (1 : ℕ) else 0) = m 0
      let S : Finset (Fin 4) := ((Finset.univ : Finset (Fin 4)).erase xA).erase yB
      have hmemS : ∀ i : Fin 4, i ∈ S ↔ (i ≠ xA ∧ i ≠ yB) := by
        intro i; simp [S, and_comm]
      have hcardS : S.card = 2 := by
        have hy_er : yB ∈ (Finset.univ : Finset (Fin 4)).erase xA :=
          Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ yB⟩
        rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem (Finset.mem_univ xA)]
        simp
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          (if i ≠ xA ∧ i ≠ yB then (1 : ℕ) else 0) = if i ∈ S then 1 else 0 := by
        intro i _; simp [hmemS i]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        hcardS, hm0]
      rfl
    · change (∑ i : Fin 4, if i = xA then (1 : ℕ) else 0) = m 1
      simp [hm1]
    · change (∑ i : Fin 4, if i = xA then k₁ else if i = yB then k₂ else 0) = m 2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xA)]
      simp only [↓reduceIte]
      have hy_er : yB ∈ (Finset.univ : Finset (Fin 4)).erase xA :=
        Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ yB⟩
      rw [← Finset.add_sum_erase _ _ hy_er]
      simp only [hxy.symm, ↓reduceIte]
      have hz : ∑ i ∈ ((Finset.univ : Finset (Fin 4)).erase xA).erase yB,
          (if i = xA then k₁ else if i = yB then k₂ else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have h1 : i ≠ yB := (Finset.mem_erase.mp hi).1
        have h2 : i ≠ xA := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [h1, h2]
      rw [hz, add_zero, hm2]
  · intro i j k hxk
    have hk2_sub1 : ((k₂ - 1 : ℕ) : ℤ) ≤ (k₁ : ℤ) := by omega
    have hk1_sub1 : ((k₁ - 1 : ℕ) : ℤ) * w i 2 = (k₁ : ℤ) * w i 2 - w i 2 := by
      have : ((k₁ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - 1 := by omega
      rw [this, sub_mul, one_mul]
    have hk2_sub1_mul : ((k₂ - 1 : ℕ) : ℤ) * w i 2 ≤ (k₁ : ℤ) * w i 2 :=
      mul_le_mul_of_nonneg_right hk2_sub1 (le_of_lt (hpos i 2))
    have hk2_cast : (k₂ : ℤ) * w i 2 - w i 2 = ((k₂ - 1 : ℕ) : ℤ) * w i 2 := by
      have : ((k₂ - 1 : ℕ) : ℤ) = (k₂ : ℤ) - 1 := by omega
      rw [this, sub_mul, one_mul]
    fin_cases k
    · change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
      have hj_not : j ≠ xA ∧ j ≠ yB := by
        dsimp only [x] at hxk
        by_cases h : j ≠ xA ∧ j ≠ yB <;> [exact h; simp [h] at hxk]
      rw [hx_val i j]
      simp only [hj_not.1, hj_not.2, ↓reduceIte, sub_self]
      exact typeVal_nonneg (fun r => le_of_lt (hpos i r)) (x i)
    · change typeVal (w i) (x j) - w i 1 ≤ typeVal (w i) (x i)
      have hjx : j = xA := by
        dsimp only [x] at hxk
        by_cases h : j = xA <;> [exact h; simp [h] at hxk]
      subst j
      rw [hx_val i xA, hx_val i i]
      simp only [↓reduceIte]
      by_cases hix : i = xA
      · subst i; simp only [↓reduceIte]; linarith [hpos xA 1]
      · by_cases hiy : i = yB
        · subst i
          simp only [hxy.symm, ↓reduceIte]
          have hle : (k₁ : ℤ) ≤ (k₂ : ℤ) := by omega
          have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (hpos yB 2))
          linarith
        · simp only [hix, hiy, ↓reduceIte]
          linarith [(hfroz i hix hiy).1]
    · -- `k = 2`: `j = xA` or `j = yB`
      change typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i)
      by_cases hjx : j = xA
      · subst j
        rw [hx_val i xA, hx_val i i]
        simp only [↓reduceIte]
        by_cases hix : i = xA
        · subst i; simp only [↓reduceIte]; linarith [hpos xA 2]
        · by_cases hiy : i = yB
          · subst i
            simp only [hxy.symm, ↓reduceIte]
            have hle : (k₁ : ℤ) ≤ (k₂ : ℤ) := by omega
            have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (hpos yB 2))
            linarith
          · simp only [hix, hiy, ↓reduceIte]
            have hf := (hfroz i hix hiy).2
            linarith
      · have hjy : j = yB := by
          dsimp only [x] at hxk
          by_cases h : j = yB <;> [exact h; simp [hjx, h] at hxk]
        subst j
        rw [hx_val i yB, hx_val i i]
        simp only [hxy.symm, ↓reduceIte]
        by_cases hix : i = xA
        · subst i
          simp only [↓reduceIte]
          have hle : (k₂ : ℤ) ≤ (k₁ : ℤ) + 1 := by omega
          have hm : (k₂ : ℤ) * w xA 2 ≤ ((k₁ : ℤ) + 1) * w xA 2 :=
            mul_le_mul_of_nonneg_right hle (le_of_lt (hpos xA 2))
          have hdist : ((k₁ : ℤ) + 1) * w xA 2 = (k₁ : ℤ) * w xA 2 + w xA 2 := add_one_mul _ _
          linarith [hpos xA 1]
        · by_cases hiy : i = yB
          · subst i
            simp only [hxy.symm, ↓reduceIte]; linarith [hpos yB 2]
          · simp only [hix, hiy, ↓reduceIte]
            linarith [(hfroz i hix hiy).1]

/-- Unconditional `m 0 = 2`, `m 1 ≤ 1` complete `EFX₀` existence for arbitrary `m 2 : ℕ`. -/
theorem exists_typeCount_efx0_two_zeros_m1_le_one
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 2)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hm1 : m 1 ≤ 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x ∧ (∀ i : Fin 4, x i 0 ≤ 1) := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  have hN₀_ge3 : 3 ≤ N₀.card := by dsimp only [N₀] at *; omega
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  let D : ℤ := ∏ l : Fin 4, w l 2
  have hD_pos : 0 < D := hprod_pos Finset.univ
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let β : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hα_gt_D : ∀ z ∈ N₀, D < α z := by
    intro z hz
    have hm := mul_lt_mul_of_pos_right (Finset.mem_filter.mp hz).2.2 (hσ_pos z)
    rwa [hσD z] at hm
  have hα_lt_D_not : ∀ z : Fin 4, D ≤ α z → w z 2 < w z 0 := by
    intro z hle
    have hne : w z 0 ≠ w z 2 := hstrict z (by decide : (0 : Fin 3) ≠ 2)
    rw [← hσD z] at hle
    have h2 := le_of_mul_le_mul_right hle (hσ_pos z)
    exact lt_of_le_of_ne h2 hne.symm
  by_cases hm1_0 : m 1 = 0
  · have hk2_u : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => (0 : ℤ) ≤ α i)).card := by
      have hEq : Finset.univ.filter (fun i : Fin 4 => (0 : ℤ) ≤ α i) = Finset.univ :=
        Finset.filter_true_of_mem (fun i _ => le_of_lt (mul_pos (hpos i 0) (hσ_pos i)))
      rw [hEq]; decide
    rcases exists_top_subset_threshold α 0 hk2_u with ⟨S₀, hS₀_card, hS₀_ord, _⟩
    have hex_zN₀ : ∃ z ∈ N₀, z ∉ S₀ := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card hall; omega
    have hS₀_gt_D : ∀ s ∈ S₀, D < α s := by
      intro s hs
      rcases hex_zN₀ with ⟨z, hzN, hz_notS⟩
      exact lt_of_lt_of_le (hα_gt_D z hzN) (hS₀_ord s hs z hz_notS)
    exact exists_typeCount_efx0_separable_walrasian_disjoint hw_nn (fun i => hpos i 2) m
      (S₀ := S₀) (S₁ := ∅) (hS₀_card.trans hm0.symm) (by simp [hm1_0])
      (Finset.disjoint_empty_right S₀)
      (fun s hs j hj => hS₀_ord s hs j hj)
      (fun s hs => le_of_lt (hα_lt_D_not s (le_of_lt (hS₀_gt_D s hs))))
      (fun _ hs => False.elim (Finset.notMem_empty _ hs))
      (fun _ hs => False.elim (Finset.notMem_empty _ hs))
  have hm1_1 : m 1 = 1 := by omega
  by_cases hm2_0 : m 2 = 0
  · -- Three singletons `(1,0,0), (1,0,0), (0,1,0)` and one empty bundle `(0,0,0)`:
    let x : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k = 0 then (if i = 0 ∨ i = 1 then 1 else 0)
      else if k = 1 then (if i = 2 then 1 else 0)
      else 0
    refine ⟨x, ?_, ?_, fun i => by dsimp only [x]; split_ifs <;> omega⟩
    · intro k
      fin_cases k
      · change (∑ i : Fin 4, x i 0) = m 0; rw [hm0]; decide
      · change (∑ i : Fin 4, x i 1) = m 1; rw [hm1_1]; decide
      · change (∑ i : Fin 4, x i 2) = m 2; rw [hm2_0]; decide
    · intro i j k hxk
      have hnn := typeVal_nonneg (hw_nn i) (x i)
      have hxj : typeVal (w i) (x j) = w i k := by
        rw [typeVal_fin3]
        fin_cases j <;> fin_cases k <;> simp [x] at hxk ⊢
      linarith
  by_cases hm2_1 : m 2 = 1
  · -- Four singletons: `(1,0,0), (1,0,0), (0,1,0), (0,0,1)` on `0, 1, 2, 3 : Fin 4`!
    let x : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k = 0 then (if i = 0 ∨ i = 1 then 1 else 0)
      else if k = 1 then (if i = 2 then 1 else 0)
      else if i = 3 then 1 else 0
    refine ⟨x, ?_, ?_, fun i => by dsimp only [x]; split_ifs <;> omega⟩
    · intro k
      fin_cases k
      · change (∑ i : Fin 4, x i 0) = m 0; rw [hm0]; decide
      · change (∑ i : Fin 4, x i 1) = m 1; rw [hm1_1]; decide
      · change (∑ i : Fin 4, x i 2) = m 2; rw [hm2_1]; decide
    · intro i j k hxk
      have hnn := typeVal_nonneg (hw_nn i) (x i)
      have hxj : typeVal (w i) (x j) = w i k := by
        rw [typeVal_fin3]
        fin_cases j <;> fin_cases k <;> simp [x] at hxk ⊢
      linarith
  have hm2_ge2 : 2 ≤ m 2 := by omega
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  -- At least one agent belongs to `A` (otherwise all `≥ 3` agents of `N₀` rank `1` last, contradicting `hmw 1`):
  have hA_ne : A.Nonempty := by
    by_contra hA_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hA_emp
    have hsub : N₀ ⊆ Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i 1 ≤ w i k) := by
      intro i hi
      have hfav := (Finset.mem_filter.mp hi).2
      have hi_notA : i ∉ A := by simp [hA_emp]
      have h12 : w i 1 ≤ w i 2 := by
        by_contra hgt; push Not at hgt
        exact hi_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => ?_⟩
      fin_cases k <;> [exact le_of_lt hfav.1; exact le_refl _; exact h12]
    have hle2 := le_trans (Finset.card_le_card hsub) (hmw 1)
    omega
  have hβ_gt_D : ∀ i ∈ A, D < β i := by
    intro i hi
    have hm := mul_lt_mul_of_pos_right (Finset.mem_filter.mp hi).2 (hσ_pos i)
    rwa [hσD i] at hm
  have hβ_lt_D : ∀ i : Fin 4, i ∉ A → β i < D := by
    intro i hi
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    have hle : w i 1 ≤ w i 2 := by
      by_contra hgt; push Not at hgt
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
    have hm := mul_lt_mul_of_pos_right (lt_of_le_of_ne hle hne) (hσ_pos i)
    rwa [hσD i] at hm
  -- Step 1: Try Shapley–Shubik `DisjointWalrasian` on `(2, 1)`:
  have hcap_d : m 0 + m 1 ≤ Fintype.card (Fin 4) := by simp [hm0, hm1_1]
  rcases exists_shapley_shubik_disjoint_prices α β hcap_d with
    ⟨S₀_d, S₁_d, p₀_d, p₁_d, hcard₀_d, hcard₁_d, hdisj_d, hopt_d, _, _, _, _, hp₀_both_d,
     hp₁_both_d, hsurp_d, hwal_d⟩
  have hS₀_d_ne : S₀_d.Nonempty := Finset.card_pos.mp (by omega)
  have hS₁_d_ne : S₁_d.Nonempty := Finset.card_pos.mp (by omega)
  -- `D ≤ p₀_d` holds unconditionally because `3 ≤ N₀.card`:
  have hp₀_d_ge : S₀_d.Nonempty → D ≤ p₀_d := by
    intro _
    by_cases hex_out : ∃ z ∈ N₀, z ∉ S₀_d ∪ S₁_d
    · rcases hex_out with ⟨z, hzN, hzU⟩
      have hz0 : z ∉ S₀_d := fun h => hzU (Finset.mem_union_left _ h)
      have hz1 : z ∉ S₁_d := fun h => hzU (Finset.mem_union_right _ h)
      rcases hS₀_d_ne with ⟨s, hs⟩
      have hw_zs := hwal_d z s
      simp only [hz0, hz1, hs, ↓reduceIte] at hw_zs
      linarith [hα_gt_D z hzN]
    · push Not at hex_out
      have hU_card3 : (S₀_d ∪ S₁_d).card = 3 := by
        rw [Finset.card_union_of_disjoint hdisj_d, hcard₀_d, hcard₁_d, hm0, hm1_1]
      have hU_eq_N₀ : S₀_d ∪ S₁_d = N₀ := by
        symm
        exact Finset.eq_of_subset_of_card_le hex_out (by omega)
      rcases hp₀_both_d hS₀_d_ne hS₁_d_ne with ⟨s, hs, hEq⟩ | ⟨s, hs, t, ht, hEq⟩
      · have hsN : s ∈ N₀ := hU_eq_N₀ ▸ Finset.mem_union_left _ hs
        exact le_of_lt (hEq ▸ hα_gt_D s hsN)
      · -- 2-swap between `s ∈ S₀_d` and `t ∈ S₁_d` gives `α t + β s ≤ α s + β t`:
        have htN : t ∈ N₀ := hU_eq_N₀ ▸ Finset.mem_union_right _ ht
        have hS₁_eq_t : S₁_d = {t} := by
          rcases Finset.card_eq_one.mp (hcard₁_d.trans hm1_1) with ⟨t', ht'⟩
          have htt' : t = t' := Finset.mem_singleton.mp (ht' ▸ ht)
          exact htt' ▸ ht'
        let S₀' : Finset (Fin 4) := insert t (S₀_d.erase s)
        let S₁' : Finset (Fin 4) := {s}
        have ht0 : t ∉ S₀_d := Finset.disjoint_right.mp hdisj_d ht
        have ht_er : t ∉ S₀_d.erase s := fun h => ht0 (Finset.mem_of_mem_erase h)
        have hc₀' : S₀'.card = m 0 := by
          rw [Finset.card_insert_of_notMem ht_er, Finset.card_erase_of_mem hs]
          have : 1 ≤ S₀_d.card := Finset.card_pos.mpr ⟨s, hs⟩
          omega
        have hc₁' : S₁'.card = m 1 := by simp [S₁', hm1_1]
        have hd' : Disjoint S₀' S₁' := by
          rw [Finset.disjoint_right]
          intro x hx1 hx0
          have hxs : x = s := Finset.mem_singleton.mp hx1
          subst x
          rcases Finset.mem_insert.mp hx0 with hst | hEr
          · exact ht0 (hst ▸ hs)
          · exact (Finset.mem_erase.mp hEr).1 rfl
        have hle := hopt_d S₀' S₁' hc₀' hc₁' hd'
        have hs1 : ∑ x ∈ S₀', α x = α t + ∑ x ∈ S₀_d.erase s, α x := Finset.sum_insert ht_er
        have hs2 : ∑ x ∈ S₀_d, α x = α s + ∑ x ∈ S₀_d.erase s, α x :=
          (Finset.add_sum_erase S₀_d α hs).symm
        have ht1 : ∑ x ∈ S₁', β x = β s := by simp [S₁']
        have ht2 : ∑ x ∈ S₁_d, β x = β t := by rw [hS₁_eq_t]; simp
        rw [hs1, hs2, ht1, ht2] at hle
        linarith [hα_gt_D t htN]
  by_cases hp₁_d_ok : D ≤ p₁_d
  · exact exists_typeCount_efx0_disjoint_walrasian hw_nn (fun i => hpos i 2) m hcard₀_d hcard₁_d
      hdisj_d hp₀_d_ge (fun _ => hp₁_d_ok) hsurp_d hwal_d
  have hp₁_d_lt : p₁_d < D := lt_of_not_ge hp₁_d_ok
  -- Step 2: Top-2 `S₀` for `α` and top-1 `{a₁}` for `β`:
  have hk2_univ : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => (0 : ℤ) ≤ α i)).card := by
    have hEq : Finset.univ.filter (fun i : Fin 4 => (0 : ℤ) ≤ α i) = Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => le_of_lt (mul_pos (hpos i 0) (hσ_pos i)))
    rw [hEq]
    decide
  rcases exists_top_subset_threshold α 0 hk2_univ with ⟨S₀, hS₀_card, hS₀_ord, _⟩
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin 4)) β Finset.univ_nonempty with
    ⟨a₁, _, ha₁_max_u⟩
  have ha₁_max : ∀ j : Fin 4, β j ≤ β a₁ := fun j => ha₁_max_u j (Finset.mem_univ j)
  have ha₁A : a₁ ∈ A := by
    rcases hA_ne with ⟨a₀, ha₀A⟩
    by_contra ha₁_notA
    linarith [hβ_lt_D a₁ ha₁_notA, hβ_gt_D a₀ ha₀A, ha₁_max a₀]
  -- Every `s ∈ S₀` satisfies `D < α s` (`w s 2 < w s 0`) since `3 ≤ N₀.card` and `S₀.card = 2`:
  have hex_zN₀ : ∃ z ∈ N₀, z ∉ S₀ := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card hall; omega
  have hS₀_gt_D : ∀ s ∈ S₀, D < α s := by
    intro s hs
    rcases hex_zN₀ with ⟨z, hzN, hz_notS⟩
    exact lt_of_lt_of_le (hα_gt_D z hzN) (hS₀_ord s hs z hz_notS)
  -- If `a₁ ∉ S₀`, `SeparableWalrasian` (`Disjoint S₀ {a₁}`) solves `(2, 1, m 2)` immediately:
  by_cases ha₁S₀ : a₁ ∈ S₀
  · -- `a₁ ∈ S₀`: first establish the upper bound `W(S₀_d, S₁_d) < (∑ s ∈ S₀, α s) + D` whenever `p₁_d < D`
    -- or show `∀ u ∉ S₀, u ∉ A`!
    have hS₁_d_card1 : S₁_d.card = 1 := hcard₁_d.trans hm1_1
    rcases Finset.card_eq_one.mp hS₁_d_card1 with ⟨t_d, hS₁_d_eq⟩
    have ht_d_mem : t_d ∈ S₁_d := by rw [hS₁_d_eq]; simp
    have ht_d_not0 : t_d ∉ S₀_d := Finset.disjoint_right.mp hdisj_d ht_d_mem
    have hW_d_lt : (∑ s ∈ S₀_d, α s) + (∑ t ∈ S₁_d, β t) < (∑ s ∈ S₀, α s) + D := by
      have ht_sum : ∑ t ∈ S₁_d, β t = β t_d := by rw [hS₁_d_eq]; simp
      rw [ht_sum]
      rcases hp₁_both_d hS₀_d_ne hS₁_d_ne with ⟨t, ht, hEq⟩ | ⟨sStar, hsStar, t, ht, hEq⟩
      · have htt : t = t_d := Finset.mem_singleton.mp (hS₁_d_eq ▸ ht)
        subst t
        rcases Finset.card_eq_two.mp (hcard₀_d.trans hm0) with ⟨x₁, x₂, hx₁₂, hS₀_d_pair⟩
        have hsum_d : ∑ s ∈ S₀_d, α s = α x₁ + α x₂ := by rw [hS₀_d_pair, Finset.sum_pair hx₁₂]
        have htop2 := add_le_sum_top_two hS₀_card hS₀_ord hx₁₂
        linarith
      · have htt : t = t_d := Finset.mem_singleton.mp (hS₁_d_eq ▸ ht)
        subst t
        have hcard_er : (S₀_d.erase sStar).card = 1 := by
          rw [Finset.card_erase_of_mem hsStar]; omega
        rcases Finset.card_eq_one.mp hcard_er with ⟨sOther, hsOther_eq⟩
        have hsOther_er : sOther ∈ S₀_d.erase sStar := by rw [hsOther_eq]; simp
        have hsOther_ne_t : sOther ≠ t_d := fun h =>
          ht_d_not0 (h ▸ Finset.mem_of_mem_erase hsOther_er)
        have hsum_d : ∑ s ∈ S₀_d, α s = α sStar + α sOther := by
          rw [← Finset.add_sum_erase S₀_d α hsStar, hsOther_eq]; simp
        have htop2 := add_le_sum_top_two hS₀_card hS₀_ord hsOther_ne_t
        linarith
    -- Consequence 1: Every `u ∉ S₀` satisfies `u ∉ A` (`w u 1 < w u 2`)!
    have hu_notA : ∀ u : Fin 4, u ∉ S₀ → u ∉ A := by
      intro u hu_notS huA
      have hc₀' : S₀.card = m 0 := hS₀_card.trans hm0.symm
      have hc₁' : ({u} : Finset (Fin 4)).card = m 1 := by simp [hm1_1]
      have hd' : Disjoint S₀ ({u} : Finset (Fin 4)) := Finset.disjoint_singleton_right.mpr hu_notS
      have hle := hopt_d S₀ {u} hc₀' hc₁' hd'
      simp only [Finset.sum_singleton] at hle
      linarith [hβ_gt_D u huA]
    -- Write `S₀ = {a₁, s₂}` with `s₂ ≠ a₁`:
    have hcard_er0 : (S₀.erase a₁).card = 1 := by
      rw [Finset.card_erase_of_mem ha₁S₀, hS₀_card]
    rcases Finset.card_eq_one.mp hcard_er0 with ⟨s₂, hs₂_eq⟩
    have hs₂_er : s₂ ∈ S₀.erase a₁ := by rw [hs₂_eq]; simp
    have hs₂_ne_a₁ : s₂ ≠ a₁ := (Finset.mem_erase.mp hs₂_er).1
    have hs₂S₀ : s₂ ∈ S₀ := (Finset.mem_erase.mp hs₂_er).2
    have hS₀_sum : ∑ s ∈ S₀, α s = α a₁ + α s₂ := by
      rw [← Finset.add_sum_erase S₀ α ha₁S₀, hs₂_eq]; simp
    -- Consequence 2: `w s₂ 1 < w s₂ 0` (`β s₂ < α s₂`):
    have hs₂_10 : w s₂ 1 < w s₂ 0 := by
      by_contra hge
      have hne : w s₂ 0 ≠ w s₂ 1 := hstrict s₂ (by decide : (0 : Fin 3) ≠ 1)
      have h01 : w s₂ 0 < w s₂ 1 := lt_of_le_of_ne (le_of_not_gt hge) hne
      have hαβ : α s₂ < β s₂ := mul_lt_mul_of_pos_right h01 (hσ_pos s₂)
      rcases hex_zN₀ with ⟨z, hzN, hz_notS⟩
      have hz_ne_a₁ : z ≠ a₁ := fun h => hz_notS (h ▸ ha₁S₀)
      have hz_ne_s₂ : z ≠ s₂ := fun h => hz_notS (h ▸ hs₂S₀)
      let S₀' : Finset (Fin 4) := {a₁, z}
      have hc₀' : S₀'.card = m 0 := by
        rw [Finset.card_pair hz_ne_a₁.symm, hm0]
      have hc₁' : ({s₂} : Finset (Fin 4)).card = m 1 := by simp [hm1_1]
      have hd' : Disjoint S₀' ({s₂} : Finset (Fin 4)) := by
        rw [Finset.disjoint_singleton_right]
        simp [S₀', hs₂_ne_a₁, hz_ne_s₂.symm]
      have hle := hopt_d S₀' {s₂} hc₀' hc₁' hd'
      rw [Finset.sum_pair hz_ne_a₁.symm, Finset.sum_singleton] at hle
      linarith [hα_gt_D z hzN]
    -- Step 3: Run overlap water-filling of `m 2` copies of `2` over `P = [p₀ + p₁, p₀, 0, 0]`:
    let p₀ : ℤ := min (α a₁) (α s₂)
    let p₁ : ℤ := β a₁
    have hp₀_ge : D ≤ p₀ := le_min (le_of_lt (hS₀_gt_D a₁ ha₁S₀)) (le_of_lt (hS₀_gt_D s₂ hs₂S₀))
    have hp₁_ge : D ≤ p₁ := le_of_lt (hβ_gt_D a₁ ha₁A)
    have hS₀_in : ∀ s ∈ S₀, p₀ ≤ α s := by
      intro s hs
      by_cases hsa : s = a₁
      · subst s; exact min_le_left _ _
      · have hss₂ : s = s₂ := by
          have : s ∈ S₀.erase a₁ := Finset.mem_erase.mpr ⟨hsa, hs⟩
          rw [hs₂_eq] at this; exact Finset.mem_singleton.mp this
        subst s; exact min_le_right _ _
    have hS₀_out : ∀ j : Fin 4, j ∉ S₀ → α j ≤ p₀ := by
      intro j hj
      exact le_min (hS₀_ord a₁ ha₁S₀ j hj) (hS₀_ord s₂ hs₂S₀ j hj)
    let P : Fin 4 → ℤ := fun i => (if i ∈ S₀ then p₀ else 0) + (if i = a₁ then p₁ else 0)
    rcases exists_discrete_waterfill P hD_pos (m 2) with ⟨c, hc_sum, hc_inv⟩
    by_cases hcatch_u :
        c a₁ = 0 → ∀ i : Fin 4, i ≠ a₁ →
          w i 0 ≤ (if i ∈ S₀ then w i 0 else 0) + (c i : ℤ) * w i 2 ∧
          w i 1 ≤ (if i ∈ S₀ then w i 0 else 0) + (c i : ℤ) * w i 2
    · refine ⟨fun i k =>
          if k.val = 0 then (if i ∈ S₀ then 1 else 0)
          else if k.val = 1 then (if i = a₁ then 1 else 0)
          else c i, ?_,
        isTypeCountEFX0_of_singleton_overlap_waterfill hw_nn hσ_pos hσD ha₁S₀ hS₀_in hS₀_out
          hp₀_ge ha₁_max rfl hp₁_ge hc_inv hcatch_u,
        fun i => by dsimp only; split_ifs <;> omega⟩
      intro k
      fin_cases k
      · simpa using (by simp [hS₀_card, hm0] : (∑ i : Fin 4, if i ∈ S₀ then 1 else 0) = m 0)
      · simpa using (by simp [hm1_1] : (∑ i : Fin 4, if i = a₁ then 1 else 0) = m 1)
      · simpa using hc_sum
    · -- `c a₁ = 0` and some `uBad ≠ a₁` fails catch-up to `(1, 1, 0)`:
      push Not at hcatch_u
      rcases hcatch_u with ⟨hca₁_0, uBad, huBad_ne_a₁, huBad_fail⟩
      have huBad_notS₀ : uBad ∉ S₀ := by
        intro huS₀
        have hus₂ : uBad = s₂ := by
          have : uBad ∈ S₀.erase a₁ := Finset.mem_erase.mpr ⟨huBad_ne_a₁, huS₀⟩
          rw [hs₂_eq] at this; exact Finset.mem_singleton.mp this
        subst uBad
        have hnn2 : (0 : ℤ) ≤ (c s₂ : ℤ) * w s₂ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos s₂ 2))
        simp only [hs₂S₀, ↓reduceIte] at huBad_fail
        by_cases h1 : w s₂ 0 ≤ w s₂ 0 + (c s₂ : ℤ) * w s₂ 2
        · linarith [huBad_fail h1]
        · linarith
      simp only [huBad_notS₀, ↓reduceIte, zero_add] at huBad_fail
      have huBad_12 : w uBad 1 < w uBad 2 := by
        have hnotA := hu_notA uBad huBad_notS₀
        have hne : w uBad 1 ≠ w uBad 2 := hstrict uBad (by decide : (1 : Fin 3) ≠ 2)
        have hle : w uBad 1 ≤ w uBad 2 := by
          by_contra hgt; push Not at hgt
          exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ uBad, hgt⟩)
        exact lt_of_le_of_ne hle hne
      -- Show `(c uBad : ℤ) * w uBad 2 < w uBad 0`:
      have huBad_lt0 : (c uBad : ℤ) * w uBad 2 < w uBad 0 := by
        by_contra hge0; push Not at hge0
        have hlt1 := huBad_fail hge0
        have hc_pos : 1 ≤ c uBad := by
          by_contra hc0
          have h0 : c uBad = 0 := by omega
          rw [h0] at hge0; simp at hge0; linarith [hpos uBad 0]
        have hge1 : w uBad 2 ≤ (c uBad : ℤ) * w uBad 2 := by
          have : (1 : ℤ) ≤ (c uBad : ℤ) := by omega
          nlinarith [hpos uBad 2]
        linarith
      have hcu_D_lt : (c uBad : ℤ) * D < α uBad := by
        have hm := mul_lt_mul_of_pos_right huBad_lt0 (hσ_pos uBad)
        rwa [mul_assoc, hσD uBad] at hm
      -- Hence `c s₂ = 0` as well!
      have hcs₂_0 : c s₂ = 0 := by
        by_contra hcs₂_pos
        have h1 : 1 ≤ c s₂ := by omega
        have hw_us := hc_inv uBad s₂ h1
        have hPs₂ : P s₂ = p₀ := by simp [P, hs₂S₀, hs₂_ne_a₁]
        have hPu : P uBad = 0 := by simp [P, huBad_notS₀, huBad_ne_a₁]
        rw [hPs₂, hPu, zero_add] at hw_us
        have hnn : (0 : ℤ) ≤ ((c s₂ - 1 : ℕ) : ℤ) * D :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
        linarith [hS₀_out uBad huBad_notS₀]
      -- Identify the fourth agent `uOther`:
      have hcompl_card : (((Finset.univ : Finset (Fin 4)) \ S₀).erase uBad).card = 1 := by
        have hu_mem : uBad ∈ (Finset.univ : Finset (Fin 4)) \ S₀ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ uBad, huBad_notS₀⟩
        rw [Finset.card_erase_of_mem hu_mem, Finset.card_sdiff_of_subset (Finset.subset_univ S₀),
          hS₀_card]
        simp
      rcases Finset.card_eq_one.mp hcompl_card with ⟨uOther, huOther_eq⟩
      have huOther_er : uOther ∈ ((Finset.univ : Finset (Fin 4)) \ S₀).erase uBad := by
        rw [huOther_eq]; simp
      have huOther_ne_bad : uOther ≠ uBad := (Finset.mem_erase.mp huOther_er).1
      have huOther_notS₀ : uOther ∉ S₀ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp huOther_er).2).2
      have huOther_ne_a₁ : uOther ≠ a₁ := fun h => huOther_notS₀ (h ▸ ha₁S₀)
      have huOther_ne_s₂ : uOther ≠ s₂ := fun h => huOther_notS₀ (h ▸ hs₂S₀)
      have huBad_ne_s₂ : uBad ≠ s₂ := fun h => huBad_notS₀ (h ▸ hs₂S₀)
      have huOther_12 : w uOther 1 < w uOther 2 := by
        have hnotA := hu_notA uOther huOther_notS₀
        have hne : w uOther 1 ≠ w uOther 2 := hstrict uOther (by decide : (1 : Fin 3) ≠ 2)
        have hle : w uOther 1 ≤ w uOther 2 := by
          by_contra hgt; push Not at hgt
          exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ uOther, hgt⟩)
        exact lt_of_le_of_ne hle hne
      -- Partition of `Fin 4` into `{a₁, s₂, uBad, uOther}` gives `c uBad + c uOther = m 2` and `m 2 / 2 ≤ c uBad`:
      have huniv_4 : ∀ i : Fin 4, i = a₁ ∨ i = s₂ ∨ i = uBad ∨ i = uOther := by
        intro i
        by_cases hiS : i ∈ S₀
        · by_cases hia : i = a₁
          · exact Or.inl hia
          · have : i ∈ S₀.erase a₁ := Finset.mem_erase.mpr ⟨hia, hiS⟩
            rw [hs₂_eq] at this
            exact Or.inr (Or.inl (Finset.mem_singleton.mp this))
        · by_cases hib : i = uBad
          · exact Or.inr (Or.inr (Or.inl hib))
          · have : i ∈ ((Finset.univ : Finset (Fin 4)) \ S₀).erase uBad :=
              Finset.mem_erase.mpr ⟨hib, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩⟩
            rw [huOther_eq] at this
            exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp this)))
      have hc_two_sum : c uBad + c uOther = m 2 := by
        rw [← hc_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁)]
        have hs₂_m1 : s₂ ∈ (Finset.univ : Finset (Fin 4)).erase a₁ :=
          Finset.mem_erase.mpr ⟨hs₂_ne_a₁, Finset.mem_univ s₂⟩
        rw [← Finset.add_sum_erase _ _ hs₂_m1]
        have hub_m2 : uBad ∈ ((Finset.univ : Finset (Fin 4)).erase a₁).erase s₂ :=
          Finset.mem_erase.mpr ⟨huBad_ne_s₂, Finset.mem_erase.mpr ⟨huBad_ne_a₁, Finset.mem_univ uBad⟩⟩
        rw [← Finset.add_sum_erase _ _ hub_m2]
        have her3_eq : (((Finset.univ : Finset (Fin 4)).erase a₁).erase s₂).erase uBad = {uOther} := by
          ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2, h3⟩
            rcases huniv_4 i with rfl | rfl | rfl | rfl <;> [exact False.elim (h3 rfl);
              exact False.elim (h2 rfl); exact False.elim (h1 rfl); rfl]
          · rintro rfl; exact ⟨huOther_ne_bad, huOther_ne_s₂, huOther_ne_a₁⟩
        rw [her3_eq, Finset.sum_singleton, hca₁_0, hcs₂_0]
        omega
      have hcOther_le : c uOther ≤ c uBad + 1 := by
        by_cases hco : 1 ≤ c uOther
        · have hw_uo := hc_inv uBad uOther hco
          have hP1 : P uOther = 0 := by simp [P, huOther_notS₀, huOther_ne_a₁]
          have hP2 : P uBad = 0 := by simp [P, huBad_notS₀, huBad_ne_a₁]
          rw [hP1, hP2, zero_add, zero_add] at hw_uo
          have hle_z := le_of_mul_le_mul_right hw_uo hD_pos
          omega
        · omega
      let k₁ : ℕ := m 2 / 2
      let k₂ : ℕ := m 2 - k₁
      have hk1_pos : 1 ≤ k₁ := by dsimp only [k₁]; omega
      have hk1_le_cu : k₁ ≤ c uBad := by dsimp only [k₁]; omega
      have hk1_D_lt_u : (k₁ : ℤ) * D < α uBad := by
        have hle : (k₁ : ℤ) * D ≤ (c uBad : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk1_le_cu) (le_of_lt hD_pos)
        linarith
      -- Every `s ∈ {a₁, s₂, uBad}` satisfies `(k₁ : ℤ) * w s 2 < w s 0`:
      have hk1_lt_s : ∀ s : Fin 4, (s = a₁ ∨ s = s₂ ∨ s = uBad) → (k₁ : ℤ) * w s 2 < w s 0 := by
        intro s hs
        have hα_gt : (k₁ : ℤ) * D < α s := by
          rcases hs with h | h | h <;> rw [h]
          · exact lt_of_lt_of_le hk1_D_lt_u (le_trans (hS₀_out uBad huBad_notS₀) (hS₀_in a₁ ha₁S₀))
          · exact lt_of_lt_of_le hk1_D_lt_u (le_trans (hS₀_out uBad huBad_notS₀) (hS₀_in s₂ hs₂S₀))
          · exact hk1_D_lt_u
        rw [← hσD s, ← mul_assoc] at hα_gt
        exact lt_of_mul_lt_mul_right hα_gt (le_of_lt (hσ_pos s))
      -- Also `w s₂ 1 + ((k₁ - 1 : ℕ) : ℤ) * w s₂ 2 ≤ w s₂ 0` holds ALWAYS (whether `s₂ ∈ A` or `s₂ ∉ A`!):
      have hs₂_froz2 : w s₂ 1 + ((k₁ - 1 : ℕ) : ℤ) * w s₂ 2 ≤ w s₂ 0 := by
        by_cases hs₂A : s₂ ∈ A
        · -- Top-2 cross-inequality: compare `(S₀_d, S₁_d)` against `({a₁, uBad}, {s₂})`!
          let S₀' : Finset (Fin 4) := {a₁, uBad}
          have hc₀' : S₀'.card = m 0 := by rw [Finset.card_pair huBad_ne_a₁.symm, hm0]
          have hc₁' : ({s₂} : Finset (Fin 4)).card = m 1 := by simp [hm1_1]
          have hd' : Disjoint S₀' ({s₂} : Finset (Fin 4)) := by
            rw [Finset.disjoint_singleton_right]
            simp [S₀', hs₂_ne_a₁, huBad_ne_s₂.symm]
          have hle := hopt_d S₀' {s₂} hc₀' hc₁' hd'
          rw [Finset.sum_pair huBad_ne_a₁.symm, Finset.sum_singleton] at hle
          -- `α a₁ + α uBad + β s₂ ≤ W_d < α a₁ + α s₂ + D`, and `k₁ * D < α uBad`:
          have hsub1 : ((k₁ - 1 : ℕ) : ℤ) * D = (k₁ : ℤ) * D - D := by
            have : ((k₁ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - 1 := by omega
            rw [this, sub_mul, one_mul]
          have hmul : (w s₂ 1 + ((k₁ - 1 : ℕ) : ℤ) * w s₂ 2) * σ s₂ ≤ w s₂ 0 * σ s₂ := by
            rw [add_mul, mul_assoc, hσD s₂, hsub1]
            dsimp only [α, β] at hle hW_d_lt hS₀_sum hk1_D_lt_u
            linarith
          exact le_of_mul_le_mul_right hmul (hσ_pos s₂)
        · -- `s₂ ∉ A`: `w s₂ 1 < w s₂ 2`, so `w s₂ 1 + (k₁ - 1) * w s₂ 2 < k₁ * w s₂ 2 < w s₂ 0`!
          have hs₂_12 : w s₂ 1 < w s₂ 2 := by
            have hne : w s₂ 1 ≠ w s₂ 2 := hstrict s₂ (by decide : (1 : Fin 3) ≠ 2)
            have hle : w s₂ 1 ≤ w s₂ 2 := by
              by_contra hgt; push Not at hgt
              exact hs₂A (Finset.mem_filter.mpr ⟨Finset.mem_univ s₂, hgt⟩)
            exact lt_of_le_of_ne hle hne
          have hsub1 : ((k₁ - 1 : ℕ) : ℤ) * w s₂ 2 = (k₁ : ℤ) * w s₂ 2 - w s₂ 2 := by
            have : ((k₁ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - 1 := by omega
            rw [this, sub_mul, one_mul]
          linarith [hk1_lt_s s₂ (Or.inr (Or.inl rfl))]
      -- Also `w uBad 1 + ((k₁ - 1 : ℕ) : ℤ) * w uBad 2 ≤ w uBad 0` holds since `w uBad 1 < w uBad 2`!
      have huBad_froz2 : w uBad 1 + ((k₁ - 1 : ℕ) : ℤ) * w uBad 2 ≤ w uBad 0 := by
        have hsub1 : ((k₁ - 1 : ℕ) : ℤ) * w uBad 2 = (k₁ : ℤ) * w uBad 2 - w uBad 2 := by
          have : ((k₁ - 1 : ℕ) : ℤ) = (k₁ : ℤ) - 1 := by omega
          rw [this, sub_mul, one_mul]
        linarith [hk1_lt_s uBad (Or.inr (Or.inr rfl)), huBad_12]
      -- Freeze `{s₂, uBad}` at `[1,0,0], [1,0,0]`, give `a₁` `[0, 1, k₁]`, and `uOther` `[0, 0, k₂]`!
      exact exists_two_zeros_balanced_frozen_pair (k₁ := k₁) (k₂ := k₂) hpos hm0 hm1_1 hk1_pos
        (by dsimp only [k₂]; dsimp only [k₁]; omega)
        (by dsimp only [k₂]; dsimp only [k₁]; omega)
        (by dsimp only [k₂]; dsimp only [k₁]; omega)
        huOther_ne_a₁.symm huOther_12 (fun s hs1 hs2 => by
          rcases huniv_4 s with rfl | rfl | rfl | rfl
          · exact False.elim (hs1 rfl)
          · exact ⟨le_of_lt (hk1_lt_s s (Or.inr (Or.inl rfl))), hs₂_froz2⟩
          · exact ⟨le_of_lt (hk1_lt_s s (Or.inr (Or.inr rfl))), huBad_froz2⟩
          · exact False.elim (hs2 rfl))
  · -- `a₁ ∉ S₀`: `Disjoint S₀ {a₁}`!
    refine exists_typeCount_efx0_separable_walrasian_disjoint hw_nn (fun i => hpos i 2) m
      (S₀ := S₀) (S₁ := {a₁}) (hS₀_card.trans hm0.symm) (by simp [hm1_1])
      (Finset.disjoint_singleton_right.mpr ha₁S₀)
      (fun s hs j hj => hS₀_ord s hs j hj)
      (fun s hs => le_of_lt (hα_lt_D_not s (le_of_lt (hS₀_gt_D s hs))))
      (fun s hs j _ => by
        have hsa : s = a₁ := Finset.mem_singleton.mp hs
        subst s; exact ha₁_max j)
      (fun s hs => by
        have hsa : s = a₁ := Finset.mem_singleton.mp hs
        subst s; exact le_of_lt (Finset.mem_filter.mp ha₁A).2)

/-- **Symmetric Unconditional `m 0 = 2`, `min (m 1) (m 2) ≤ 1` Complete `EFX₀` Theorem**:
Whenever `m 0 = 2 < |N₀|`, `max_worst ≤ 2`, and `m 1 ≤ 1 ∨ m 2 ≤ 1`, a complete
`IsTypeCountEFX0 w` allocation of `m` exists unconditionally. -/
theorem exists_typeCount_efx0_two_zeros_min_subfav_le_one
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 2)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hmin : m 1 ≤ 1 ∨ m 2 ≤ 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x ∧ (∀ i : Fin 4, x i 0 ≤ 1) := by
  rcases hmin with hm1 | hm2
  · exact exists_typeCount_efx0_two_zeros_m1_le_one hpos hstrict hmw hm0 hm0_lt hm1
  · let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
    have hsw_inj : Function.Injective sw := fun a b h => by
      have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
    let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
    let m' : Fin 3 → ℕ := fun k => m (sw k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
    have hstrict' : IsStrictTypeOrder w' := fun i _ _ hab heq =>
      hstrict i (fun h => hab (hsw_inj h)) heq
    have hmw' : ∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)).card ≤ 2 := by
      intro c
      have heq : (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)) =
          (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i (sw c) ≤ w i k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w']
        constructor
        · intro h k; simpa [hsw_inv k] using h (sw k)
        · intro h k; exact h (sw k)
      rw [heq]; exact hmw (sw c)
    have hN₀_eq : (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
        (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)) := by
      ext i; simp [w', sw, and_comm]
    rcases exists_typeCount_efx0_two_zeros_m1_le_one hpos' hstrict' hmw' (m := m') hm0
      (by rw [hN₀_eq]; exact hm0_lt) hm2 with ⟨x', hx'_alloc, hx'_efx, hx'_le1⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k => x' i (sw k)
    have hx_val : ∀ i j : Fin 4, typeVal (w i) (x j) = typeVal (w' i) (x' j) := by
      intro i j; rw [typeVal_fin3, typeVal_fin3]; simp [w', x, sw]; ring
    refine ⟨x, ?_, ?_, fun i => by simpa [x, sw] using hx'_le1 i⟩
    · intro k; have h := hx'_alloc (sw k); fin_cases k <;> simpa [x, m', sw] using h
    · intro i j k hxk
      rw [hx_val i j, hx_val i i]
      simpa [w', hsw_inv k] using hx'_efx i j (sw k) hxk

end TwoZerosScarceSubfav

end TruthMines.AdditiveEFX
