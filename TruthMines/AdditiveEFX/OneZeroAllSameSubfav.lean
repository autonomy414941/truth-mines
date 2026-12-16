/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.FrozenCoalitionReduction
public import TruthMines.AdditiveEFX.OneZeroScarceSubfav

/-!
# `m₀ = 1` Universal Post-Peeling Dichotomy, All-Same Sub-Favorite Closure, and Max-`q*` Reduction

This module establishes three load-bearing components for closing `m 0 = 1` across arbitrary
multiplicity pairs `(m 1, m 2) ∈ ℕ²` on four agents (`Fin 4`):

1. **Universal `m₀ = 1` Post-Peeling Catch-Up Dichotomy (`one_zero_catch_dichotomy`)**:
   For *any* finite nonempty agent set `ι`, strictly positive valuations `w`, `m 0 = 1`, and *any*
   complete `IsTypeCountEFX0 w` allocation `y` of `m`, either `y` satisfies the 1-step sub-favorite
   catch-up bound `∀ i j, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)`, or the
   unique type-`0` holder `s₀` holds the pure singleton `(1, 0, 0)` and some agent `iStar ≠ s₀` in
   `N₀` satisfies
   `(m 1 : ℤ) * w iStar 1 + (m 2 : ℤ) * w iStar 2 + max (w iStar 1) (w iStar 2) < (|ι| - 1) * w iStar 0`.
2. **Unconditional All-Same Sub-Favorite Closure (`exists_typeCount_efx0_one_zero_all_same_subfav`)**:
   Whenever all four agents share the same preference between types `1` and `2`
   (`(|A|, |B|) ∈ {(4, 0), (0, 4)}`), downward induction on the type-`1` peeling depth
   `q` from `m 1 / 4` down to `0` using `exists_seller_optimal_waterfill_bundle` on the equitable
   base `[(1, 0, 0), (0, d₁, 0), (0, d₂, 0), (0, d₃, 0)]` produces a complete `IsTypeCountEFX0 w`
   allocation of `m`.
3. **Maximum-`q*` Mixed Low-Surplus Reduction (`one_zero_reduces_to_low_surplus_mixed`)**:
   Eliminates post-peeling `hcatch` across all remaining `m 0 = 1` profiles (`1 ≤ |A| ≤ 3`),
   reducing complete `IsTypeCountEFX0 w` existence to finding an *un-lifted* (`q = 0`) allocation
   of `(1, M₁, M₂)` under `|A| ≤ M₁`, `|B| ≤ M₂`, unfreezability, and Low-Surplus
   `∃ z* ∈ N₀, (M₁ - |A|) * w z* 1 + (M₂ - |B|) * w z* 2 + max (w z* 1) (w z* 2) < 3 * w z* 0`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section OneZeroAllSameSubfav

/-- **Universal `m₀ = 1` Post-Peeling Catch-Up Dichotomy**:
For any finite nonempty agent set `ι`, strictly positive valuations `w : ι → Fin 3 → ℤ`, `m 0 = 1`,
and any complete `IsTypeCountEFX0 w` allocation `y` of `m`, either `y` satisfies the sub-favorite
lifting catch-up bound across all `(i, j)`, or there exist `s₀ iStar : ι` with `iStar ≠ s₀`,
`y s₀ = (1, 0, 0)`, `w iStar 1 < w iStar 0 ∧ w iStar 2 < w iStar 0`,
`typeVal (w iStar) (y iStar) + max (w iStar 1) (w iStar 2) < w iStar 0`, and
`(m 1 : ℤ) * w iStar 1 + (m 2 : ℤ) * w iStar 2 + max (w iStar 1) (w iStar 2) <
  ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0`. -/
theorem one_zero_catch_dichotomy
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hm0 : m 0 = 1)
    {y : ι → Fin 3 → ℕ}
    (hy_alloc : IsTypeCountAlloc m y)
    (hy_efx : IsTypeCountEFX0 w y) :
    (∀ i j : ι, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) ∨
    (∃ s₀ iStar : ι,
      iStar ≠ s₀ ∧
      y s₀ 0 = 1 ∧ y s₀ 1 = 0 ∧ y s₀ 2 = 0 ∧
      w iStar 1 < w iStar 0 ∧ w iStar 2 < w iStar 0 ∧
      typeVal (w iStar) (y iStar) + max (w iStar 1) (w iStar 2) < w iStar 0 ∧
      (m 1 : ℤ) * w iStar 1 + (m 2 : ℤ) * w iStar 2 + max (w iStar 1) (w iStar 2) <
        ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0) := by
  by_cases hcatch : ∀ i j : ι, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)
  · exact Or.inl hcatch
  push Not at hcatch
  rcases hcatch with ⟨iStar, s₀, hviol⟩
  have hw_nn : ∀ k : Fin 3, 0 ≤ w iStar k := fun k => le_of_lt (hpos iStar k)
  have hmax1 : w iStar 1 ≤ max (w iStar 1) (w iStar 2) := le_max_left _ _
  have hmax2 : w iStar 2 ≤ max (w iStar 1) (w iStar 2) := le_max_right _ _
  have hmax_pos : 0 < max (w iStar 1) (w iStar 2) := lt_of_lt_of_le (hpos iStar 1) hmax1
  have hys₀_1 : y s₀ 1 = 0 := by
    by_contra hne
    have h1 : 1 ≤ y s₀ 1 := by omega
    linarith [hy_efx iStar s₀ 1 h1]
  have hys₀_2 : y s₀ 2 = 0 := by
    by_contra hne
    have h1 : 1 ≤ y s₀ 2 := by omega
    linarith [hy_efx iStar s₀ 2 h1]
  have hsum0 : (∑ l : ι, y l 0) = 1 := (hy_alloc 0).trans hm0
  have hys₀_0_pos : 1 ≤ y s₀ 0 := by
    by_contra h0
    have hz : y s₀ 0 = 0 := by omega
    have hv0 : typeVal (w iStar) (y s₀) = 0 := by
      rw [typeVal_fin3, hz, hys₀_1, hys₀_2]; simp
    linarith [typeVal_nonneg hw_nn (y iStar)]
  have hys₀_le1 : y s₀ 0 ≤ 1 := by
    have hle := Finset.single_le_sum (f := fun l : ι => y l 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s₀)
    omega
  have hys₀_0 : y s₀ 0 = 1 := by omega
  have hy_other_0 : ∀ j : ι, j ≠ s₀ → y j 0 = 0 := by
    intro j hj
    have hadd := Finset.add_sum_erase (Finset.univ : Finset ι) (fun l => y l 0) (Finset.mem_univ s₀)
    rw [hys₀_0, hsum0] at hadd
    have hsum_er : ∑ l ∈ (Finset.univ : Finset ι).erase s₀, y l 0 = 0 := by omega
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum_er j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hval_s₀ : typeVal (w iStar) (y s₀) = w iStar 0 := by
    rw [typeVal_fin3, hys₀_0, hys₀_1, hys₀_2]; simp
  have hiStar_lt : typeVal (w iStar) (y iStar) + max (w iStar 1) (w iStar 2) < w iStar 0 := by
    linarith
  have hiStar_ne : iStar ≠ s₀ := by
    intro hEq; subst hEq; linarith
  have hiStar_val_nn : 0 ≤ typeVal (w iStar) (y iStar) := typeVal_nonneg hw_nn (y iStar)
  have hw10 : w iStar 1 < w iStar 0 := by linarith
  have hw20 : w iStar 2 < w iStar 0 := by linarith
  have hcard_ge2 : 2 ≤ Fintype.card ι := by
    have hsub : ({iStar, s₀} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hiStar_ne, Finset.card_univ] at hc
    exact hc
  -- Every `j ∉ {s₀, iStar}` satisfies `typeVal (w iStar) (y j) ≤ w iStar 0`:
  have hother_le : ∀ j ∈ ((Finset.univ : Finset ι).erase s₀).erase iStar,
      typeVal (w iStar) (y j) ≤ w iStar 0 := by
    intro j hj
    have hj_ne_s₀ : j ≠ s₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
    by_cases hj1 : 1 ≤ y j 1
    · linarith [hy_efx iStar j 1 hj1]
    · by_cases hj2 : 1 ≤ y j 2
      · linarith [hy_efx iStar j 2 hj2]
      · have h0 : y j 0 = 0 := hy_other_0 j hj_ne_s₀
        have h10 : y j 1 = 0 := by omega
        have h20 : y j 2 = 0 := by omega
        have hv0 : typeVal (w iStar) (y j) = 0 := by
          rw [typeVal_fin3, h0, h10, h20]; simp
        linarith [hpos iStar 0]
  have hsum_er2_le :
      ∑ j ∈ ((Finset.univ : Finset ι).erase s₀).erase iStar, typeVal (w iStar) (y j) ≤
        ((Fintype.card ι - 2 : ℕ) : ℤ) * w iStar 0 := by
    have hle := Finset.sum_le_sum hother_le
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard_er2 : (((Finset.univ : Finset ι).erase s₀).erase iStar).card = Fintype.card ι - 2 := by
      have hi_mem : iStar ∈ (Finset.univ : Finset ι).erase s₀ :=
        Finset.mem_erase.mpr ⟨hiStar_ne, Finset.mem_univ iStar⟩
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ s₀),
        Finset.card_univ]
      omega
    rwa [hcard_er2] at hle
  have hsum_er1 :
      ∑ j ∈ (Finset.univ : Finset ι).erase s₀, typeVal (w iStar) (y j) =
        typeVal (w iStar) (y iStar) +
          ∑ j ∈ ((Finset.univ : Finset ι).erase s₀).erase iStar, typeVal (w iStar) (y j) :=
    (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hiStar_ne, Finset.mem_univ iStar⟩)).symm
  have hsum_lhs :
      ∑ j ∈ (Finset.univ : Finset ι).erase s₀, typeVal (w iStar) (y j) =
        (m 1 : ℤ) * w iStar 1 + (m 2 : ℤ) * w iStar 2 := by
    have hexp : ∀ j ∈ (Finset.univ : Finset ι).erase s₀,
        typeVal (w iStar) (y j) = (y j 1 : ℤ) * w iStar 1 + (y j 2 : ℤ) * w iStar 2 := by
      intro j hj
      rw [typeVal_fin3, hy_other_0 j (Finset.mem_erase.mp hj).1]
      simp
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hs1 : (∑ j ∈ (Finset.univ : Finset ι).erase s₀, (y j 1 : ℤ)) = (m 1 : ℤ) := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset ι) (fun j => (y j 1 : ℤ))
        (Finset.mem_univ s₀)
      rw [hys₀_1] at hadd
      simp only [Nat.cast_zero, zero_add] at hadd
      rw [hadd, ← Nat.cast_sum, hy_alloc 1]
    have hs2 : (∑ j ∈ (Finset.univ : Finset ι).erase s₀, (y j 2 : ℤ)) = (m 2 : ℤ) := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset ι) (fun j => (y j 2 : ℤ))
        (Finset.mem_univ s₀)
      rw [hys₀_2] at hadd
      simp only [Nat.cast_zero, zero_add] at hadd
      rw [hadd, ← Nat.cast_sum, hy_alloc 2]
    rw [hs1, hs2]
  have hcard_cast : ((Fintype.card ι - 1 : ℕ) : ℤ) * w iStar 0 =
      w iStar 0 + ((Fintype.card ι - 2 : ℕ) : ℤ) * w iStar 0 := by
    have : ((Fintype.card ι - 1 : ℕ) : ℤ) = 1 + ((Fintype.card ι - 2 : ℕ) : ℤ) := by omega
    rw [this, add_mul, one_mul]
  exact Or.inr ⟨s₀, iStar, hiStar_ne, hys₀_0, hys₀_1, hys₀_2, hw10, hw20, hiStar_lt, by linarith⟩

/-- Equitable 4-bundle base family for `(1, M₁, 0)` on `Fin 4`:
index `0` holds `(1, 0, 0)`, and indices `1, 2, 3` divide `M₁` copies of type `1` equitably into
`M₁ / 3 + [l - 1 < M₁ % 3]`. -/
private def oneZeroEquitBase (M₁ : ℕ) (l : Fin 4) (g : Fin 3) : ℕ :=
  if l = 0 then (if g = 0 then 1 else 0)
  else if g = 1 then M₁ / 3 + (if l.val - 1 < M₁ % 3 then 1 else 0)
  else 0

private theorem sum_oneZeroEquitBase (M₁ : ℕ) (g : Fin 3) :
    (∑ l : Fin 4, oneZeroEquitBase M₁ l g) =
      if g = 0 then 1 else if g = 1 then M₁ else 0 := by
  have hrem : M₁ % 3 = 0 ∨ M₁ % 3 = 1 ∨ M₁ % 3 = 2 := by omega
  rw [Fin.sum_univ_four]
  rcases hrem with h0 | h1 | h2
  · fin_cases g
    · simp [oneZeroEquitBase]
    · simp [oneZeroEquitBase, h0]; omega
    · simp [oneZeroEquitBase]
  · fin_cases g
    · simp [oneZeroEquitBase]
    · simp [oneZeroEquitBase, h1]; omega
    · simp [oneZeroEquitBase]
  · fin_cases g
    · simp [oneZeroEquitBase]
    · simp [oneZeroEquitBase, h2]; omega
    · simp [oneZeroEquitBase]

private theorem oneZeroEquitBase_bounds (M₁ : ℕ) {l : Fin 4} (hl : l ≠ 0) :
    oneZeroEquitBase M₁ l 0 = 0 ∧
    oneZeroEquitBase M₁ l 2 = 0 ∧
    M₁ / 3 ≤ oneZeroEquitBase M₁ l 1 ∧
    oneZeroEquitBase M₁ l 1 ≤ (M₁ + 2) / 3 := by
  have hrem : M₁ % 3 = 0 ∨ M₁ % 3 = 1 ∨ M₁ % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2 <;> fin_cases l
  · exact False.elim (hl rfl)
  · simp [oneZeroEquitBase, h0]; omega
  · simp [oneZeroEquitBase, h0]; omega
  · simp [oneZeroEquitBase, h0]; omega
  · exact False.elim (hl rfl)
  · simp [oneZeroEquitBase, h1]; omega
  · simp [oneZeroEquitBase, h1]; omega
  · simp [oneZeroEquitBase, h1]; omega
  · exact False.elim (hl rfl)
  · simp [oneZeroEquitBase, h2]; omega
  · simp [oneZeroEquitBase, h2]; omega
  · simp [oneZeroEquitBase, h2]; omega

private theorem oneZeroEquitBase_eq_hi_mod0 {M1p M₁ : ℕ} (hM : M₁ = M1p + 4) (hr : M1p % 3 = 0)
    {l : Fin 4} (hl : l ≠ 0) (heq : oneZeroEquitBase M₁ l 1 = M1p / 3 + 2) : l = 1 := by
  have hm : M₁ % 3 = 1 := by omega
  have hd : M₁ / 3 = M1p / 3 + 1 := by omega
  fin_cases l
  · exact False.elim (hl rfl)
  · rfl
  · exfalso; simp [oneZeroEquitBase, hm, hd] at heq
  · exfalso; simp [oneZeroEquitBase, hm, hd] at heq

private theorem oneZeroEquitBase_eq_lo_mod2 {M1p : ℕ} (hr : M1p % 3 = 2)
    {l : Fin 4} (hl : l ≠ 0) (heq : oneZeroEquitBase M1p l 1 = M1p / 3) : l = 3 := by
  fin_cases l
  · exact False.elim (hl rfl)
  · exfalso; simp [oneZeroEquitBase, hr] at heq
  · exfalso; simp [oneZeroEquitBase, hr] at heq
  · rfl

private theorem oneZeroEquitBase_one_mod1 {M1p : ℕ} (hr : M1p % 3 = 1) :
    oneZeroEquitBase M1p 1 1 = M1p / 3 + 1 := by
  simp [oneZeroEquitBase, hr]

private theorem oneZeroEquitBase_three_add4_mod1 {M1p M₁ : ℕ} (hM : M₁ = M1p + 4) (hr : M1p % 3 = 1) :
    oneZeroEquitBase M₁ 3 1 = M1p / 3 + 1 := by
  have hm : M₁ % 3 = 2 := by omega
  have hd : M₁ / 3 = M1p / 3 + 1 := by omega
  simp [oneZeroEquitBase, hm, hd]

private theorem oneZeroEquitBase_eq_lo_add4_mod1 {M1p M₁ : ℕ} (hM : M₁ = M1p + 4) (hr : M1p % 3 = 1)
    {l : Fin 4} (hl : l ≠ 0) (heq : oneZeroEquitBase M₁ l 1 = M1p / 3 + 1) : l = 3 := by
  have hm : M₁ % 3 = 2 := by omega
  have hd : M₁ / 3 = M1p / 3 + 1 := by omega
  fin_cases l
  · exact False.elim (hl rfl)
  · exfalso; simp [oneZeroEquitBase, hm, hd] at heq
  · exfalso; simp [oneZeroEquitBase, hm, hd] at heq
  · rfl

/-- 2-swap optimality inequality for any maximizer of `∑ i, v i i`. -/
private theorem two_swap_le_of_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ι → ℤ}
    (hmax : ∀ τ : Equiv.Perm ι, (∑ x : ι, v x (τ x)) ≤ ∑ x : ι, v x x)
    {i j : ι} (hne : i ≠ j) :
    v i j + v j i ≤ v i i + v j j := by
  let τ : Equiv.Perm ι := Equiv.swap i j
  have htot : 0 ≤ ∑ x : ι, (v x x - v x (τ x)) := by
    rw [Finset.sum_sub_distrib]; linarith [hmax τ]
  have hsub : (∑ x : ι, (v x x - v x (τ x))) =
      ∑ x ∈ ({i, j} : Finset ι), (v x x - v x (τ x)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hfix : τ x = x := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
    simp [hfix]
  rw [hsub, Finset.sum_pair hne] at htot
  simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right] at htot
  linarith

/-- 3-cycle optimality inequality `i₁ → i₂ → i₃ → i₁` for any maximizer of `∑ i, v i i`. -/
private theorem three_cycle_le_of_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ι → ℤ}
    (hmax : ∀ τ : Equiv.Perm ι, (∑ x : ι, v x (τ x)) ≤ ∑ x : ι, v x x)
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    v i₁ i₂ + v i₂ i₃ + v i₃ i₁ ≤ v i₁ i₁ + v i₂ i₂ + v i₃ i₃ := by
  let τ : Equiv.Perm ι := (Equiv.swap i₁ i₂).trans (Equiv.swap i₁ i₃)
  have hτ1 : τ i₁ = i₂ := by
    simp [τ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h12.symm h23]
  have hτ2 : τ i₂ = i₃ := by
    simp [τ, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hτ3 : τ i₃ = i₁ := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm, Equiv.swap_apply_right]
  have htot : 0 ≤ ∑ x : ι, (v x x - v x (τ x)) := by
    rw [Finset.sum_sub_distrib]; linarith [hmax τ]
  let S3 : Finset ι := insert i₁ ({i₂, i₃} : Finset ι)
  have hsub : (∑ x : ι, (v x x - v x (τ x))) = ∑ x ∈ S3, (v x x - v x (τ x)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S3) (fun x _ hx => ?_)
    simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hfix : τ x = x := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.2]
    simp [hfix]
  have hnot1 : i₁ ∉ ({i₂, i₃} : Finset ι) := by simp [h12, h13]
  rw [hsub] at htot
  dsimp [S3] at htot
  rw [Finset.sum_insert hnot1, Finset.sum_pair h23, hτ1, hτ2, hτ3] at htot
  linarith

/-- Lower bound on `sellerOptWalkCost v rest u` along any tail walk `u :: rest` disjoint from `s₀`
when all non-`s₀` bundles have type-`1` sizes in `{k + 1, k + 2}` ordered monotonically by `W`. -/
private theorem tailCost_le_sellerOptWalkCost
    {v : Fin 4 → Fin 4 → ℤ} {W : Fin 4 → ℤ} {d : Fin 4 → ℕ}
    {s₀ : Fin 4} {k : ℕ} {W_all W_hi : ℤ}
    (hv_eq : ∀ a l : Fin 4, l ≠ s₀ → v a l = (d l : ℤ) * W a)
    (hd_vals : ∀ l : Fin 4, l ≠ s₀ → d l = k + 1 ∨ d l = k + 2)
    (hWall : ∀ l : Fin 4, l ≠ s₀ → W_all ≤ W l)
    (hWhi : ∀ l : Fin 4, l ≠ s₀ → d l = k + 2 → W_hi ≤ W l)
    (hcross : ∀ l : Fin 4, l ≠ s₀ → d l = k + 1 →
      (∃ r : Fin 4, r ≠ s₀ ∧ d r = k + 2) → W l ≤ W_hi) :
    ∀ (rest : List (Fin 4)) (u : Fin 4),
      u ≠ s₀ → (∀ x ∈ rest, x ≠ s₀) →
      (if d u = k + 2 then W_hi else 0) + ((k + 1 : ℕ) : ℤ) * W_all ≤
        sellerOptWalkCost v rest u
  | [], u, hu_ne, _ => by
      simp only [sellerOptWalkCost, hv_eq u u hu_ne]
      have h1 := hWall u hu_ne
      rcases hd_vals u hu_ne with hdu1 | hdu2
      · have hne2 : d u ≠ k + 2 := by omega
        simp only [hne2, ↓reduceIte, zero_add]
        rw [hdu1]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      · simp only [hdu2, ↓reduceIte]
        have h2 := hWhi u hu_ne hdu2
        have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k + 1))
        have hexp : ((k + 2 : ℕ) : ℤ) * W u = W u + ((k + 1 : ℕ) : ℤ) * W u := by
          push_cast; ring
        linarith
  | j :: tail, u, hu_ne, hmem => by
      have hj_ne : j ≠ s₀ := hmem j List.mem_cons_self
      have htail_ne : ∀ x ∈ tail, x ≠ s₀ := fun x hx => hmem x (List.mem_cons_of_mem j hx)
      have ih := tailCost_le_sellerOptWalkCost hv_eq hd_vals hWall hWhi hcross tail j hj_ne htail_ne
      simp only [sellerOptWalkCost, hv_eq u u hu_ne, hv_eq u j hj_ne]
      rcases hd_vals u hu_ne with hdu1 | hdu2 <;> rcases hd_vals j hj_ne with hdj1 | hdj2
      · have hu2 : d u ≠ k + 2 := by omega
        have hj2 : d j ≠ k + 2 := by omega
        simp only [hj2, ↓reduceIte, zero_add] at ih
        simp only [hu2, ↓reduceIte, zero_add]
        rw [hdu1, hdj1]
        linarith
      · have hu2 : d u ≠ k + 2 := by omega
        simp only [hdj2, ↓reduceIte] at ih
        simp only [hu2, ↓reduceIte, zero_add]
        rw [hdu1, hdj2]
        have hle_hi : W u ≤ W_hi := hcross u hu_ne hdu1 ⟨j, hj_ne, hdj2⟩
        have hdiff : ((k + 1 : ℕ) : ℤ) * W u - ((k + 2 : ℕ) : ℤ) * W u = -W u := by
          push_cast; ring
        linarith
      · have hj2 : d j ≠ k + 2 := by omega
        simp only [hj2, ↓reduceIte, zero_add] at ih
        simp only [hdu2, ↓reduceIte]
        rw [hdj1]
        have hge_hi : W_hi ≤ W u := hWhi u hu_ne hdu2
        have hdiff : ((k + 2 : ℕ) : ℤ) * W u - ((k + 1 : ℕ) : ℤ) * W u = W u := by
          push_cast; ring
        linarith
      · simp only [hdj2, ↓reduceIte] at ih
        simp only [hdu2, ↓reduceIte]
        rw [hdj2]
        linarith

/-- Bundled Seller-Optimal Waterfill witness on `oneZeroEquitBase M₁` with `M₂` copies of type `2`. -/
private structure EquitWaterfillWitness (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ) where
  π : Equiv.Perm (Fin 4)
  P : Fin 4 → ℤ
  c : Fin 4 → ℕ
  hc_sum : ∑ i : Fin 4, c i = M₂
  hx_alloc : IsTypeCountAlloc
    (fun g : Fin 3 => if g = 0 then 1 else if g = 1 then M₁ else M₂)
    (fun i g => oneZeroEquitBase M₁ (π i) g + if g = 2 then c i else 0)
  hv_max : ∀ τ : Equiv.Perm (Fin 4),
    (∑ i : Fin 4,
      typeVal (w i) (oneZeroEquitBase M₁ (π (τ i))) *
        (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2)) ≤
    ∑ i : Fin 4,
      typeVal (w i) (oneZeroEquitBase M₁ (π i)) *
        (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2)
  hwal : ∀ i j : Fin 4,
    typeVal (w i) (oneZeroEquitBase M₁ (π j)) *
      (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P j ≤
    typeVal (w i) (oneZeroEquitBase M₁ (π i)) *
      (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2) - P i
  hres : ∀ j : Fin 4, ∃ j₀ : Fin 4,
    typeVal (w j₀) (oneZeroEquitBase M₁ (π j)) *
      (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase j₀, w l 2) ≤ P j
  hwalk : ∀ i : Fin 4, ∃ ys : List (Fin 4), ys.Nodup ∧ i ∉ ys ∧
    sellerOptWalkCost
      (fun a l => typeVal (w a) (oneZeroEquitBase M₁ (π l)) *
        (∏ r ∈ (Finset.univ : Finset (Fin 4)).erase a, w r 2)) ys i ≤ P i
  hefx_of_cond :
    (∀ i j : Fin 4, ∀ g : Fin 3,
      (c j = 0 → 1 ≤ oneZeroEquitBase M₁ (π j) g →
        typeVal (w i) (oneZeroEquitBase M₁ (π j)) - w i g ≤
          typeVal (w i) (fun r => oneZeroEquitBase M₁ (π i) r + if r = 2 then c i else 0)) ∧
      (1 ≤ c j → g ≠ 2 → 1 ≤ oneZeroEquitBase M₁ (π j) g →
        w i 2 ≤ w i g ∨
          (typeVal (w i) (oneZeroEquitBase M₁ (π j)) = w i g ∧
            (∏ l : Fin 4, w l 2) ≤ P j))) →
    IsTypeCountEFX0 w (fun i g => oneZeroEquitBase M₁ (π i) g + if g = 2 then c i else 0)

private noncomputable def mkEquitWaterfillWitness
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w) (M₁ M₂ : ℕ) :
    EquitWaterfillWitness w M₁ M₂ := by
  have hex := exists_seller_optimal_waterfill_bundle (w := w) (b := 2)
    (fun i => hpos i 2) (oneZeroEquitBase M₁) M₂
  let π := Classical.choose hex
  have hexP := Classical.choose_spec hex
  let P := Classical.choose hexP
  have hexc := Classical.choose_spec hexP
  let c := Classical.choose hexc
  rcases Classical.choose_spec hexc with
    ⟨hc_sum, hx_sum, hv_max, hwal, _, hres, hwalk, _, hefx_cond⟩
  refine ⟨π, P, c, hc_sum, ?_, hv_max, hwal, hres, hwalk, hefx_cond⟩
  intro g
  rw [hx_sum g, sum_oneZeroEquitBase M₁ g]
  fin_cases g <;> simp

private def EquitWaterfillWitness.x {w : Fin 4 → Fin 3 → ℤ} {M₁ M₂ : ℕ}
    (W : EquitWaterfillWitness w M₁ M₂) (i : Fin 4) (g : Fin 3) : ℕ :=
  oneZeroEquitBase M₁ (W.π i) g + if g = 2 then W.c i else 0

private def EquitWaterfillWitness.s₀ {w : Fin 4 → Fin 3 → ℤ} {M₁ M₂ : ℕ}
    (W : EquitWaterfillWitness w M₁ M₂) : Fin 4 :=
  W.π.symm 0

private theorem EquitWaterfillWitness.π_s₀ {w : Fin 4 → Fin 3 → ℤ} {M₁ M₂ : ℕ}
    (W : EquitWaterfillWitness w M₁ M₂) : W.π W.s₀ = 0 :=
  Equiv.apply_symm_apply W.π 0

private theorem EquitWaterfillWitness.π_ne_zero {w : Fin 4 → Fin 3 → ℤ} {M₁ M₂ : ℕ}
    (W : EquitWaterfillWitness w M₁ M₂) {j : Fin 4} (hj : j ≠ W.s₀) : W.π j ≠ 0 := by
  intro hEq
  apply hj
  dsimp [EquitWaterfillWitness.s₀]
  rw [← hEq, Equiv.symm_apply_apply]

/-- Two-inequality sufficient condition for `IsTypeCountEFX0 w W.x` when `∀ i, w i 2 < w i 1`. -/
private theorem efx0_of_equitWaterfill_bounds
    {w : Fin 4 → Fin 3 → ℤ} {M₁ M₂ : ℕ}
    (hpos : IsPosTypeProfile w)
    (hallA : ∀ i : Fin 4, w i 2 < w i 1)
    (W : EquitWaterfillWitness w M₁ M₂)
    (h1 : (((M₁ + 2) / 3 - 1 : ℕ) : ℤ) * w W.s₀ 1 ≤ w W.s₀ 0)
    (h2 : (∏ l : Fin 4, w l 2) ≤ W.P W.s₀) :
    IsTypeCountEFX0 w W.x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  apply W.hefx_of_cond
  intro i j g
  constructor
  · intro _ hyjg
    by_cases hjs : j = W.s₀
    · subst j
      have hπ0 := W.π_s₀
      have hg0 : g = 0 := by
        by_contra hne
        simp [oneZeroEquitBase, hπ0, hne] at hyjg
      subst g
      have hval_s₀ : typeVal (w i) (oneZeroEquitBase M₁ (W.π W.s₀)) = w i 0 := by
        rw [typeVal_fin3, hπ0]; simp [oneZeroEquitBase]
      rw [hval_s₀, sub_self]
      exact typeVal_nonneg (hw_nn i) _
    · have hπne := W.π_ne_zero hjs
      rcases oneZeroEquitBase_bounds M₁ hπne with ⟨hz0, hz2, hlo, hhi⟩
      have hg1 : g = 1 := by
        fin_cases g
        · simp [hz0] at hyjg
        · rfl
        · simp [hz2] at hyjg
      subst g
      let dj : ℕ := oneZeroEquitBase M₁ (W.π j) 1
      have hdj_pos : 1 ≤ dj := hyjg
      have hval_j : typeVal (w i) (oneZeroEquitBase M₁ (W.π j)) - w i 1 =
          ((dj - 1 : ℕ) : ℤ) * w i 1 := by
        rw [typeVal_fin3, hz0, hz2]
        have hcast : ((dj - 1 : ℕ) : ℤ) = (dj : ℤ) - 1 := by omega
        simp only [Nat.cast_zero, zero_mul, zero_add, add_zero]
        dsimp [dj]; rw [hcast]; ring
      rw [hval_j]
      have hci_nn : (0 : ℤ) ≤ (W.c i : ℤ) * w i 2 :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
      by_cases his : i = W.s₀
      · subst i
        have hπ0 := W.π_s₀
        have hval_i : typeVal (w W.s₀)
            (fun r => oneZeroEquitBase M₁ (W.π W.s₀) r + if r = 2 then W.c W.s₀ else 0) =
            w W.s₀ 0 + (W.c W.s₀ : ℤ) * w W.s₀ 2 := by
          rw [typeVal_fin3, hπ0]; simp [oneZeroEquitBase]
        rw [hval_i]
        have hcnt : ((dj - 1 : ℕ) : ℤ) ≤ (((M₁ + 2) / 3 - 1 : ℕ) : ℤ) := by
          dsimp [dj] at hhi ⊢; omega
        have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt (hpos W.s₀ 1))
        linarith
      · have hπi_ne := W.π_ne_zero his
        rcases oneZeroEquitBase_bounds M₁ hπi_ne with ⟨hiz0, hiz2, hilo, _⟩
        let di : ℕ := oneZeroEquitBase M₁ (W.π i) 1
        have hval_i : typeVal (w i)
            (fun r => oneZeroEquitBase M₁ (W.π i) r + if r = 2 then W.c i else 0) =
            (di : ℤ) * w i 1 + (W.c i : ℤ) * w i 2 := by
          rw [typeVal_fin3, hiz0, hiz2]; simp [di]
        rw [hval_i]
        have hcnt : ((dj - 1 : ℕ) : ℤ) ≤ (di : ℤ) := by
          dsimp [dj, di] at hhi hilo ⊢; omega
        have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt (hpos i 1))
        linarith
  · intro _ hgne2 hyjg
    by_cases hjs : j = W.s₀
    · subst j
      have hπ0 := W.π_s₀
      have hg0 : g = 0 := by
        by_contra hne
        simp [oneZeroEquitBase, hπ0, hne] at hyjg
      subst g
      right
      refine ⟨?_, h2⟩
      rw [typeVal_fin3, hπ0]; simp [oneZeroEquitBase]
    · have hπne := W.π_ne_zero hjs
      rcases oneZeroEquitBase_bounds M₁ hπne with ⟨hz0, hz2, _, _⟩
      have hg1 : g = 1 := by
        fin_cases g
        · simp [hz0] at hyjg
        · rfl
        · exact False.elim (hgne2 rfl)
      subst g
      exact Or.inl (le_of_lt (hallA i))

/-- Base case (`M₁ ≤ 3`): `W.x` is `IsTypeCountEFX0 w` unconditionally whenever `2 ≤ |N₀|`. -/
private theorem equitWaterfill_efx0_base
    {w : Fin 4 → Fin 3 → ℤ} {M₁ M₂ : ℕ}
    (hpos : IsPosTypeProfile w)
    (hallA : ∀ i : Fin 4, w i 2 < w i 1)
    (hN₀ : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hM₁ : M₁ ≤ 3)
    (W : EquitWaterfillWitness w M₁ M₂) :
    IsTypeCountEFX0 w W.x := by
  apply efx0_of_equitWaterfill_bounds hpos hallA W
  · have h0 : (M₁ + 2) / 3 - 1 = 0 := by omega
    rw [h0]; simp [le_of_lt (hpos W.s₀ 0)]
  · let D : ℤ := ∏ l : Fin 4, w l 2
    let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
    have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
      Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
    have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
    have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
      Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
    let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
    have hex_z : ∃ z ∈ N₀, z ≠ W.s₀ := by
      by_contra hall
      push Not at hall
      have hsub : N₀ ⊆ {W.s₀} := fun z hz => Finset.mem_singleton.mpr (hall z hz)
      have hc := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hc
      dsimp [N₀] at hc; omega
    rcases hex_z with ⟨z, hzN₀, hzne⟩
    have hz10 : w z 1 < w z 0 := (Finset.mem_filter.mp hzN₀).2.1
    have hz20 : w z 2 < w z 0 := (Finset.mem_filter.mp hzN₀).2.2
    have hπz_ne := W.π_ne_zero hzne
    rcases oneZeroEquitBase_bounds M₁ hπz_ne with ⟨hz0, hz2, _, hzhi⟩
    let dz : ℕ := oneZeroEquitBase M₁ (W.π z) 1
    have hdz_le1 : dz ≤ 1 := by dsimp [dz]; omega
    rcases W.hres z with ⟨j₀, hj₀⟩
    change typeVal (w j₀) (oneZeroEquitBase M₁ (W.π z)) * σ j₀ ≤ W.P z at hj₀
    have hv_j₀z : typeVal (w j₀) (oneZeroEquitBase M₁ (W.π z)) * σ j₀ =
        (dz : ℤ) * (w j₀ 1 * σ j₀) := by
      rw [typeVal_fin3, hz0, hz2]; simp [dz]; ring
    have hW_gt_D : D < w j₀ 1 * σ j₀ := by
      have hm := mul_lt_mul_of_pos_right (hallA j₀) (hσ_pos j₀)
      rwa [hσD j₀] at hm
    have hPz_ge : (dz : ℤ) * D ≤ W.P z := by
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hW_gt_D) (Nat.cast_nonneg dz)
      linarith [hj₀, hv_j₀z]
    have hwal_zs := W.hwal z W.s₀
    change typeVal (w z) (oneZeroEquitBase M₁ (W.π W.s₀)) * σ z - W.P W.s₀ ≤
        typeVal (w z) (oneZeroEquitBase M₁ (W.π z)) * σ z - W.P z at hwal_zs
    have hv_zs₀ : typeVal (w z) (oneZeroEquitBase M₁ (W.π W.s₀)) * σ z = w z 0 * σ z := by
      rw [typeVal_fin3, W.π_s₀]; simp [oneZeroEquitBase]
    have hv_zz : typeVal (w z) (oneZeroEquitBase M₁ (W.π z)) * σ z = (dz : ℤ) * (w z 1 * σ z) := by
      rw [typeVal_fin3, hz0, hz2]; simp [dz]; ring
    change D ≤ W.P W.s₀
    have hdz_cases : dz = 0 ∨ dz = 1 := by omega
    rcases hdz_cases with h0 | h1
    · rw [h0, Nat.cast_zero, zero_mul] at hPz_ge hv_zz
      have h0z : D < w z 0 * σ z := by
        have hm := mul_lt_mul_of_pos_right hz20 (hσ_pos z)
        rwa [hσD z] at hm
      linarith [hwal_zs, hv_zs₀, hv_zz, hPz_ge, h0z]
    · rw [h1, Nat.cast_one, one_mul] at hPz_ge hv_zz
      have h1z : 0 < (w z 0 - w z 1) * σ z := mul_pos (by linarith) (hσ_pos z)
      have hid : w z 0 * σ z - w z 1 * σ z = (w z 0 - w z 1) * σ z := by ring
      linarith [hwal_zs, hv_zs₀, hv_zz, hPz_ge, h1z, hid]

private theorem eq_of_fin4_compl_three {x₁ x₂ x₃ y z : Fin 4}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hy1 : y ≠ x₁) (hy2 : y ≠ x₂) (hy3 : y ≠ x₃)
    (hz1 : z ≠ x₁) (hz2 : z ≠ x₂) (hz3 : z ≠ x₃) : y = z := by
  let S : Finset (Fin 4) := insert x₁ ({x₂, x₃} : Finset (Fin 4))
  have hnot : x₁ ∉ ({x₂, x₃} : Finset (Fin 4)) := by simp [h12, h13]
  have hScard : S.card = 3 := by
    dsimp [S]; rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h23]
  have hCcard : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]; simp [hScard]
  rcases Finset.card_eq_one.mp hCcard with ⟨w₀, hw₀⟩
  have hyC : y ∈ Finset.univ \ S := by simp [S, hy1, hy2, hy3]
  have hzC : z ∈ Finset.univ \ S := by simp [S, hz1, hz2, hz3]
  rw [hw₀] at hyC hzC
  exact (Finset.mem_singleton.mp hyC).trans (Finset.mem_singleton.mp hzC).symm

/-- Downward-induction step (`M1p → M1p + 4`): whenever `Wp` is `IsTypeCountEFX0 w` and fails the
sub-favorite catch-up bound, `W` at `M₁ = M1p + 4` is also `IsTypeCountEFX0 w`. -/
private theorem equitWaterfill_efx0_step
    {w : Fin 4 → Fin 3 → ℤ} {M1p M₁ M₂ : ℕ}
    (hpos : IsPosTypeProfile w)
    (hallA : ∀ i : Fin 4, w i 2 < w i 1)
    (hM₁_eq : M₁ = M1p + 4)
    (Wp : EquitWaterfillWitness w M1p M₂)
    (hefx_p : IsTypeCountEFX0 w Wp.x)
    (hfail_p : ¬(∀ i j : Fin 4,
      typeVal (w i) (Wp.x j) ≤ typeVal (w i) (Wp.x i) + max (w i 1) (w i 2)))
    (W : EquitWaterfillWitness w M₁ M₂) :
    IsTypeCountEFX0 w W.x := by
  let k : ℕ := M1p / 3
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  let Ws : Fin 4 → ℤ := fun i => w i 1 * σ i
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 2 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 2)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 2) (Finset.mem_univ i)
  have hWs_gt_D : ∀ i : Fin 4, D < Ws i := by
    intro i
    have hm := mul_lt_mul_of_pos_right (hallA i) (hσ_pos i)
    rwa [hσD i] at hm
  have hmax_eq : ∀ i : Fin 4, max (w i 1) (w i 2) = w i 1 := fun i =>
    max_eq_left (le_of_lt (hallA i))
  rcases one_zero_catch_dichotomy hpos (m := fun g => if g = 0 then 1 else if g = 1 then M1p else M₂)
      rfl Wp.hx_alloc hefx_p with hcatch | ⟨s₀_p, iStar, hi_ne_sp, hx_sp0, _, _, _, _, hviol_i, _⟩
  · exact False.elim (hfail_p hcatch)
  have hsp_eq : s₀_p = Wp.s₀ := by
    by_contra hne
    have hz0 := (oneZeroEquitBase_bounds M1p (Wp.π_ne_zero hne)).1
    change oneZeroEquitBase M1p (Wp.π s₀_p) 0 + (if (0 : Fin 3) = 2 then Wp.c s₀_p else 0) = 1 at hx_sp0
    rw [hz0] at hx_sp0
    have h02 : (if (0 : Fin 3) = 2 then Wp.c s₀_p else 0) = 0 := rfl
    omega
  subst s₀_p
  let dp : Fin 4 → ℕ := fun l => oneZeroEquitBase M1p (Wp.π l) 1
  let d : Fin 4 → ℕ := fun l => oneZeroEquitBase M₁ (W.π l) 1
  have hdp_vals : ∀ l : Fin 4, l ≠ Wp.s₀ → dp l = k ∨ dp l = k + 1 := by
    intro l hl
    rcases oneZeroEquitBase_bounds M1p (Wp.π_ne_zero hl) with ⟨_, _, hlo, hhi⟩
    dsimp [dp, k] at hlo hhi ⊢; omega
  have hd_vals : ∀ l : Fin 4, l ≠ W.s₀ → d l = k + 1 ∨ d l = k + 2 := by
    intro l hl
    rcases oneZeroEquitBase_bounds M₁ (W.π_ne_zero hl) with ⟨_, _, hlo, hhi⟩
    dsimp [d, k] at hlo hhi ⊢; omega
  let vp : Fin 4 → Fin 4 → ℤ := fun a l => typeVal (w a) (oneZeroEquitBase M1p (Wp.π l)) * σ a
  let v : Fin 4 → Fin 4 → ℤ := fun a l => typeVal (w a) (oneZeroEquitBase M₁ (W.π l)) * σ a
  have hvp_max : ∀ τ : Equiv.Perm (Fin 4), (∑ i : Fin 4, vp i (τ i)) ≤ ∑ i : Fin 4, vp i i := Wp.hv_max
  have hv_max : ∀ τ : Equiv.Perm (Fin 4), (∑ i : Fin 4, v i (τ i)) ≤ ∑ i : Fin 4, v i i := W.hv_max
  have hvp_s₀ : ∀ a : Fin 4, vp a Wp.s₀ = w a 0 * σ a := by
    intro a; dsimp [vp]; rw [typeVal_fin3, Wp.π_s₀]
    have h00 : oneZeroEquitBase M1p 0 0 = 1 := rfl
    have h01 : oneZeroEquitBase M1p 0 1 = 0 := rfl
    have h02 : oneZeroEquitBase M1p 0 2 = 0 := rfl
    rw [h00, h01, h02]; push_cast; ring
  have hvp_ne : ∀ a l : Fin 4, l ≠ Wp.s₀ → vp a l = (dp l : ℤ) * Ws a := by
    intro a l hl
    rcases oneZeroEquitBase_bounds M1p (Wp.π_ne_zero hl) with ⟨hz0, hz2, _, _⟩
    dsimp [vp, dp, Ws]; rw [typeVal_fin3, hz0, hz2]; ring
  have hv_s₀ : ∀ a : Fin 4, v a W.s₀ = w a 0 * σ a := by
    intro a; dsimp [v]; rw [typeVal_fin3, W.π_s₀]
    have h00 : oneZeroEquitBase M₁ 0 0 = 1 := rfl
    have h01 : oneZeroEquitBase M₁ 0 1 = 0 := rfl
    have h02 : oneZeroEquitBase M₁ 0 2 = 0 := rfl
    rw [h00, h01, h02]; push_cast; ring
  have hv_ne : ∀ a l : Fin 4, l ≠ W.s₀ → v a l = (d l : ℤ) * Ws a := by
    intro a l hl
    rcases oneZeroEquitBase_bounds M₁ (W.π_ne_zero hl) with ⟨hz0, hz2, _, _⟩
    dsimp [v, d, Ws]; rw [typeVal_fin3, hz0, hz2]; ring
  change typeVal (w iStar) (Wp.x iStar) + max (w iStar 1) (w iStar 2) < w iStar 0 at hviol_i
  rw [hmax_eq iStar] at hviol_i
  have hxp_i_val : typeVal (w iStar) (Wp.x iStar) =
      (dp iStar : ℤ) * w iStar 1 + (Wp.c iStar : ℤ) * w iStar 2 := by
    rcases oneZeroEquitBase_bounds M1p (Wp.π_ne_zero hi_ne_sp) with ⟨hz0, hz2, _, _⟩
    rw [typeVal_fin3]
    dsimp [EquitWaterfillWitness.x, dp]
    rw [hz0, hz2]
    simp only [zero_add, Nat.cast_zero, zero_mul]
  have hcip_nn : (0 : ℤ) ≤ (Wp.c iStar : ℤ) * w iStar 2 :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos iStar 2))
  have hdp_i_lt : ((dp iStar + 1 : ℕ) : ℤ) * w iStar 1 < w iStar 0 := by
    have : ((dp iStar + 1 : ℕ) : ℤ) * w iStar 1 = (dp iStar : ℤ) * w iStar 1 + w iStar 1 := by
      push_cast; ring
    linarith [hviol_i, hxp_i_val, hcip_nn]
  have hk1_i_lt : ((k + 1 : ℕ) : ℤ) * w iStar 1 < w iStar 0 := by
    rcases hdp_vals iStar hi_ne_sp with h0 | h1
    · rwa [h0] at hdp_i_lt
    · have : ((k + 1 : ℕ) : ℤ) * w iStar 1 ≤ ((k + 1 + 1 : ℕ) : ℤ) * w iStar 1 :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos iStar 1))
      rw [h1] at hdp_i_lt
      linarith
  have hswapp_s₀ : ∀ j : Fin 4, j ≠ Wp.s₀ →
      w j 0 * σ j - (dp j : ℤ) * Ws j ≤ w Wp.s₀ 0 * σ Wp.s₀ - (dp j : ℤ) * Ws Wp.s₀ := by
    intro j hj
    have h := two_swap_le_of_max hvp_max hj
    rw [hvp_s₀ j, hvp_ne Wp.s₀ j hj, hvp_ne j j hj, hvp_s₀ Wp.s₀] at h
    linarith
  have hswapp_pair : ∀ j₁ j₂ : Fin 4, j₁ ≠ Wp.s₀ → j₂ ≠ Wp.s₀ →
      dp j₁ = k + 1 → dp j₂ = k → Ws j₂ ≤ Ws j₁ := by
    intro j₁ j₂ hj₁ hj₂ hd1 hd2
    have hne : j₁ ≠ j₂ := fun h => by rw [h, hd2] at hd1; omega
    have h := two_swap_le_of_max hvp_max hne
    rw [hvp_ne j₁ j₂ hj₂, hvp_ne j₂ j₁ hj₁, hvp_ne j₁ j₁ hj₁, hvp_ne j₂ j₂ hj₂, hd1, hd2] at h
    push_cast at h; linarith
  have hswap_s₀ : ∀ j : Fin 4, j ≠ W.s₀ →
      w j 0 * σ j - (d j : ℤ) * Ws j ≤ w W.s₀ 0 * σ W.s₀ - (d j : ℤ) * Ws W.s₀ := by
    intro j hj
    have h := two_swap_le_of_max hv_max hj
    rw [hv_s₀ j, hv_ne W.s₀ j hj, hv_ne j j hj, hv_s₀ W.s₀] at h
    linarith
  have hswap_pair : ∀ j₁ j₂ : Fin 4, j₁ ≠ W.s₀ → j₂ ≠ W.s₀ →
      d j₁ = k + 2 → d j₂ = k + 1 → Ws j₂ ≤ Ws j₁ := by
    intro j₁ j₂ hj₁ hj₂ hd1 hd2
    have hne : j₁ ≠ j₂ := fun h => by rw [h, hd2] at hd1; omega
    have h := two_swap_le_of_max hv_max hne
    rw [hv_ne j₁ j₂ hj₂, hv_ne j₂ j₁ hj₁, hv_ne j₁ j₁ hj₁, hv_ne j₂ j₂ hj₂, hd1, hd2] at h
    push_cast at h; linarith
  -- Obligation 1: `((k + 1 : ℕ) : ℤ) * w W.s₀ 1 ≤ w W.s₀ 0`
  have hObl1 : ((k + 1 : ℕ) : ℤ) * w W.s₀ 1 ≤ w W.s₀ 0 := by
    by_contra hlt_s₀
    push Not at hlt_s₀
    have hs₀_ne_i : iStar ≠ W.s₀ := fun h => by rw [h] at hk1_i_lt; linarith
    have hs₀_neg1 : w W.s₀ 0 * σ W.s₀ - ((k + 1 : ℕ) : ℤ) * Ws W.s₀ < 0 := by
      have hm := mul_lt_mul_of_pos_right hlt_s₀ (hσ_pos W.s₀)
      have hid : ((k + 1 : ℕ) : ℤ) * w W.s₀ 1 * σ W.s₀ = ((k + 1 : ℕ) : ℤ) * Ws W.s₀ := by
        dsimp [Ws]; ring
      linarith
    have hi_pos1 : 0 < w iStar 0 * σ iStar - ((k + 1 : ℕ) : ℤ) * Ws iStar := by
      have hm := mul_lt_mul_of_pos_right hk1_i_lt (hσ_pos iStar)
      have hid : ((k + 1 : ℕ) : ℤ) * w iStar 1 * σ iStar = ((k + 1 : ℕ) : ℤ) * Ws iStar := by
        dsimp [Ws]; ring
      linarith
    rcases hd_vals iStar hs₀_ne_i with hdi1 | hdi2
    · have hsw := hswap_s₀ iStar hs₀_ne_i
      rw [hdi1] at hsw
      linarith
    · have hdp_i_eq_k : dp iStar = k := by
        rcases hdp_vals iStar hi_ne_sp with h0 | h1
        · exact h0
        · exfalso
          have hk2_i : ((k + 2 : ℕ) : ℤ) * w iStar 1 < w iStar 0 := by
            rw [h1] at hdp_i_lt; exact hdp_i_lt
          have hsw := hswap_s₀ iStar hs₀_ne_i
          rw [hdi2] at hsw
          have hi_pos2 : 0 < w iStar 0 * σ iStar - ((k + 2 : ℕ) : ℤ) * Ws iStar := by
            have hm := mul_lt_mul_of_pos_right hk2_i (hσ_pos iStar)
            have hid : ((k + 2 : ℕ) : ℤ) * w iStar 1 * σ iStar = ((k + 2 : ℕ) : ℤ) * Ws iStar := by
              dsimp [Ws]; ring
            linarith
          have hs₀_neg2 : w W.s₀ 0 * σ W.s₀ - ((k + 2 : ℕ) : ℤ) * Ws W.s₀ < 0 := by
            have : ((k + 2 : ℕ) : ℤ) * Ws W.s₀ = ((k + 1 : ℕ) : ℤ) * Ws W.s₀ + Ws W.s₀ := by
              push_cast; ring
            linarith [hWs_gt_D W.s₀, hD_pos]
          linarith
      have hWs_s₀_lt : Ws W.s₀ < Ws iStar := by
        by_contra hge
        push Not at hge
        have hsw := hswap_s₀ iStar hs₀_ne_i
        rw [hdi2] at hsw
        have h1 : ((k + 2 : ℕ) : ℤ) * Ws W.s₀ = ((k + 1 : ℕ) : ℤ) * Ws W.s₀ + Ws W.s₀ := by
          push_cast; ring
        have h2 : ((k + 2 : ℕ) : ℤ) * Ws iStar = ((k + 1 : ℕ) : ℤ) * Ws iStar + Ws iStar := by
          push_cast; ring
        linarith
      have hs₀_ne_sp : W.s₀ ≠ Wp.s₀ := by
        intro hEq
        have hsw := hswapp_s₀ iStar hi_ne_sp
        rw [hdp_i_eq_k, ← hEq] at hsw
        have h1 : ((k + 1 : ℕ) : ℤ) * Ws W.s₀ = (k : ℤ) * Ws W.s₀ + Ws W.s₀ := by push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℤ) * Ws iStar = (k : ℤ) * Ws iStar + Ws iStar := by push_cast; ring
        linarith
      have hdp_s₀_eq_k : dp W.s₀ = k := by
        rcases hdp_vals W.s₀ hs₀_ne_sp with h0 | h1
        · exact h0
        · exfalso
          linarith [hswapp_pair W.s₀ iStar hs₀_ne_sp hi_ne_sp h1 hdp_i_eq_k]
      have hsp_ne_s₀ : Wp.s₀ ≠ W.s₀ := hs₀_ne_sp.symm
      rcases hd_vals Wp.s₀ hsp_ne_s₀ with hd_sp1 | hd_sp2
      · have hWs_sp_le : Ws Wp.s₀ ≤ Ws iStar :=
          hswap_pair iStar Wp.s₀ hs₀_ne_i hsp_ne_s₀ hdi2 hd_sp1
        have hsw_p := hswapp_s₀ iStar hi_ne_sp
        rw [hdp_i_eq_k] at hsw_p
        have hsw_c := hswap_s₀ Wp.s₀ hsp_ne_s₀
        rw [hd_sp1] at hsw_c
        have h1 : ((k + 1 : ℕ) : ℤ) * Ws Wp.s₀ = (k : ℤ) * Ws Wp.s₀ + Ws Wp.s₀ := by
          push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℤ) * Ws iStar = (k : ℤ) * Ws iStar + Ws iStar := by
          push_cast; ring
        linarith
      · have hrem1 : M1p % 3 = 1 := by
          have hrem : M1p % 3 = 0 ∨ M1p % 3 = 1 ∨ M1p % 3 = 2 := by omega
          rcases hrem with hr0 | hr1 | hr2
          · exfalso
            have h1 := oneZeroEquitBase_eq_hi_mod0 hM₁_eq hr0 (W.π_ne_zero hs₀_ne_i) hdi2
            have h2 := oneZeroEquitBase_eq_hi_mod0 hM₁_eq hr0 (W.π_ne_zero hsp_ne_s₀) hd_sp2
            exact hi_ne_sp (W.π.injective (h1.trans h2.symm))
          · exact hr1
          · exfalso
            have h1 := oneZeroEquitBase_eq_lo_mod2 hr2 (Wp.π_ne_zero hi_ne_sp) hdp_i_eq_k
            have h2 := oneZeroEquitBase_eq_lo_mod2 hr2 (Wp.π_ne_zero hs₀_ne_sp) hdp_s₀_eq_k
            exact hs₀_ne_i (Wp.π.injective (h1.trans h2.symm))
        let a₁ : Fin 4 := (Wp.π).symm 1
        have ha₁_πp : Wp.π a₁ = 1 := Equiv.apply_symm_apply Wp.π 1
        have ha₁_ne_sp : a₁ ≠ Wp.s₀ := fun h => by
          rw [h, Wp.π_s₀] at ha₁_πp; exact absurd ha₁_πp (by decide)
        have hdp_a₁ : dp a₁ = k + 1 := by
          change oneZeroEquitBase M1p (Wp.π a₁) 1 = M1p / 3 + 1
          rw [ha₁_πp]; exact oneZeroEquitBase_one_mod1 hrem1
        have ha₁_ne_s₀ : a₁ ≠ W.s₀ := fun h => by rw [h, hdp_s₀_eq_k] at hdp_a₁; omega
        have ha₁_ne_i : a₁ ≠ iStar := fun h => by rw [h, hdp_i_eq_k] at hdp_a₁; omega
        let b₁ : Fin 4 := W.π.symm 3
        have hb₁_π : W.π b₁ = 3 := Equiv.apply_symm_apply W.π 3
        have hb₁_ne_s₀ : b₁ ≠ W.s₀ := fun h => by
          rw [h, W.π_s₀] at hb₁_π; exact absurd hb₁_π (by decide)
        have hd_b₁ : d b₁ = k + 1 := by
          change oneZeroEquitBase M₁ (W.π b₁) 1 = M1p / 3 + 1
          rw [hb₁_π]; exact oneZeroEquitBase_three_add4_mod1 hM₁_eq hrem1
        have hb₁_ne_i : b₁ ≠ iStar := fun h => by rw [h, hdi2] at hd_b₁; omega
        have hb₁_ne_sp : b₁ ≠ Wp.s₀ := fun h => by rw [h, hd_sp2] at hd_b₁; omega
        have ha₁_eq_b₁ : a₁ = b₁ := eq_of_fin4_compl_three
          hs₀_ne_i.symm hs₀_ne_sp hi_ne_sp
          ha₁_ne_s₀ ha₁_ne_i ha₁_ne_sp
          hb₁_ne_s₀ hb₁_ne_i hb₁_ne_sp
        have hd_a₁ : d a₁ = k + 1 := ha₁_eq_b₁ ▸ hd_b₁
        have hWs_i_le_a₁ : Ws iStar ≤ Ws a₁ :=
          hswapp_pair a₁ iStar ha₁_ne_sp hi_ne_sp hdp_a₁ hdp_i_eq_k
        have h3 := three_cycle_le_of_max hv_max ha₁_ne_s₀.symm hs₀_ne_i.symm ha₁_ne_i
        rw [hv_ne W.s₀ a₁ ha₁_ne_s₀, hv_ne a₁ iStar hs₀_ne_i, hv_s₀ iStar,
          hv_s₀ W.s₀, hv_ne a₁ a₁ ha₁_ne_s₀, hv_ne iStar iStar hs₀_ne_i,
          hd_a₁, hdi2] at h3
        have h1 : ((k + 2 : ℕ) : ℤ) * Ws a₁ - ((k + 1 : ℕ) : ℤ) * Ws a₁ = Ws a₁ := by
          push_cast; ring
        have h2 : ((k + 2 : ℕ) : ℤ) * Ws iStar = ((k + 1 : ℕ) : ℤ) * Ws iStar + Ws iStar := by
          push_cast; ring
        linarith
  -- Obligation 2: `D ≤ W.P W.s₀`
  have hObl2 : D ≤ W.P W.s₀ := by
    by_cases hcase1 : iStar ≠ W.s₀ ∧ (d iStar : ℤ) * w iStar 1 ≤ w iStar 0
    · rcases hcase1 with ⟨hi_ne, hdi_le⟩
      rcases W.hres iStar with ⟨j₀, hj₀⟩
      change v j₀ iStar ≤ W.P iStar at hj₀
      rw [hv_ne j₀ iStar hi_ne] at hj₀
      have hdi_pos : 1 ≤ d iStar := by
        rcases hd_vals iStar hi_ne with h1 | h2 <;> omega
      have hPi_gt : D < W.P iStar := by
        have h1 : (1 : ℤ) * D ≤ (d iStar : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdi_pos) (le_of_lt hD_pos)
        have h2 : (d iStar : ℤ) * D < (d iStar : ℤ) * Ws j₀ :=
          mul_lt_mul_of_pos_left (hWs_gt_D j₀) (by exact_mod_cast hdi_pos)
        linarith
      have hwal_is := W.hwal iStar W.s₀
      change v iStar W.s₀ - W.P W.s₀ ≤ v iStar iStar - W.P iStar at hwal_is
      rw [hv_s₀ iStar, hv_ne iStar iStar hi_ne] at hwal_is
      have hdiff_nn : 0 ≤ w iStar 0 * σ iStar - (d iStar : ℤ) * Ws iStar := by
        have hm := mul_le_mul_of_nonneg_right hdi_le (le_of_lt (hσ_pos iStar))
        have hid : (d iStar : ℤ) * w iStar 1 * σ iStar = (d iStar : ℤ) * Ws iStar := by
          dsimp [Ws]; ring
        linarith
      linarith
    rcases W.hwalk W.s₀ with ⟨ys, _, hs₀_not_ys, hys_le⟩
    change sellerOptWalkCost v ys W.s₀ ≤ W.P W.s₀ at hys_le
    rcases ys with _ | ⟨u₁, rest⟩
    · simp only [sellerOptWalkCost, hv_s₀ W.s₀] at hys_le
      have hw1_le : w W.s₀ 1 ≤ ((k + 1 : ℕ) : ℤ) * w W.s₀ 1 := by
        have : (1 : ℤ) * w W.s₀ 1 ≤ ((k + 1 : ℕ) : ℤ) * w W.s₀ 1 :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt (hpos W.s₀ 1))
        linarith
      have hw20_s₀ : w W.s₀ 2 < w W.s₀ 0 := lt_of_lt_of_le (hallA W.s₀) (le_trans hw1_le hObl1)
      have hm := mul_lt_mul_of_pos_right hw20_s₀ (hσ_pos W.s₀)
      rw [hσD W.s₀] at hm
      linarith
    · have hu₁_ne : u₁ ≠ W.s₀ := fun h => hs₀_not_ys (h ▸ List.mem_cons_self)
      have hrest_ne : ∀ x ∈ rest, x ≠ W.s₀ :=
        fun x hx h => hs₀_not_ys (h ▸ List.mem_cons_of_mem u₁ hx)
      let Er : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase W.s₀
      have hEr_ne : Er.Nonempty := ⟨u₁, Finset.mem_erase.mpr ⟨hu₁_ne, Finset.mem_univ u₁⟩⟩
      let W_all : ℤ := Er.inf' hEr_ne Ws
      have hWall_gt_D : D < W_all :=
        (Finset.lt_inf'_iff hEr_ne).mpr (fun l _ => hWs_gt_D l)
      have hWall_le : ∀ l : Fin 4, l ≠ W.s₀ → W_all ≤ Ws l := fun l hl =>
        Finset.inf'_le Ws (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
      rcases hd_vals u₁ hu₁_ne with hdu₁1 | hdu₁2
      · let Shi : Finset (Fin 4) := Finset.univ.filter (fun r : Fin 4 => r ≠ W.s₀ ∧ d r = k + 2)
        let W_hi : ℤ := if hne : Shi.Nonempty then Shi.inf' hne Ws else W_all
        have hWhi_le : ∀ l : Fin 4, l ≠ W.s₀ → d l = k + 2 → W_hi ≤ Ws l := by
          intro l hl hdl
          have hl_mem : l ∈ Shi := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl, hdl⟩
          have hne : Shi.Nonempty := ⟨l, hl_mem⟩
          simp only [W_hi, hne, ↓reduceDIte]
          exact Finset.inf'_le Ws hl_mem
        have hcross : ∀ l : Fin 4, l ≠ W.s₀ → d l = k + 1 →
            (∃ r : Fin 4, r ≠ W.s₀ ∧ d r = k + 2) → Ws l ≤ W_hi := by
          intro l hl hdl ⟨r, hr_ne, hdr⟩
          have hr_mem : r ∈ Shi := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_ne, hdr⟩
          have hne : Shi.Nonempty := ⟨r, hr_mem⟩
          simp only [W_hi, hne, ↓reduceDIte]
          exact Finset.le_inf' hne Ws (fun q hq =>
            hswap_pair q l (Finset.mem_filter.mp hq).2.1 hl (Finset.mem_filter.mp hq).2.2 hdl)
        have htail := tailCost_le_sellerOptWalkCost hv_ne hd_vals hWall_le hWhi_le hcross
          rest u₁ hu₁_ne hrest_ne
        have hu₁_not2 : d u₁ ≠ k + 2 := by omega
        simp only [hu₁_not2, ↓reduceIte, zero_add] at htail
        simp only [sellerOptWalkCost, hv_s₀ W.s₀, hv_ne W.s₀ u₁ hu₁_ne] at hys_le
        rw [hdu₁1] at hys_le
        have hdiff_nn : 0 ≤ w W.s₀ 0 * σ W.s₀ - ((k + 1 : ℕ) : ℤ) * Ws W.s₀ := by
          have hm := mul_le_mul_of_nonneg_right hObl1 (le_of_lt (hσ_pos W.s₀))
          have hid : ((k + 1 : ℕ) : ℤ) * w W.s₀ 1 * σ W.s₀ = ((k + 1 : ℕ) : ℤ) * Ws W.s₀ := by
            dsimp [Ws]; ring
          linarith
        have h1W : W_all ≤ ((k + 1 : ℕ) : ℤ) * W_all := by
          have : (1 : ℤ) * W_all ≤ ((k + 1 : ℕ) : ℤ) * W_all :=
            mul_le_mul_of_nonneg_right (by omega) (by linarith [hD_pos, hWall_gt_D])
          linarith
        linarith
      · let Shi : Finset (Fin 4) := Finset.univ.filter (fun r : Fin 4 => r ≠ W.s₀ ∧ d r = k + 2)
        have hu₁_Shi : u₁ ∈ Shi := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu₁_ne, hdu₁2⟩
        have hShi_ne : Shi.Nonempty := ⟨u₁, hu₁_Shi⟩
        let W_hi : ℤ := Shi.inf' hShi_ne Ws
        have hWhi_le : ∀ l : Fin 4, l ≠ W.s₀ → d l = k + 2 → W_hi ≤ Ws l := fun l hl hdl =>
          Finset.inf'_le Ws (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl, hdl⟩)
        have hcross : ∀ l : Fin 4, l ≠ W.s₀ → d l = k + 1 →
            (∃ r : Fin 4, r ≠ W.s₀ ∧ d r = k + 2) → Ws l ≤ W_hi := fun l hl hdl _ =>
          Finset.le_inf' hShi_ne Ws (fun q hq =>
            hswap_pair q l (Finset.mem_filter.mp hq).2.1 hl (Finset.mem_filter.mp hq).2.2 hdl)
        have htail := tailCost_le_sellerOptWalkCost hv_ne hd_vals hWall_le hWhi_le hcross
          rest u₁ hu₁_ne hrest_ne
        simp only [hdu₁2, ↓reduceIte] at htail
        simp only [sellerOptWalkCost, hv_s₀ W.s₀, hv_ne W.s₀ u₁ hu₁_ne] at hys_le
        rw [hdu₁2] at hys_le
        have h1W : W_all ≤ ((k + 1 : ℕ) : ℤ) * W_all := by
          have : (1 : ℤ) * W_all ≤ ((k + 1 : ℕ) : ℤ) * W_all :=
            mul_le_mul_of_nonneg_right (by omega) (by linarith [hD_pos, hWall_gt_D])
          linarith
        by_cases hk2_le_i : ((k + 2 : ℕ) : ℤ) * w iStar 1 ≤ w iStar 0
        · have hs₀_eq_i : iStar = W.s₀ := by
            by_contra hne
            rcases hd_vals iStar hne with h1 | h2
            · exact hcase1 ⟨hne, le_of_lt (h1 ▸ hk1_i_lt)⟩
            · exact hcase1 ⟨hne, h2 ▸ hk2_le_i⟩
          rw [← hs₀_eq_i] at hys_le ⊢
          have hdiff_nn : 0 ≤ w iStar 0 * σ iStar - ((k + 2 : ℕ) : ℤ) * Ws iStar := by
            have hm := mul_le_mul_of_nonneg_right hk2_le_i (le_of_lt (hσ_pos iStar))
            have hid : ((k + 2 : ℕ) : ℤ) * w iStar 1 * σ iStar = ((k + 2 : ℕ) : ℤ) * Ws iStar := by
              dsimp [Ws]; ring
            linarith
          have hWhi_pos : 0 < W_hi :=
            (Finset.lt_inf'_iff hShi_ne).mpr (fun q _ => lt_trans hD_pos (hWs_gt_D q))
          linarith
        push Not at hk2_le_i
        have hdp_i_eq_k : dp iStar = k := by
          rcases hdp_vals iStar hi_ne_sp with h0 | h1
          · exact h0
          · exfalso
            have hk2_i : ((k + 2 : ℕ) : ℤ) * w iStar 1 < w iStar 0 := by
              rw [h1] at hdp_i_lt; exact hdp_i_lt
            linarith
        have hi_or : iStar = W.s₀ ∨ (iStar ≠ W.s₀ ∧ d iStar = k + 2) := by
          by_cases h : iStar = W.s₀
          · exact Or.inl h
          · rcases hd_vals iStar h with h1 | h2
            · exact False.elim (hcase1 ⟨h, le_of_lt (h1 ▸ hk1_i_lt)⟩)
            · exact Or.inr ⟨h, h2⟩
        have hs₀_ge_i : w iStar 0 * σ iStar - ((k + 2 : ℕ) : ℤ) * Ws iStar ≤
            w W.s₀ 0 * σ W.s₀ - ((k + 2 : ℕ) : ℤ) * Ws W.s₀ := by
          rcases hi_or with rfl | ⟨hne, hdi2⟩
          · exact le_refl _
          · have hsw := hswap_s₀ iStar hne
            rwa [hdi2] at hsw
        have hi_gt_negW : -Ws iStar < w iStar 0 * σ iStar - ((k + 2 : ℕ) : ℤ) * Ws iStar := by
          have hm := mul_lt_mul_of_pos_right hk1_i_lt (hσ_pos iStar)
          have h1 : ((k + 2 : ℕ) : ℤ) * Ws iStar = ((k + 1 : ℕ) : ℤ) * Ws iStar + Ws iStar := by
            push_cast; ring
          have hid : ((k + 1 : ℕ) : ℤ) * w iStar 1 * σ iStar = ((k + 1 : ℕ) : ℤ) * Ws iStar := by
            dsimp [Ws]; ring
          linarith
        have hWs_i_le_Whi : Ws iStar ≤ W_hi := by
          refine Finset.le_inf' hShi_ne Ws ?_
          intro u hu_Shi
          rcases (Finset.mem_filter.mp hu_Shi).2 with ⟨hu_ne_s₀, hdu2⟩
          by_cases hui : u = iStar
          · rw [hui]
          have hrem : M1p % 3 = 0 ∨ M1p % 3 = 1 ∨ M1p % 3 = 2 := by omega
          have hWs_i_le_sp_of_eq : iStar = W.s₀ → Ws iStar ≤ Ws Wp.s₀ := by
            intro hEq
            have hsp_ne : Wp.s₀ ≠ W.s₀ := hEq ▸ hi_ne_sp.symm
            have h1 := hswapp_s₀ iStar hi_ne_sp
            rw [hdp_i_eq_k] at h1
            have h2 := hswap_s₀ Wp.s₀ hsp_ne
            rw [← hEq] at h2
            rcases hd_vals Wp.s₀ hsp_ne with hd1 | hd2
            · rw [hd1] at h2
              have e1 : ((k + 1 : ℕ) : ℤ) * Ws Wp.s₀ = (k : ℤ) * Ws Wp.s₀ + Ws Wp.s₀ := by
                push_cast; ring
              have e2 : ((k + 1 : ℕ) : ℤ) * Ws iStar = (k : ℤ) * Ws iStar + Ws iStar := by
                push_cast; ring
              linarith
            · rw [hd2] at h2
              have e1 : ((k + 2 : ℕ) : ℤ) * Ws Wp.s₀ = (k : ℤ) * Ws Wp.s₀ + 2 * Ws Wp.s₀ := by
                push_cast; ring
              have e2 : ((k + 2 : ℕ) : ℤ) * Ws iStar = (k : ℤ) * Ws iStar + 2 * Ws iStar := by
                push_cast; ring
              linarith
          rcases hrem with hr0 | hr1 | hr2
          · have hu1 := oneZeroEquitBase_eq_hi_mod0 hM₁_eq hr0 (W.π_ne_zero hu_ne_s₀) hdu2
            rcases hi_or with hEq | ⟨hi_ne, hdi2⟩
            · have hsp_le := hWs_i_le_sp_of_eq hEq
              have hsp_ne : Wp.s₀ ≠ W.s₀ := hEq ▸ hi_ne_sp.symm
              rcases hd_vals Wp.s₀ hsp_ne with hd1 | hd2
              · exact le_trans hsp_le (hswap_pair u Wp.s₀ hu_ne_s₀ hsp_ne hdu2 hd1)
              · have hsp1 := oneZeroEquitBase_eq_hi_mod0 hM₁_eq hr0 (W.π_ne_zero hsp_ne) hd2
                have hu_eq : u = Wp.s₀ := W.π.injective (hu1.trans hsp1.symm)
                rwa [hu_eq]
            · have hi1 := oneZeroEquitBase_eq_hi_mod0 hM₁_eq hr0 (W.π_ne_zero hi_ne) hdi2
              exact False.elim (hui (W.π.injective (hu1.trans hi1.symm)))
          · let a₁ : Fin 4 := (Wp.π).symm 1
            have ha₁_πp : Wp.π a₁ = 1 := Equiv.apply_symm_apply Wp.π 1
            have ha₁_ne_sp : a₁ ≠ Wp.s₀ := fun h => by
              rw [h, Wp.π_s₀] at ha₁_πp; exact absurd ha₁_πp (by decide)
            have hdp_a₁ : dp a₁ = k + 1 := by
              change oneZeroEquitBase M1p (Wp.π a₁) 1 = M1p / 3 + 1
              rw [ha₁_πp]; exact oneZeroEquitBase_one_mod1 hr1
            have ha₁_ne_i : a₁ ≠ iStar := fun h => by rw [h, hdp_i_eq_k] at hdp_a₁; omega
            have hWs_i_le_a₁ : Ws iStar ≤ Ws a₁ :=
              hswapp_pair a₁ iStar ha₁_ne_sp hi_ne_sp hdp_a₁ hdp_i_eq_k
            let b₁ : Fin 4 := W.π.symm 3
            have hb₁_π : W.π b₁ = 3 := Equiv.apply_symm_apply W.π 3
            have hb₁_ne_s₀ : b₁ ≠ W.s₀ := fun h => by
              rw [h, W.π_s₀] at hb₁_π; exact absurd hb₁_π (by decide)
            have hd_b₁ : d b₁ = k + 1 := by
              change oneZeroEquitBase M₁ (W.π b₁) 1 = M1p / 3 + 1
              rw [hb₁_π]; exact oneZeroEquitBase_three_add4_mod1 hM₁_eq hr1
            have hWs_b₁_le_u : Ws b₁ ≤ Ws u :=
              hswap_pair u b₁ hu_ne_s₀ hb₁_ne_s₀ hdu2 hd_b₁
            have hb₁_ne_u : b₁ ≠ u := fun h => by rw [h, hdu2] at hd_b₁; omega
            by_cases ha₁_s₀ : a₁ = W.s₀
            · have hsp_ne_s₀ : Wp.s₀ ≠ W.s₀ := ha₁_s₀ ▸ ha₁_ne_sp.symm
              have hsw_p := hswapp_s₀ a₁ ha₁_ne_sp
              rw [hdp_a₁, ha₁_s₀] at hsw_p
              rcases hd_vals Wp.s₀ hsp_ne_s₀ with hd_sp1 | hd_sp2
              · have hu_ne_sp : u ≠ Wp.s₀ := fun h => by rw [h, hd_sp1] at hdu2; omega
                have h3 := three_cycle_le_of_max hv_max hu_ne_s₀.symm hsp_ne_s₀.symm hu_ne_sp
                rw [hv_ne W.s₀ u hu_ne_s₀, hv_ne u Wp.s₀ hsp_ne_s₀, hv_s₀ Wp.s₀,
                  hv_s₀ W.s₀, hv_ne u u hu_ne_s₀, hv_ne Wp.s₀ Wp.s₀ hsp_ne_s₀,
                  hdu2, hd_sp1] at h3
                have e1 : ((k + 2 : ℕ) : ℤ) * Ws W.s₀ = ((k + 1 : ℕ) : ℤ) * Ws W.s₀ + Ws W.s₀ := by
                  push_cast; ring
                have e2 : ((k + 2 : ℕ) : ℤ) * Ws u - ((k + 1 : ℕ) : ℤ) * Ws u = Ws u := by
                  push_cast; ring
                have hWs_s₀_le_u : Ws W.s₀ ≤ Ws u := by linarith
                exact le_trans (ha₁_s₀ ▸ hWs_i_le_a₁) hWs_s₀_le_u
              · have hsw_c := hswap_s₀ Wp.s₀ hsp_ne_s₀
                rw [hd_sp2] at hsw_c
                have e1 : ((k + 2 : ℕ) : ℤ) * Ws Wp.s₀ =
                    ((k + 1 : ℕ) : ℤ) * Ws Wp.s₀ + Ws Wp.s₀ := by push_cast; ring
                have e2 : ((k + 2 : ℕ) : ℤ) * Ws W.s₀ =
                    ((k + 1 : ℕ) : ℤ) * Ws W.s₀ + Ws W.s₀ := by push_cast; ring
                have hWs_s₀_le_sp : Ws W.s₀ ≤ Ws Wp.s₀ := by linarith
                by_cases hu_sp : u = Wp.s₀
                · rw [hu_sp]; exact le_trans (ha₁_s₀ ▸ hWs_i_le_a₁) hWs_s₀_le_sp
                · exfalso
                  rcases hi_or with hEq | ⟨hi_ne, hdi2⟩
                  · exact ha₁_ne_i (ha₁_s₀.trans hEq.symm)
                  · have hb₁_ne_sp : b₁ ≠ Wp.s₀ := fun h => by rw [h, hd_sp2] at hd_b₁; omega
                    have hi_eq_b₁ : iStar = b₁ := eq_of_fin4_compl_three
                      hu_ne_s₀.symm hsp_ne_s₀.symm hu_sp
                      hi_ne (Ne.symm hui) hi_ne_sp
                      hb₁_ne_s₀ hb₁_ne_u hb₁_ne_sp
                    rw [hi_eq_b₁, hd_b₁] at hdi2; omega
            · rcases hd_vals a₁ ha₁_s₀ with hd_a₁1 | hd_a₁2
              · have ha3 := oneZeroEquitBase_eq_lo_add4_mod1 hM₁_eq hr1 (W.π_ne_zero ha₁_s₀) hd_a₁1
                have ha_eq_b : a₁ = b₁ := W.π.injective (ha3.trans hb₁_π.symm)
                exact le_trans hWs_i_le_a₁ (ha_eq_b ▸ hWs_b₁_le_u)
              · by_cases hua₁ : u = a₁
                · rwa [hua₁]
                · rcases hi_or with hEq | ⟨hi_ne, hdi2⟩
                  · have hsp_le := hWs_i_le_sp_of_eq hEq
                    have hsp_ne : Wp.s₀ ≠ W.s₀ := hEq ▸ hi_ne_sp.symm
                    by_cases hu_sp : u = Wp.s₀
                    · rwa [hu_sp]
                    · have hb_eq_sp : b₁ = Wp.s₀ := eq_of_fin4_compl_three
                        hu_ne_s₀.symm (Ne.symm ha₁_s₀) hua₁
                        hb₁_ne_s₀ hb₁_ne_u (fun h => by rw [h, hd_a₁2] at hd_b₁; omega)
                        hsp_ne (Ne.symm hu_sp) ha₁_ne_sp.symm
                      exact le_trans hsp_le (hb_eq_sp ▸ hWs_b₁_le_u)
                  · exfalso
                    have hb_ne_a₁ : b₁ ≠ a₁ := fun h => by rw [h, hd_a₁2] at hd_b₁; omega
                    have hb_ne_i : b₁ ≠ iStar := fun h => by rw [h, hdi2] at hd_b₁; omega
                    have h1 := eq_of_fin4_compl_three
                      hu_ne_s₀.symm (Ne.symm ha₁_s₀) hua₁
                      hb₁_ne_s₀ hb₁_ne_u hb_ne_a₁
                      hi_ne (Ne.symm hui) ha₁_ne_i.symm
                    exact hb_ne_i h1
          · have hi3 := oneZeroEquitBase_eq_lo_mod2 hr2 (Wp.π_ne_zero hi_ne_sp) hdp_i_eq_k
            by_cases hu_sp : u = Wp.s₀
            · subst u
              rcases hi_or with hEq | ⟨hi_ne, _⟩
              · exact hWs_i_le_sp_of_eq hEq
              · have hs₀_ne_sp : W.s₀ ≠ Wp.s₀ := hu_ne_s₀.symm
                have hdp_s₀ : dp W.s₀ = k + 1 := by
                  rcases hdp_vals W.s₀ hs₀_ne_sp with h0 | h1
                  · exfalso
                    have hs3 := oneZeroEquitBase_eq_lo_mod2 hr2 (Wp.π_ne_zero hs₀_ne_sp) h0
                    exact hi_ne (Wp.π.injective (hi3.trans hs3.symm))
                  · exact h1
                have hWs_i_le_s₀ : Ws iStar ≤ Ws W.s₀ :=
                  hswapp_pair W.s₀ iStar hs₀_ne_sp hi_ne_sp hdp_s₀ hdp_i_eq_k
                have hsw_p := hswapp_s₀ W.s₀ hs₀_ne_sp
                rw [hdp_s₀] at hsw_p
                have hsw_c := hswap_s₀ Wp.s₀ hu_ne_s₀
                rw [hdu2] at hsw_c
                have e1 : ((k + 2 : ℕ) : ℤ) * Ws Wp.s₀ =
                    ((k + 1 : ℕ) : ℤ) * Ws Wp.s₀ + Ws Wp.s₀ := by push_cast; ring
                have e2 : ((k + 2 : ℕ) : ℤ) * Ws W.s₀ =
                    ((k + 1 : ℕ) : ℤ) * Ws W.s₀ + Ws W.s₀ := by push_cast; ring
                linarith
            · have hdp_u : dp u = k + 1 := by
                rcases hdp_vals u hu_sp with h0 | h1
                · exfalso
                  have hu3 := oneZeroEquitBase_eq_lo_mod2 hr2 (Wp.π_ne_zero hu_sp) h0
                  exact hui (Wp.π.injective (hu3.trans hi3.symm))
                · exact h1
              exact hswapp_pair u iStar hu_sp hi_ne_sp hdp_u hdp_i_eq_k
        linarith
  have hM₁_div : (M₁ + 2) / 3 - 1 = k + 1 := by dsimp [k]; omega
  rw [← hM₁_div] at hObl1
  exact efx0_of_equitWaterfill_bounds hpos hallA W hObl1 hObl2

/-- Oriented `(4, 0)` all-same sub-favorite closure via downward induction from `p = m 1 / 4` to `0`. -/
private theorem exists_one_zero_all_A_subfav
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hallA : ∀ i : Fin 4, w i 2 < w i 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let p : ℕ := m 1 / 4
  let f : Fin 4 → Fin 3 := fun _ => 1
  let S12 : Set (Fin 3) := {g : Fin 3 | g = 1 ∨ g = 2}
  have hfS : ∀ j : Fin 4, f j ∈ S12 := fun _ => Or.inl rfl
  have hfavS : ∀ i : Fin 4, ∀ g ∈ S12, w i g ≤ w i (f i) := by
    intro i g hg
    rcases hg with rfl | rfl
    · exact le_refl _
    · exact le_of_lt (hallA i)
  have hmax_eq : ∀ i : Fin 4, max (w i 1) (w i 2) = w i (f i) := fun i =>
    max_eq_left (le_of_lt (hallA i))
  have hlift : ∀ (q : ℕ), 4 * q ≤ m 1 →
      ∀ (y : Fin 4 → Fin 3 → ℕ),
        IsTypeCountAlloc
          (fun g : Fin 3 => if g = 0 then 1 else if g = 1 then m 1 - 4 * q else m 2) y →
        IsTypeCountEFX0 w y →
        (∀ i j : Fin 4, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) →
        ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
    intro q h4q y hy_alloc hy_efx hy_catch
    refine ⟨fun i g => y i g + if g = f i then q else 0, ?_, ?_⟩
    · have ha := isTypeCountAlloc_add_subfavRound_mul hy_alloc f q
      intro g
      fin_cases g
      · have hg := ha 0
        have h0 : (Finset.univ.filter (fun i : Fin 4 => f i = 0)).card = 0 := by dsimp [f]; decide
        simpa [h0, hm0] using hg
      · have hg := ha 1
        have h1 : (Finset.univ.filter (fun i : Fin 4 => f i = 1)).card = 4 := by dsimp [f]; decide
        dsimp only at hg
        simp only [(by decide : (1 : Fin 3) ≠ 0), ↓reduceIte, h1] at hg
        exact hg.trans (by rw [mul_comm q 4]; exact Nat.sub_add_cancel h4q)
      · have hg := ha 2
        have h2 : (Finset.univ.filter (fun i : Fin 4 => f i = 2)).card = 0 := by dsimp [f]; decide
        simpa [h2] using hg
    · refine isTypeCountEFX0_add_subfavRound_mul hfS hfavS hy_efx q (fun _ i j => ?_)
      rw [← hmax_eq i]; exact hy_catch i j
  have hind : ∀ s : ℕ, s ≤ p →
      (∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x) ∨
      ∃ W : EquitWaterfillWitness w (m 1 - 4 * (p - s)) (m 2), IsTypeCountEFX0 w W.x := by
    intro s
    induction s with
    | zero =>
        intro _
        right
        let Wb := mkEquitWaterfillWitness hpos (m 1 - 4 * (p - 0)) (m 2)
        exact ⟨Wb, equitWaterfill_efx0_base hpos hallA (by omega) (by dsimp [p]; omega) Wb⟩
    | succ s ih =>
        intro hs_le
        rcases ih (by omega) with hex | ⟨Wp, hefx_prev⟩
        · exact Or.inl hex
        · by_cases hcatch : ∀ i j : Fin 4,
              typeVal (w i) (Wp.x j) ≤ typeVal (w i) (Wp.x i) + max (w i 1) (w i 2)
          · exact Or.inl (hlift (p - s) (by dsimp [p]; omega) Wp.x Wp.hx_alloc hefx_prev hcatch)
          · right
            have hEq : m 1 - 4 * (p - (s + 1)) = (m 1 - 4 * (p - s)) + 4 := by
              dsimp [p] at hs_le ⊢; omega
            let Wn := mkEquitWaterfillWitness hpos (m 1 - 4 * (p - (s + 1))) (m 2)
            exact ⟨Wn, equitWaterfill_efx0_step hpos hallA hEq Wp hefx_prev hcatch Wn⟩
  rcases hind p (le_refl p) with hex | ⟨W0, hefx_zero⟩
  · exact hex
  · refine ⟨W0.x, ?_, hefx_zero⟩
    intro g
    have hg := W0.hx_alloc g
    change (∑ i : Fin 4, W0.x i g) = _ at hg
    change (∑ i : Fin 4, W0.x i g) = m g
    rw [hg]
    fin_cases g <;> simp [hm0]

/-- **Unconditional `m₀ = 1` All-Same Sub-Favorite Complete `EFX₀` Theorem**:
Whenever `m 0 = 1 < |N₀|` on four agents (`Fin 4`) and all four agents agree on the strict order
between types `1` and `2` (`(∀ i, w i 2 < w i 1) ∨ (∀ i, w i 1 < w i 2)`), a complete
`IsTypeCountEFX0 w` allocation of `m` exists across all `(m 1, m 2) ∈ ℕ²`. -/
theorem exists_typeCount_efx0_one_zero_all_same_subfav
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hsame : (∀ i : Fin 4, w i 2 < w i 1) ∨ (∀ i : Fin 4, w i 1 < w i 2)) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  rcases hsame with hallA | hallB
  · exact exists_one_zero_all_A_subfav hpos hm0 hm0_lt hallA
  · let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
    let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
    let m' : Fin 3 → ℕ := fun k => m (sw k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
    have hN₀_eq : (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
        (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)) := by
      ext i; simp [w', sw, and_comm]
    rcases exists_one_zero_all_A_subfav (m := m') hpos' hm0 (hN₀_eq ▸ hm0_lt)
      (fun i => by simpa [w', sw] using hallB i) with ⟨x', hx'_alloc, hx'_efx⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k => x' i (sw k)
    have hx_val : ∀ i j : Fin 4, typeVal (w i) (x j) = typeVal (w' i) (x' j) := by
      intro i j; rw [typeVal_fin3, typeVal_fin3]; simp [w', x, sw]; ring
    refine ⟨x, ?_, ?_⟩
    · intro k; have h := hx'_alloc (sw k); fin_cases k <;> simpa [x, m', sw] using h
    · intro i j k hxk
      rw [hx_val i j, hx_val i i]
      simpa [w', hsw_inv k] using hx'_efx i j (sw k) hxk

/-- **Maximum-`q*` Mixed Low-Surplus Reduction for `m₀ = 1` on Four Agents**:
Combining `exists_typeCount_efx0_one_zero_all_same_subfav`,
`exists_typeCount_efx0_one_zero_scarce_subfav`, `exists_efx0_or_frozen_envies_two_types`, and
`one_zero_catch_dichotomy` eliminates post-peeling `hcatch` across all `m 0 = 1` profiles,
reducing complete `IsTypeCountEFX0 w` existence to solving un-lifted (`q = 0`) instances
`m' = (1, M₁, M₂)` with `1 ≤ |A| ≤ 3`, `|A| ≤ M₁`, `|B| ≤ M₂`, unfreezability
`∀ s, w s 0 < M₁ * w s 1 + M₂ * w s 2`, and Low-Surplus
`∃ z* ∈ N₀, (M₁ - |A|) * w z* 1 + (M₂ - |B|) * w z* 2 + max (w z* 1) (w z* 2) < 3 * w z* 0`. -/
theorem one_zero_reduces_to_low_surplus_mixed
    (hmixed : ∀ (w : Fin 4 → Fin 3 → ℤ) (M₁ M₂ : ℕ),
      IsPosTypeProfile w →
      IsStrictTypeOrder w →
      (∀ c : Fin 3, (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2) →
      1 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card →
      1 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card →
      (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ 3 →
      (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card ≤ M₁ →
      (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card ≤ M₂ →
      (∀ s : Fin 4, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2) →
      (∃ zStar ∈ Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0),
        ((M₁ - (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card : ℕ) : ℤ) * w zStar 1 +
        ((M₂ - (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card : ℕ) : ℤ) * w zStar 2 +
        max (w zStar 1) (w zStar 2) < 3 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y)
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB; linarith [(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2]
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_filter, true_and]
    rcases lt_or_gt_of_ne (hstrict i (by decide : (1 : Fin 3) ≠ 2)) with h12 | h21
    · exact Or.inr h12
    · exact Or.inl h21
  have hAB_sum : A.card + B.card = 4 := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc; simpa using hc.symm
  -- Check `A.card = 4` or `B.card = 4`:
  by_cases hA4 : A.card = 4
  · refine exists_typeCount_efx0_one_zero_all_same_subfav hpos hm0 hm0_lt (Or.inl ?_)
    have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by rw [Fintype.card_fin]; exact hA4)
    intro i; have hi : i ∈ A := hAu ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  by_cases hB4 : B.card = 4
  · refine exists_typeCount_efx0_one_zero_all_same_subfav hpos hm0 hm0_lt (Or.inr ?_)
    have hBu : B = Finset.univ := Finset.eq_univ_of_card B (by rw [Fintype.card_fin]; exact hB4)
    intro i; have hi : i ∈ B := hBu ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have hA_ge1 : 1 ≤ A.card := by omega
  have hA_le3 : A.card ≤ 3 := by omega
  have hB_ge1 : 1 ≤ B.card := by omega
  -- Check scarce sub-favorite `m 1 < A.card ∨ m 2 < B.card`:
  by_cases hscarce : m 1 < A.card ∨ m 2 < B.card
  · exact exists_typeCount_efx0_one_zero_scarce_subfav hpos hstrict hm0 hm0_lt hscarce
  push Not at hscarce
  rcases hscarce with ⟨hm1_ge, hm2_ge⟩
  -- Sub-favorite lifting helper from any `q` satisfying `H₁ q`:
  let f : Fin 4 → Fin 3 := fun i => if w i 2 < w i 1 then 1 else 2
  let S12 : Set (Fin 3) := {k : Fin 3 | k = 1 ∨ k = 2}
  have hfS : ∀ j : Fin 4, f j ∈ S12 := by intro j; dsimp [f, S12]; split_ifs <;> simp
  have hfavS : ∀ i : Fin 4, ∀ k ∈ S12, w i k ≤ w i (f i) := by
    intro i k hk; dsimp [f]
    rcases hk with rfl | rfl
    · split_ifs with h <;> [exact le_refl _; exact le_of_not_gt h]
    · split_ifs with h <;> [exact le_of_lt h; exact le_refl _]
  have hw_f : ∀ i : Fin 4, w i (f i) = max (w i 1) (w i 2) := by
    intro i; dsimp [f]
    split_ifs with h
    · exact (max_eq_left (le_of_lt h)).symm
    · exact (max_eq_right (le_of_not_gt h)).symm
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
  have hf_card0 : (Finset.univ.filter (fun i : Fin 4 => f i = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; dsimp [f]; split_ifs <;> decide
  let H₁ : ℕ → Prop := fun q =>
    ∀ i ∈ N₀,
      3 * w i 0 ≤
        ((m 1 - q * A.card : ℕ) : ℤ) * w i 1 +
        ((m 2 - q * B.card : ℕ) : ℤ) * w i 2 +
        max (w i 1) (w i 2)
  have hlift_of_H₁ : ∀ (q : ℕ),
      q * A.card ≤ m 1 → q * B.card ≤ m 2 → H₁ q →
      ∀ (y : Fin 4 → Fin 3 → ℕ),
        IsTypeCountAlloc
          (fun k : Fin 3 =>
            if k = 0 then 1 else if k = 1 then m 1 - q * A.card else m 2 - q * B.card) y →
        IsTypeCountEFX0 w y →
        ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
    intro q hq1 hq2 hHq y hy_alloc hy_efx
    rcases one_zero_catch_dichotomy hpos rfl hy_alloc hy_efx with hcatch |
      ⟨_, iStar, _, _, _, _, hw10, hw20, _, hlt3⟩
    · refine ⟨fun i k => y i k + if k = f i then q else 0, ?_, ?_⟩
      · have ha := isTypeCountAlloc_add_subfavRound_mul hy_alloc f q
        intro k
        fin_cases k
        · have hk := ha 0
          simpa [hf_card0, hm0] using hk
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
        rw [hw_f i]; exact hcatch i j
    · exfalso
      have hiN₀ : iStar ∈ N₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ iStar, hw10, hw20⟩
      have hge := hHq iStar hiN₀
      simp only [(by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
        (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte, Fintype.card_fin] at hlt3
      have h41 : ((4 - 1 : ℕ) : ℤ) = 3 := by decide
      rw [h41] at hlt3
      linarith
  -- Solver for un-lifted `mR = (1, M₁, M₂)` using singleton frozen test + `hmixed`:
  have hsolve_base : ∀ (M₁ M₂ : ℕ),
      A.card ≤ M₁ → B.card ≤ M₂ →
      (∃ zStar ∈ N₀,
        ((M₁ - A.card : ℕ) : ℤ) * w zStar 1 + ((M₂ - B.card : ℕ) : ℤ) * w zStar 2 +
          max (w zStar 1) (w zStar 2) < 3 * w zStar 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y := by
    intro M₁ M₂ hM₁ hM₂ hlow
    let mR : Fin 3 → ℕ := fun k => if k = 0 then 1 else if k = 1 then M₁ else M₂
    by_cases hunf : ∀ s : Fin 4, w s 0 < (M₁ : ℤ) * w s 1 + (M₂ : ℤ) * w s 2
    · exact hmixed w M₁ M₂ hpos hstrict hmw (hm0 ▸ hm0_lt) hA_ge1 hA_le3 hM₁ hM₂ hunf hlow
    · push Not at hunf
      rcases hunf with ⟨s, hs_ge⟩
      rcases exists_efx0_or_frozen_envies_two_types hw_nn mR (S := ({s} : Finset (Fin 4)))
        (by rw [Finset.card_singleton]; rfl)
        (by rw [Finset.card_singleton, Fintype.card_fin]; decide) with hex | ⟨s', hs'S, hlt⟩
      · exact hex
      · exfalso
        have hEq : s' = s := Finset.mem_singleton.mp hs'S
        subst hEq
        dsimp [mR] at hlt
        linarith
  let p : ℕ := min (m 1 / A.card) (m 2 / B.card)
  have hp1 : p * A.card ≤ m 1 := by
    have : p ≤ m 1 / A.card := Nat.min_le_left _ _
    exact le_trans (Nat.mul_le_mul_right A.card this) (Nat.div_mul_le_self (m 1) A.card)
  have hp2 : p * B.card ≤ m 2 := by
    have : p ≤ m 2 / B.card := Nat.min_le_right _ _
    exact le_trans (Nat.mul_le_mul_right B.card this) (Nat.div_mul_le_self (m 2) B.card)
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
  by_cases hHp : H₁ p
  · rcases exists_typeCount_efx0_one_zero_scarce_subfav hpos hstrict
      (m := fun k => if k = 0 then 1 else if k = 1 then m 1 - p * A.card else m 2 - p * B.card)
      rfl (by simpa [hm0] using hm0_lt) (by simpa [A, B] using hp_rem) with ⟨y, hy_alloc, hy_efx⟩
    exact hlift_of_H₁ p hp1 hp2 hHp y hy_alloc hy_efx
  · by_cases hH0 : H₁ 0
    · have hEx : ∃ q : ℕ, ¬H₁ q := ⟨p, hHp⟩
      let q_bad : ℕ := Nat.find hEx
      have hq_bad_not : ¬H₁ q_bad := Nat.find_spec hEx
      have hq_bad_le_p : q_bad ≤ p := Nat.find_min' hEx hHp
      have hq_bad_pos : 1 ≤ q_bad := by
        by_contra h0
        have hEq : q_bad = 0 := by omega
        exact hq_bad_not (hEq ▸ hH0)
      let qStar : ℕ := q_bad - 1
      have hqStar_lt_p : qStar < p := by omega
      have hHqStar : H₁ qStar := by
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
      have hnot_next : ¬H₁ (qStar + 1) := by
        have hEq : qStar + 1 = q_bad := by omega
        rwa [hEq]
      dsimp [H₁] at hnot_next
      push Not at hnot_next
      rcases hnot_next with ⟨zStar, hzN₀, hz_lt⟩
      have hs1 : m 1 - (qStar + 1) * A.card = M₁ - A.card := by
        dsimp [M₁]; rw [add_mul, one_mul]; omega
      have hs2 : m 2 - (qStar + 1) * B.card = M₂ - B.card := by
        dsimp [M₂]; rw [add_mul, one_mul]; omega
      rw [hs1, hs2] at hz_lt
      rcases hsolve_base M₁ M₂ hM₁_ge hM₂_ge ⟨zStar, hzN₀, hz_lt⟩ with ⟨y, hy_alloc, hy_efx⟩
      exact hlift_of_H₁ qStar hq1 hq2 hHqStar y hy_alloc hy_efx
    · dsimp [H₁] at hH0
      push Not at hH0
      rcases hH0 with ⟨zStar, hzN₀, hz_lt⟩
      simp only [zero_mul, Nat.sub_zero] at hz_lt
      have hm1_sub : ((m 1 - A.card : ℕ) : ℤ) * w zStar 1 ≤ (m 1 : ℤ) * w zStar 1 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m 1) A.card)
          (le_of_lt (hpos zStar 1))
      have hm2_sub : ((m 2 - B.card : ℕ) : ℤ) * w zStar 2 ≤ (m 2 : ℤ) * w zStar 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m 2) B.card)
          (le_of_lt (hpos zStar 2))
      rcases hsolve_base (m 1) (m 2) hm1_ge hm2_ge
        ⟨zStar, hzN₀, by linarith⟩ with ⟨y, hy_alloc, hy_efx⟩
      refine ⟨y, ?_, hy_efx⟩
      intro k; have hk := hy_alloc k; fin_cases k <;> simpa [hm0] using hk

end OneZeroAllSameSubfav

end TruthMines.AdditiveEFX
