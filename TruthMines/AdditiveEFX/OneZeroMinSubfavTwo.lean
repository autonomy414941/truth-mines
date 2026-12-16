/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.OneZeroMinSubfav

/-!
# Unconditional `m₀ = 1, min(m₁, m₂) ≤ 2` Four-Agent Complete `EFX₀` Closure

Extending `exists_typeCount_efx0_one_zero_min_subfav_le_one`, this module closes the entire
`m 0 = 1, m 1 ≤ 2 ∨ m 2 ≤ 2` boundary unconditionally across all `m 1, m 2 ∈ ℕ` for four-agent
strict-order profiles satisfying `max_worst ≤ 2` and `1 < |N₀|`
(`exists_typeCount_efx0_one_zero_min_subfav_le_two`).

With this boundary proved, any remaining post-peeling `m 0 = 1` mixed low-surplus instance satisfies
`3 ≤ M₁ ∧ 3 ≤ M₂`, ensuring all three equitable sub-favorite parts in both `b = 2` and `b = 1` are
strictly positive.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section OneZeroMinSubfavTwo

private theorem typeVal_fin3_min2 (u : Fin 3 → ℤ) (c : Fin 3 → ℕ) :
    typeVal u c = (c 0 : ℤ) * u 0 + (c 1 : ℤ) * u 1 + (c 2 : ℤ) * u 2 := by
  unfold typeVal
  rw [Fin.sum_univ_three]

private theorem typeVal_waterfill_b1_scaled
    {u : Fin 3 → ℤ} {σ D : ℤ} (hσD : u 1 * σ = D) (b : Fin 3 → ℕ) (ci : ℕ) :
    typeVal u (fun k => b k + if k = 1 then ci else 0) * σ =
      typeVal u b * σ + (ci : ℤ) * D := by
  rw [typeVal_fin3_min2, typeVal_fin3_min2]
  simp only [(by decide : (0 : Fin 3) ≠ 1), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte, add_zero]
  push_cast
  calc ((b 0 : ℤ) * u 0 + ((b 1 : ℤ) + (ci : ℤ)) * u 1 + (b 2 : ℤ) * u 2) * σ
      = ((b 0 : ℤ) * u 0 + (b 1 : ℤ) * u 1 + (b 2 : ℤ) * u 2) * σ + (ci : ℤ) * (u 1 * σ) := by
          ring
    _ = ((b 0 : ℤ) * u 0 + (b 1 : ℤ) * u 1 + (b 2 : ℤ) * u 2) * σ + (ci : ℤ) * D := by
          rw [hσD]

/-- 5-comparator sorting network on `Fin 4`: every `f : Fin 4 → ℤ` admits a permutation
`e : Equiv.Perm (Fin 4)` with `f (e 0) ≤ f (e 1) ≤ f (e 2) ≤ f (e 3)`. -/
private theorem exists_sort_fin4 (f : Fin 4 → ℤ) :
    ∃ e : Equiv.Perm (Fin 4),
      f (e 0) ≤ f (e 1) ∧ f (e 1) ≤ f (e 2) ∧ f (e 2) ≤ f (e 3) := by
  let e1 : Equiv.Perm (Fin 4) := if f 1 < f 0 then Equiv.swap 0 1 else Equiv.refl _
  have h1 : f (e1 0) ≤ f (e1 1) := by dsimp [e1]; split_ifs <;> simp <;> omega
  let e2 : Equiv.Perm (Fin 4) :=
    (if f (e1 3) < f (e1 2) then Equiv.swap 2 3 else Equiv.refl _).trans e1
  have h2_01 : f (e2 0) ≤ f (e2 1) := by
    dsimp [e2]; split_ifs with h
    · have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
      have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
      rw [s0, s1]; exact h1
    · simpa using h1
  have h2_23 : f (e2 2) ≤ f (e2 3) := by
    dsimp [e2]; split_ifs with h
    · have h23 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
      have h32 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
      rw [h23, h32]; omega
    · simp; omega
  let e3 : Equiv.Perm (Fin 4) :=
    (if f (e2 2) < f (e2 0) then Equiv.swap 0 2 else Equiv.refl _).trans e2
  have h3 : f (e3 0) ≤ f (e3 1) ∧ f (e3 0) ≤ f (e3 2) ∧ f (e3 0) ≤ f (e3 3) ∧
      (f (e3 2) ≤ f (e3 1) ∨ f (e3 2) ≤ f (e3 3)) := by
    dsimp [e3]; split_ifs with h
    · have s0 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by decide
      have s1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
      have s2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
      have s3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
      rw [s0, s1, s2, s3]; omega
    · simp; omega
  let e4 : Equiv.Perm (Fin 4) :=
    (if f (e3 3) < f (e3 1) then Equiv.swap 1 3 else Equiv.refl _).trans e3
  have h4 : f (e4 0) ≤ f (e4 1) ∧ f (e4 0) ≤ f (e4 2) ∧
      f (e4 1) ≤ f (e4 3) ∧ f (e4 2) ≤ f (e4 3) := by
    dsimp [e4]; split_ifs with h
    · have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
      have s1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
      have s2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
      have s3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
      rw [s0, s1, s2, s3]; omega
    · simp; omega
  let e5 : Equiv.Perm (Fin 4) :=
    (if f (e4 2) < f (e4 1) then Equiv.swap 1 2 else Equiv.refl _).trans e4
  refine ⟨e5, ?_⟩
  dsimp [e5]; split_ifs with h
  · have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    have s1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
    have s2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
    have s3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
    rw [s0, s1, s2, s3]; omega
  · simp; omega

/-! ### Part 1: `(|A|, |B|) = (3, 1)` with `m = (1, M₁, 2)` and `3 ≤ M₁` -/

/-- `(3, 1)` Branch 1 (`α 3 ≤ α a* + 2 * γ 3 - γ 2 - D`):
`a* ↦ (1,0,0)`, `3 ↦ (0,0,2)`, others `0`, `b = 1` waterfill of `M₁ ≥ 3`. -/
private theorem three_one_m2_br1
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ : ℕ} (hM₁ : 3 ≤ M₁)
    (aStar : Fin 4) (ha_ne3 : aStar ≠ 3)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ2 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ3 : (∏ l : Fin 4, w l 1) <
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (ha_gt_D : (∏ l : Fin 4, w l 1) <
      w aStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase aStar, w l 1))
    (ha_max : ∀ u : Fin 4, u ≠ 3 →
      w u 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase u, w l 1) ≤
      w aStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase aStar, w l 1))
    (hbr1 : w 3 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1) ≤
      w aStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase aStar, w l 1) +
      2 * (w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1)) -
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) -
      ∏ l : Fin 4, w l 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 ≤ γ 2 at hγ1; change γ 2 < D at hγ2; change D < γ 3 at hγ3
  change D < α aStar at ha_gt_D
  change α 3 ≤ α aStar + 2 * γ 3 - γ 2 - D at hbr1
  have hmax0 : α 0 ≤ α aStar := ha_max 0 (by decide)
  have hmax1 : α 1 ≤ α aStar := ha_max 1 (by decide)
  have hmax2 : α 2 ≤ α aStar := ha_max 2 (by decide)
  have ha_cases : aStar = 0 ∨ aStar = 1 ∨ aStar = 2 := by
    fin_cases aStar <;> simp at ha_ne3 ⊢
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = aStar then (if k = 0 then 1 else 0)
    else if i = 3 then (if k = 2 then 2 else 0)
    else 0
  let Pb3 : ℤ := min (2 * γ 3) (2 * γ 3 - α 3 + α aStar)
  let P : Fin 4 → ℤ := fun i =>
    if i = aStar then α aStar else if i = 3 then Pb3 else 0
  have hPb3_ge : γ 2 + D ≤ Pb3 := le_min (by linarith) (by linarith)
  have hPb3_le1 : Pb3 ≤ 2 * γ 3 := min_le_left _ _
  have hPb3_le2 : Pb3 ≤ 2 * γ 3 - α 3 + α aStar := min_le_right _ _
  have hy_scaled : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i =
        if j = aStar then α i else if j = 3 then 2 * γ i else 0 := by
    intro i j
    rcases ha_cases with rfl | rfl | rfl <;> fin_cases j <;> rw [typeVal_fin3_min2] <;>
      simp [y, α, γ] <;> ring
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i; rw [hy_scaled i i]
    rcases ha_cases with rfl | rfl | rfl <;> fin_cases i <;> simp [P] <;> linarith
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i := by
    intro i j
    have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
    rw [hy_scaled i j, hy_scaled i i]
    rcases ha_cases with rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [P] <;> linarith
  rcases exists_explicit_walrasian_waterfill 2 (b := 1) (fun i => hpos i 1) y P M₁
    hsurp hwal with ⟨c, hc_sum, hx_alloc_y, hc_water, _, _, hefx_mk⟩
  change ∀ u v : Fin 4, 1 ≤ c v → P v + ((c v - 1 : ℕ) : ℤ) * D ≤ P u + (c u : ℤ) * D at hc_water
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 1 then c i else 0
  refine ⟨x, ?_, hefx_mk ?_⟩
  · intro k
    rw [hx_alloc_y k]
    rcases ha_cases with rfl | rfl | rfl <;> fin_cases k <;> rw [Fin.sum_univ_four] <;> simp [y]
  · have hc_zero_pos : c 3 = 0 → ∀ i : Fin 4, i ≠ aStar → i ≠ 3 → 1 ≤ c i := by
      intro hc3 i hi_a hi_3
      by_contra hci0
      have hci : c i = 0 := by omega
      have hPi : P i = 0 := by simp [P, hi_a, hi_3]
      have hca0 : c aStar = 0 := by
        by_contra hca
        have hw := hc_water i aStar (by omega)
        have hPa : P aStar = α aStar := by simp [P]
        rw [hPa, hPi, hci] at hw
        simp at hw
        have hnn : 0 ≤ ((c aStar - 1 : ℕ) : ℤ) * D :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
        linarith
      have hall_le1 : ∀ u : Fin 4, u ≠ aStar → u ≠ 3 → c u ≤ 1 := by
        intro u hu_a hu_3
        by_contra hgt
        have hw := hc_water i u (by omega)
        have hPu : P u = 0 := by simp [P, hu_a, hu_3]
        rw [hPu, hPi, hci] at hw
        simp at hw
        have hle : ((c u - 1 : ℕ) : ℤ) ≤ 0 := by nlinarith
        have hnat : c u - 1 ≤ 0 := by exact_mod_cast hle
        omega
      have hsum4 : c 0 + c 1 + c 2 + c 3 = M₁ := by
        simpa [Fin.sum_univ_four, add_assoc] using hc_sum
      rcases ha_cases with rfl | rfl | rfl <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci hi_a hi_3 <;>
        simp at hi_a hi_3 <;>
        [have := hall_le1 2 (by decide) (by decide);
         have := hall_le1 1 (by decide) (by decide);
         have := hall_le1 2 (by decide) (by decide);
         have := hall_le1 0 (by decide) (by decide);
         have := hall_le1 1 (by decide) (by decide);
         have := hall_le1 0 (by decide) (by decide)] <;> omega
    intro i j k
    refine ⟨?_, ?_⟩
    · intro hcj0 hyjk
      have hxi_nn : 0 ≤ typeVal (w i) (x i) := typeVal_nonneg (hw_nn i) (x i)
      by_cases hja : j = aStar
      · subst hja
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢
        · have h0 : typeVal (w i) (y j) - w i 0 = 0 := by rw [typeVal_fin3_min2]; simp [y]
          linarith
        · simp [y] at hyjk
        · simp [y] at hyjk
      · by_cases hj3 : j = 3
        · subst hj3
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢
          · simp [y, ha_ne3.symm] at hyjk
          · simp [y, ha_ne3.symm] at hyjk
          · suffices hmul : (typeVal (w i) (y 3) - w i 2) * σ i ≤ typeVal (w i) (x i) * σ i from
              le_of_mul_le_mul_right hmul (hσ_pos i)
            have hy3 : (typeVal (w i) (y 3) - w i 2) * σ i = γ i := by
              rw [typeVal_fin3_min2]; dsimp [y, γ]
              simp only [ha_ne3.symm, ↓reduceIte]; push_cast; ring
            rw [hy3]
            have hci_nn : 0 ≤ (c i : ℤ) * D :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
            have hxi_sc : typeVal (w i) (x i) * σ i =
                typeVal (w i) (y i) * σ i + (c i : ℤ) * D :=
              typeVal_waterfill_b1_scaled (hσD i) (y i) (c i)
            rw [hxi_sc, hy_scaled i i]
            by_cases hia : i = aStar
            · subst hia
              have hγa : γ i < D := by rcases ha_cases with rfl | rfl | rfl <;> linarith
              simp; linarith
            · by_cases hi3 : i = 3
              · subst hi3; simp [ha_ne3.symm]; linarith
              · have hc1 : 1 ≤ c i := hc_zero_pos hcj0 i hia hi3
                have hcD : (1 : ℤ) * D ≤ (c i : ℤ) * D :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (le_of_lt hD_pos)
                have hγi : γ i < D := by
                  fin_cases i <;>
                    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi3 ⊢ <;>
                    simp at hi3 <;> linarith
                simp [hia, hi3]; linarith
        · simp [y, hja, hj3] at hyjk
    · intro _ hkb hyjk
      right; left
      have hsurp_i : P i ≤ typeVal (w i) (y i) * σ i := hsurp i
      change (typeVal (w i) (y j) - w i k) * σ i + D ≤ P j + (typeVal (w i) (y i) * σ i - P i)
      by_cases hja : j = aStar
      · subst hja
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
        · have h0 : (typeVal (w i) (y j) - w i 0) * σ i = 0 := by
            rw [typeVal_fin3_min2]; simp [y]
          have hPa : P j = α j := by simp [P]
          rw [h0, hPa]; linarith
        · exact False.elim (hkb rfl)
        · simp [y] at hyjk
      · by_cases hj3 : j = 3
        · subst hj3
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
          · simp [y, ha_ne3.symm] at hyjk
          · exact False.elim (hkb rfl)
          · have h2 : (typeVal (w i) (y 3) - w i 2) * σ i = γ i := by
              rw [typeVal_fin3_min2]; dsimp [y, γ]
              simp only [ha_ne3.symm, ↓reduceIte]; push_cast; ring
            have hP3 : P 3 = Pb3 := by simp [P, ha_ne3.symm]
            rw [h2, hP3]
            by_cases hi3 : i = 3
            · subst hi3
              have hy3_self : typeVal (w 3) (y 3) * σ 3 = 2 * γ 3 := by
                rw [hy_scaled 3 3]; simp [ha_ne3.symm]
              rw [hy3_self, hP3]; linarith
            · have hγi : γ i ≤ γ 2 := by
                fin_cases i <;>
                  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi3 ⊢ <;>
                  simp at hi3 <;> linarith
              linarith
        · simp [y, hja, hj3] at hyjk
/-- `(3, 1)` Direct Branch `f1` (`M₁ % 3 ≤ 1`):
`0 ↦ (0,p₀,0), 1 ↦ (0,p₂,1), 2 ↦ (0,p₂,1), 3 ↦ (1,0,0)` when `((p₂ - 1 : ℕ) : ℤ) * D + γ 3 ≤ α 3`. -/
private theorem three_one_m2_f1
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ p₀ p₂ : ℕ} (hp₂_pos : 1 ≤ p₂) (hp_sum : p₀ + p₂ + p₂ = M₁)
    (hp₀_lo : p₂ ≤ p₀) (hp₀_hi : p₀ ≤ p₂ + 1)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ2 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ3 : (∏ l : Fin 4, w l 1) <
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hf1 : ((p₂ - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) +
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1) ≤
      w 3 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 ≤ γ 2 at hγ1; change γ 2 < D at hγ2; change D < γ 3 at hγ3
  change ((p₂ - 1 : ℕ) : ℤ) * D + γ 3 ≤ α 3 at hf1
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = 0 then (if k = 1 then p₀ else 0)
    else if i = 1 ∨ i = 2 then (if k = 1 then p₂ else if k = 2 then 1 else 0)
    else (if k = 0 then 1 else 0)
  refine ⟨x, ?_, ?_⟩
  · intro k; fin_cases k <;> rw [Fin.sum_univ_four] <;> (simp [x]; try omega)
  · intro i j k hxk
    suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
      le_of_mul_le_mul_right hmul (hσ_pos i)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        if v = 0 then (p₀ : ℤ) * D
        else if v = 1 ∨ v = 2 then (p₂ : ℤ) * D + γ u
        else α u := by
      intro u v; fin_cases v <;> rw [typeVal_fin3_min2]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]
      · simp [x]; rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]
      · simp [x, α]
    rw [sub_mul, hx_sc i j, hx_sc i i]
    have hp2_sub : ((p₂ - 1 : ℕ) : ℤ) = (p₂ : ℤ) - 1 := by omega
    have hp2_D : (p₂ : ℤ) * D = ((p₂ - 1 : ℕ) : ℤ) * D + D := by rw [hp2_sub]; ring
    have hp0_ge : (p₂ : ℤ) * D ≤ (p₀ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₀_lo) (le_of_lt hD_pos)
    have hp0_le : (p₀ : ℤ) * D ≤ (p₂ : ℤ) * D + D := by
      have : (p₀ : ℤ) ≤ (p₂ : ℤ) + 1 := by exact_mod_cast hp₀_hi
      have hm := mul_le_mul_of_nonneg_right this (le_of_lt hD_pos)
      linarith
    have hp2D_nn : 0 ≤ (p₂ : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
    have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
    have hγ_pos : 0 < γ i := mul_pos (hpos i 2) (hσ_pos i)
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · change (if (1 : Fin 4) = 0 then _ else _) - γ i ≤ _
      fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · change (if (2 : Fin 4) = 0 then _ else _) - γ i ≤ _
      fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · change (if (3 : Fin 4) = 0 then _ else _) - α i ≤ _
      fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · simp [x] at hxk

/-- `(3, 1)` Direct Branch `f2` (`M₁ % 3 = 2`):
`0 ↦ (0,p₂+1,0), 1 ↦ (0,p₂+1,0), 2 ↦ (0,p₂,2), 3 ↦ (1,0,0)` when `((p₂ - 1 : ℕ) : ℤ) * D + 2 * γ 3 ≤ α 3`. -/
private theorem three_one_m2_f2
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ p₂ : ℕ} (hp₂_pos : 1 ≤ p₂) (hp_sum : (p₂ + 1) + (p₂ + 1) + p₂ = M₁)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ2 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ3 : (∏ l : Fin 4, w l 1) <
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hf2 : ((p₂ - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) +
      2 * (w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1)) ≤
      w 3 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 ≤ γ 2 at hγ1; change γ 2 < D at hγ2; change D < γ 3 at hγ3
  change ((p₂ - 1 : ℕ) : ℤ) * D + 2 * γ 3 ≤ α 3 at hf2
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = 0 ∨ i = 1 then (if k = 1 then p₂ + 1 else 0)
    else if i = 2 then (if k = 1 then p₂ else if k = 2 then 2 else 0)
    else (if k = 0 then 1 else 0)
  refine ⟨x, ?_, ?_⟩
  · intro k; fin_cases k <;> rw [Fin.sum_univ_four] <;> (simp [x]; try omega)
  · intro i j k hxk
    suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
      le_of_mul_le_mul_right hmul (hσ_pos i)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        if v = 0 ∨ v = 1 then ((p₂ : ℤ) + 1) * D
        else if v = 2 then (p₂ : ℤ) * D + 2 * γ u
        else α u := by
      intro u v; fin_cases v <;> rw [typeVal_fin3_min2]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]; dsimp [γ]; ring
      · simp [x, α]
    rw [sub_mul, hx_sc i j, hx_sc i i]
    have hp2_sub : ((p₂ - 1 : ℕ) : ℤ) = (p₂ : ℤ) - 1 := by omega
    have hp2_D : (p₂ : ℤ) * D = ((p₂ - 1 : ℕ) : ℤ) * D + D := by rw [hp2_sub]; ring
    have hp2D_nn : 0 ≤ (p₂ : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
    have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
    have hγ_pos : 0 < γ i := mul_pos (hpos i 2) (hσ_pos i)
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · change (if (2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1 then _ else _) - γ i ≤ _
      fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · change (if (3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1 then _ else _) - α i ≤ _
      fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · simp [x] at hxk

/-- `(3, 1)` Direct Branch `d3`:
`0 ↦ (0,p₀,0), 1 ↦ (0,p₁,0), 2 ↦ (0,p₂,1), 3 ↦ (1,0,1)`. -/
private theorem three_one_m2_d3
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ p₀ p₁ p₂ : ℕ} (hp₂_pos : 1 ≤ p₂) (hp_sum : p₀ + p₁ + p₂ = M₁)
    (hp₁_lo : p₂ ≤ p₁) (hp₀_lo : p₁ ≤ p₀) (hp₀_hi : p₀ ≤ p₂ + 1)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ2 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ3 : (∏ l : Fin 4, w l 1) <
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hα0 : w 0 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      (p₀ : ℤ) * ∏ l : Fin 4, w l 1)
    (hα1 : w 1 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      (p₁ : ℤ) * ∏ l : Fin 4, w l 1)
    (hα2 : w 2 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) ≤
      (p₂ : ℤ) * (∏ l : Fin 4, w l 1) +
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hd3_0 : ((p₀ - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) ≤
      w 3 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1) +
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hd3_2 : ((p₂ - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) ≤
      w 3 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 ≤ γ 2 at hγ1; change γ 2 < D at hγ2; change D < γ 3 at hγ3
  change α 0 ≤ (p₀ : ℤ) * D at hα0; change α 1 ≤ (p₁ : ℤ) * D at hα1
  change α 2 ≤ (p₂ : ℤ) * D + γ 2 at hα2
  change ((p₀ - 1 : ℕ) : ℤ) * D ≤ α 3 + γ 3 at hd3_0
  change ((p₂ - 1 : ℕ) : ℤ) * D ≤ α 3 at hd3_2
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = 0 then (if k = 1 then p₀ else 0)
    else if i = 1 then (if k = 1 then p₁ else 0)
    else if i = 2 then (if k = 1 then p₂ else if k = 2 then 1 else 0)
    else (if k = 0 ∨ k = 2 then 1 else 0)
  refine ⟨x, ?_, ?_⟩
  · intro k; fin_cases k <;> rw [Fin.sum_univ_four] <;> (simp [x]; try omega)
  · intro i j k hxk
    suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
      le_of_mul_le_mul_right hmul (hσ_pos i)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        if v = 0 then (p₀ : ℤ) * D
        else if v = 1 then (p₁ : ℤ) * D
        else if v = 2 then (p₂ : ℤ) * D + γ u
        else α u + γ u := by
      intro u v; fin_cases v <;> rw [typeVal_fin3_min2]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]
      · simp [x, α, γ]; ring
    rw [sub_mul, hx_sc i j, hx_sc i i]
    have hp2_sub : ((p₂ - 1 : ℕ) : ℤ) = (p₂ : ℤ) - 1 := by omega
    have hp0_sub : ((p₀ - 1 : ℕ) : ℤ) = (p₀ : ℤ) - 1 := by omega
    have hp2_D : (p₂ : ℤ) * D = ((p₂ - 1 : ℕ) : ℤ) * D + D := by rw [hp2_sub]; ring
    have hp0_D : (p₀ : ℤ) * D = ((p₀ - 1 : ℕ) : ℤ) * D + D := by rw [hp0_sub]; ring
    have hp1_ge : (p₂ : ℤ) * D ≤ (p₁ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₁_lo) (le_of_lt hD_pos)
    have hp0_ge : (p₁ : ℤ) * D ≤ (p₀ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₀_lo) (le_of_lt hD_pos)
    have hp0_le : (p₀ : ℤ) * D ≤ (p₂ : ℤ) * D + D := by
      have : (p₀ : ℤ) ≤ (p₂ : ℤ) + 1 := by exact_mod_cast hp₀_hi
      have hm := mul_le_mul_of_nonneg_right this (le_of_lt hD_pos)
      linarith
    have hp2D_ge1 : (1 : ℤ) * D ≤ (p₂ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂_pos) (le_of_lt hD_pos)
    have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
    have hγ_pos : 0 < γ i := mul_pos (hpos i 2) (hσ_pos i)
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · simp [x] at hxk
    · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · change (if (2 : Fin 4) = 0 then _ else _) - γ i ≤ _
      fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · change (if (3 : Fin 4) = 0 then _ else _) - α i ≤ _
      fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · simp [x] at hxk
    · change (if (3 : Fin 4) = 0 then _ else _) - γ i ≤ _
      fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
/-- `(3, 1)` Combined Waterfill Branch `comb`:
`3 ↦ (1,0,2)` at `P 3 = α 3 + 2 * γ 3`, others `0` at `P = 0`, `b = 1` waterfill of `M₁`. -/
private theorem three_one_m2_comb
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ : ℕ} (h2_le_p₂ : 2 ≤ M₁ / 3)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ2 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ3 : (∏ l : Fin 4, w l 1) <
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hα3_gt : (∏ l : Fin 4, w l 1) <
      w 3 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hmb : ∀ u : Fin 4, u ≠ 3 →
      w u 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase u, w l 1) +
      w u 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase u, w l 1) +
      (∏ l : Fin 4, w l 1) ≤
      w 3 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1) +
      2 * (w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1)))
    (hma : ∀ u : Fin 4, u ≠ 3 →
      w u 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase u, w l 1) +
      w u 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase u, w l 1) ≤
      ((M₁ / 3 : ℕ) : ℤ) * ∏ l : Fin 4, w l 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  let p₂ : ℕ := M₁ / 3
  change γ 0 ≤ γ 1 at hγ0; change γ 1 ≤ γ 2 at hγ1; change γ 2 < D at hγ2; change D < γ 3 at hγ3
  change D < α 3 at hα3_gt; change 2 ≤ p₂ at h2_le_p₂
  have hmb0 := hmb 0 (by decide); change α 0 + γ 0 + D ≤ α 3 + 2 * γ 3 at hmb0
  have hmb1 := hmb 1 (by decide); change α 1 + γ 1 + D ≤ α 3 + 2 * γ 3 at hmb1
  have hmb2 := hmb 2 (by decide); change α 2 + γ 2 + D ≤ α 3 + 2 * γ 3 at hmb2
  have hma0 := hma 0 (by decide); change α 0 + γ 0 ≤ (p₂ : ℤ) * D at hma0
  have hma1 := hma 1 (by decide); change α 1 + γ 1 ≤ (p₂ : ℤ) * D at hma1
  have hma2 := hma 2 (by decide); change α 2 + γ 2 ≤ (p₂ : ℤ) * D at hma2
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = 3 then (if k = 0 then 1 else if k = 2 then 2 else 0) else 0
  let P : Fin 4 → ℤ := fun i => if i = 3 then α 3 + 2 * γ 3 else 0
  have hy_scaled : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i = if j = 3 then α i + 2 * γ i else 0 := by
    intro i j; fin_cases j <;> rw [typeVal_fin3_min2] <;> (simp [y, α, γ]; try ring)
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i; rw [hy_scaled i i]; fin_cases i <;> simp [P]
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i := by
    intro i j; rw [hy_scaled i j, hy_scaled i i]
    have hγ_pos0 : 0 < γ 0 := mul_pos (hpos 0 2) (hσ_pos 0)
    fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
  rcases exists_explicit_walrasian_waterfill 2 (b := 1) (fun i => hpos i 1) y P M₁
    hsurp hwal with ⟨c, hc_sum, hx_alloc_y, hc_water, _, _, hefx_mk⟩
  change ∀ u v : Fin 4, 1 ≤ c v → P v + ((c v - 1 : ℕ) : ℤ) * D ≤ P u + (c u : ℤ) * D at hc_water
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 1 then c i else 0
  refine ⟨x, ?_, hefx_mk ?_⟩
  · intro k; rw [hx_alloc_y k]; fin_cases k <;> rw [Fin.sum_univ_four] <;> simp [y]
  · have hc_ge_p₂ : c 3 = 0 → ∀ u : Fin 4, u ≠ 3 → p₂ ≤ c u := by
      intro hc3 u hu3
      have hstep : ∀ v₁ v₂ : Fin 4, v₁ ≠ 3 → v₂ ≠ 3 → c v₂ ≤ c v₁ + 1 := by
        intro v₁ v₂ hv₁ hv₂
        by_cases hcv₂ : c v₂ = 0
        · omega
        · have hw := hc_water v₁ v₂ (by omega)
          have h1 : P v₁ = 0 := by simp [P, hv₁]
          have h2 : P v₂ = 0 := by simp [P, hv₂]
          rw [h1, h2, zero_add, zero_add] at hw
          have hle : ((c v₂ - 1 : ℕ) : ℤ) ≤ (c v₁ : ℤ) := le_of_mul_le_mul_right hw hD_pos
          have hnat : c v₂ - 1 ≤ c v₁ := by exact_mod_cast hle
          omega
      have hsum3 : c 0 + c 1 + c 2 = M₁ := by
        have hs : c 0 + c 1 + c 2 + c 3 = M₁ := by
          simpa [Fin.sum_univ_four, add_assoc] using hc_sum
        omega
      have hs0 := hstep u 0 hu3 (by decide)
      have hs1 := hstep u 1 hu3 (by decide)
      have hs2 := hstep u 2 hu3 (by decide)
      have hdiv := Nat.div_add_mod M₁ 3
      dsimp [p₂]
      fin_cases u <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu3 hs0 hs1 hs2 ⊢ <;>
        simp at hu3 <;> omega
    intro i j k
    refine ⟨?_, ?_⟩
    · intro hcj0 hyjk
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hcj0 hyjk ⊢
      · simp [y] at hyjk
      · simp [y] at hyjk
      · simp [y] at hyjk
      · by_cases hi3 : i = 3
        · subst hi3
          have hxi : typeVal (w 3) (y 3) ≤ typeVal (w 3) (x 3) := by
            rw [typeVal_fin3_min2, typeVal_fin3_min2]; dsimp [x]
            linarith [mul_nonneg (Nat.cast_nonneg (c 3)) (le_of_lt (hpos 3 1))]
          linarith [hpos 3 k]
        · suffices hmul : (typeVal (w i) (y 3) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
            le_of_mul_le_mul_right hmul (hσ_pos i)
          have hci_ge : p₂ ≤ c i := hc_ge_p₂ hcj0 i hi3
          have hci_D : (p₂ : ℤ) * D ≤ (c i : ℤ) * D :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hci_ge) (le_of_lt hD_pos)
          have hp2_ge2 : (2 : ℤ) * D ≤ (p₂ : ℤ) * D :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h2_le_p₂) (le_of_lt hD_pos)
          have hxi_sc : typeVal (w i) (x i) * σ i = (c i : ℤ) * D := by
            rw [typeVal_fin3_min2]; simp [x, y, hi3]; rw [mul_assoc, hσD i]
          rw [sub_mul, hy_scaled i 3, hxi_sc]; simp only [↓reduceIte]
          have hγ_pos0 : 0 < γ 0 := mul_pos (hpos 0 2) (hσ_pos 0)
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢
          · change α i + 2 * γ i - α i ≤ (c i : ℤ) * D
            fin_cases i <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi3 hci_D ⊢ <;>
              simp at hi3 <;> linarith
          · simp [y] at hyjk
          · change α i + 2 * γ i - γ i ≤ (c i : ℤ) * D
            fin_cases i <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi3 hci_D ⊢ <;>
              simp at hi3 <;> linarith
    · intro _ hkb hyjk
      right; left
      have hsurp_i : P i ≤ typeVal (w i) (y i) * σ i := hsurp i
      change (typeVal (w i) (y j) - w i k) * σ i + D ≤ P j + (typeVal (w i) (y i) * σ i - P i)
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
      · simp [y] at hyjk
      · simp [y] at hyjk
      · simp [y] at hyjk
      · have hP3 : P 3 = α 3 + 2 * γ 3 := by simp [P]
        rw [hP3]
        have hγ_pos0 : 0 < γ 0 := mul_pos (hpos 0 2) (hσ_pos 0)
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
        · have h0 : (typeVal (w i) (y 3) - w i 0) * σ i = 2 * γ i := by
            rw [typeVal_fin3_min2]; dsimp [y, γ]; ring
          rw [h0]
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hsurp_i ⊢ <;> linarith
        · exact False.elim (hkb rfl)
        · have h2 : (typeVal (w i) (y 3) - w i 2) * σ i = α i + γ i := by
            rw [typeVal_fin3_min2]; dsimp [y, α, γ]; ring
          rw [h2]
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hsurp_i ⊢ <;> linarith

/-- Master canonically-sorted `(3, 1)` solver at `m = (1, M₁, 2)` (`3 ≤ M₁`). -/
private theorem exists_sorted_three_one_m2_eq_two
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ : ℕ} (hM₁ : 3 ≤ M₁)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ2 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ3 : (∏ l : Fin 4, w l 1) <
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hN₀ : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 ≤ γ 2 at hγ1; change γ 2 < D at hγ2; change D < γ 3 at hγ3
  let A : Finset (Fin 4) := {0, 1, 2}
  have hA_ne : A.Nonempty := ⟨0, by simp [A]⟩
  rcases Finset.exists_max_image A α hA_ne with ⟨aStar, ha_A, ha_maxA⟩
  have ha_ne3 : aStar ≠ 3 := by intro h; subst h; simp [A] at ha_A
  have ha_max : ∀ u : Fin 4, u ≠ 3 → α u ≤ α aStar := by
    intro u hu3; apply ha_maxA; fin_cases u <;> simp [A] at hu3 ⊢
  -- At least one agent in `{0, 1, 2}` lies in `N₀`, so `D < α aStar`:
  have ha_gt_D : D < α aStar := by
    let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
    change 2 ≤ N₀.card at hN₀
    have hsub : ¬ N₀ ⊆ ({3} : Finset (Fin 4)) := by
      intro hs; have hc := Finset.card_le_card hs; simp at hc; omega
    rcases Finset.not_subset.mp hsub with ⟨z, hzN, hz3⟩
    have hz_ne3 : z ≠ 3 := by simpa using hz3
    have hz10 : w z 1 < w z 0 := (Finset.mem_filter.mp hzN).2.1
    have hDz : D < α z := by rw [← hσD z]; exact mul_lt_mul_of_pos_right hz10 (hσ_pos z)
    exact lt_of_lt_of_le hDz (ha_max z hz_ne3)
  by_cases hbr1 : α 3 ≤ α aStar + 2 * γ 3 - γ 2 - D
  · exact three_one_m2_br1 hpos hM₁ aStar ha_ne3 hγ0 hγ1 hγ2 hγ3 ha_gt_D ha_max hbr1
  push Not at hbr1
  have hγ_pos0 : 0 < γ 0 := mul_pos (hpos 0 2) (hσ_pos 0)
  have hα3_gt : D < α 3 := by linarith
  have hmb : ∀ u : Fin 4, u ≠ 3 → α u + γ u + D ≤ α 3 + 2 * γ 3 := by
    intro u hu3
    have hu_le : α u ≤ α aStar := ha_max u hu3
    have hγu : γ u ≤ γ 2 := by
      fin_cases u <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu3 ⊢ <;>
        simp at hu3 <;> linarith
    linarith
  let p₂ : ℕ := M₁ / 3
  let p₁ : ℕ := M₁ / 3 + if 2 ≤ M₁ % 3 then 1 else 0
  let p₀ : ℕ := M₁ / 3 + if 1 ≤ M₁ % 3 then 1 else 0
  have hp₂_pos : 1 ≤ p₂ := by dsimp [p₂]; omega
  have hp2_sub : ((p₂ - 1 : ℕ) : ℤ) = (p₂ : ℤ) - 1 := by omega
  have hp_sum : p₀ + p₁ + p₂ = M₁ := by
    have hdiv := Nat.div_add_mod M₁ 3
    have hmod := Nat.mod_lt M₁ (by omega : 0 < 3)
    dsimp [p₀, p₁, p₂]; split_ifs <;> omega
  by_cases hmod2 : M₁ % 3 = 2
  · have hp0_eq : p₀ = p₂ + 1 := by dsimp [p₀, p₂]; simp [hmod2]
    have hp1_eq : p₁ = p₂ + 1 := by dsimp [p₁, p₂]; simp [hmod2]
    by_cases hf2 : ((p₂ - 1 : ℕ) : ℤ) * D + 2 * γ 3 ≤ α 3
    · exact three_one_m2_f2 hpos hp₂_pos (by omega) hγ0 hγ1 hγ2 hγ3 hf2
    push Not at hf2
    have ha_lt : α aStar < (p₂ : ℤ) * D + γ 2 := by
      have : ((p₂ - 1 : ℕ) : ℤ) * D + D = (p₂ : ℤ) * D := by rw [hp2_sub]; ring
      linarith
    by_cases hd3 : ((p₂ - 1 : ℕ) : ℤ) * D ≤ α 3
    · refine three_one_m2_d3 hpos hp₂_pos hp_sum (by omega) (by omega) (by omega)
        hγ0 hγ1 hγ2 hγ3 ?_ ?_ ?_ ?_ hd3
      · rw [hp0_eq]; push_cast; linarith [ha_max 0 (by decide)]
      · rw [hp1_eq]; push_cast; linarith [ha_max 1 (by decide)]
      · linarith [ha_max 2 (by decide)]
      · have hsub0 : ((p₀ - 1 : ℕ) : ℤ) = (p₂ : ℤ) := by omega
        have : ((p₂ - 1 : ℕ) : ℤ) * D + D = (p₂ : ℤ) * D := by rw [hp2_sub]; ring
        rw [hsub0]; linarith
    push Not at hd3
    have hp2_D : ((p₂ - 1 : ℕ) : ℤ) * D + D = (p₂ : ℤ) * D := by rw [hp2_sub]; ring
    have hma : ∀ u : Fin 4, u ≠ 3 → α u + γ u ≤ (p₂ : ℤ) * D := by
      intro u hu3
      have hu_le : α u ≤ α aStar := ha_max u hu3
      have hγu : γ u ≤ γ 2 := by
        fin_cases u <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu3 ⊢ <;>
          simp at hu3 <;> linarith
      linarith
    have h2D_lt : 2 * D < (p₂ : ℤ) * D := by linarith
    have h2_le_p₂ : 2 ≤ p₂ := by
      have : (2 : ℤ) < (p₂ : ℤ) := by nlinarith
      omega
    exact three_one_m2_comb hpos h2_le_p₂ hγ0 hγ1 hγ2 hγ3 hα3_gt hmb hma
  · have hp1_eq : p₁ = p₂ := by
      have hmod := Nat.mod_lt M₁ (by omega : 0 < 3)
      dsimp [p₁, p₂]; split_ifs <;> omega
    have hp0_bds : p₂ ≤ p₀ ∧ p₀ ≤ p₂ + 1 := by dsimp [p₀, p₂]; split_ifs <;> omega
    by_cases hf1 : ((p₂ - 1 : ℕ) : ℤ) * D + γ 3 ≤ α 3
    · exact three_one_m2_f1 hpos hp₂_pos (by omega) hp0_bds.1 hp0_bds.2 hγ0 hγ1 hγ2 hγ3 hf1
    push Not at hf1
    have ha_lt_p2 : α aStar < (p₂ : ℤ) * D := by
      have : ((p₂ - 1 : ℕ) : ℤ) * D + D = (p₂ : ℤ) * D := by rw [hp2_sub]; ring
      linarith
    have hp1_ge : (p₂ : ℤ) * D ≤ (p₁ : ℤ) * D := by rw [hp1_eq]
    have hp0_ge : (p₂ : ℤ) * D ≤ (p₀ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp0_bds.1) (le_of_lt hD_pos)
    by_cases hd3 : ((p₂ - 1 : ℕ) : ℤ) * D ≤ α 3
    · refine three_one_m2_d3 hpos hp₂_pos hp_sum (by omega) (by omega) hp0_bds.2
        hγ0 hγ1 hγ2 hγ3 ?_ ?_ ?_ ?_ hd3
      · linarith [ha_max 0 (by decide)]
      · linarith [ha_max 1 (by decide)]
      · linarith [ha_max 2 (by decide)]
      · have hp0_sub : ((p₀ - 1 : ℕ) : ℤ) ≤ ((p₂ - 1 : ℕ) : ℤ) + 1 := by omega
        have hm := mul_le_mul_of_nonneg_right hp0_sub (le_of_lt hD_pos)
        linarith
    push Not at hd3
    have hma : ∀ u : Fin 4, u ≠ 3 → α u + γ u ≤ (p₂ : ℤ) * D := by
      intro u hu3
      have hu_le : α u ≤ α aStar := ha_max u hu3
      have hγu : γ u ≤ γ 2 := by
        fin_cases u <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hu3 ⊢ <;>
          simp at hu3 <;> linarith
      have : ((p₂ - 1 : ℕ) : ℤ) * D + D = (p₂ : ℤ) * D := by rw [hp2_sub]; ring
      linarith
    have h2D_lt : 2 * D < (p₂ : ℤ) * D := by
      have : ((p₂ - 1 : ℕ) : ℤ) * D + D = (p₂ : ℤ) * D := by rw [hp2_sub]; ring
      linarith
    have h2_le_p₂ : 2 ≤ p₂ := by
      have : (2 : ℤ) < (p₂ : ℤ) := by nlinarith
      omega
    exact three_one_m2_comb hpos h2_le_p₂ hγ0 hγ1 hγ2 hγ3 hα3_gt hmb hma
/-! ### Part 2: `(|A|, |B|) = (2, 2)` with `m = (1, M₁, 2)` and `2 ≤ M₁` -/

/-- `(2, 2)` Waterfill Branch `wfa`:
`aStar ∈ {0, 1}` gets `(1,0,0)` at `P aStar = α aStar`, `1 - aStar ↦ 0` at `P = 0`, and
`2, 3 ↦ (0,0,1)` at `Pb = min (γ 2) (min (γ 2 - α 2 + α aStar) (γ 3 - α 3 + α aStar))`. -/
private theorem two_two_m2_wfa
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w) (M₁ : ℕ)
    (aStar : Fin 4) (ha_01 : aStar = 0 ∨ aStar = 1)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ2 : (∏ l : Fin 4, w l 1) <
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ3 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) ≤
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (ha_max0 : w 0 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w aStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase aStar, w l 1))
    (ha_max1 : w 1 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      w aStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase aStar, w l 1))
    (ha_ge_D : (∏ l : Fin 4, w l 1) ≤
      w aStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase aStar, w l 1))
    (hb2 : w 2 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) ≤
      w aStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase aStar, w l 1) +
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) - ∏ l : Fin 4, w l 1)
    (hb3 : w 3 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1) ≤
      w aStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase aStar, w l 1) +
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1) - ∏ l : Fin 4, w l 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 < D at hγ1; change D < γ 2 at hγ2; change γ 2 ≤ γ 3 at hγ3
  change α 0 ≤ α aStar at ha_max0; change α 1 ≤ α aStar at ha_max1; change D ≤ α aStar at ha_ge_D
  change α 2 ≤ α aStar + γ 2 - D at hb2; change α 3 ≤ α aStar + γ 3 - D at hb3
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = aStar then (if k = 0 then 1 else 0)
    else if i = 2 ∨ i = 3 then (if k = 2 then 1 else 0)
    else 0
  let Pb : ℤ := min (γ 2) (min (γ 2 - α 2 + α aStar) (γ 3 - α 3 + α aStar))
  let P : Fin 4 → ℤ := fun i =>
    if i = aStar then α aStar else if i = 2 ∨ i = 3 then Pb else 0
  have hD_le_Pb : D ≤ Pb := le_min (le_of_lt hγ2) (le_min (by linarith) (by linarith))
  have hPb_le_γ2 : Pb ≤ γ 2 := min_le_left _ _
  have hPb_le_sw2 : Pb ≤ γ 2 - α 2 + α aStar := le_trans (min_le_right _ _) (min_le_left _ _)
  have hPb_le_sw3 : Pb ≤ γ 3 - α 3 + α aStar := le_trans (min_le_right _ _) (min_le_right _ _)
  have hy_scaled : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i =
        if j = aStar then α i else if j = 2 ∨ j = 3 then γ i else 0 := by
    intro i j
    rcases ha_01 with rfl | rfl <;> fin_cases j <;> rw [typeVal_fin3_min2] <;> simp [y, α, γ]
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i; rw [hy_scaled i i]
    rcases ha_01 with rfl | rfl <;> fin_cases i <;> simp [P] <;> linarith
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i := by
    intro i j
    have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
    rw [hy_scaled i j, hy_scaled i i]
    rcases ha_01 with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [P] <;> linarith
  rcases exists_explicit_walrasian_waterfill 2 (b := 1) (fun i => hpos i 1) y P M₁
    hsurp hwal with ⟨c, _, hx_alloc_y, _, _, _, hefx_mk⟩
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 1 then c i else 0
  refine ⟨x, ?_, hefx_mk ?_⟩
  · intro k; rw [hx_alloc_y k]
    rcases ha_01 with rfl | rfl <;> fin_cases k <;> rw [Fin.sum_univ_four] <;> simp [y]
  · intro i j k
    have hxi_nn : 0 ≤ typeVal (w i) (x i) := typeVal_nonneg (hw_nn i) (x i)
    refine ⟨?_, ?_⟩
    · intro _ hyjk
      rcases ha_01 with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢ <;>
        first
        | (dsimp [y] at hyjk; exact False.elim ((by decide : ¬ 1 ≤ 0) hyjk))
        | (rw [typeVal_fin3_min2]; dsimp [y]; simp; linarith)
    · intro _ hkb hyjk
      right; left
      have hsurp_i : P i ≤ typeVal (w i) (y i) * σ i := hsurp i
      change (typeVal (w i) (y j) - w i k) * σ i + D ≤ P j + (typeVal (w i) (y i) * σ i - P i)
      rcases ha_01 with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢ <;>
        first
        | exact False.elim (hkb rfl)
        | (dsimp [y] at hyjk; exact False.elim ((by decide : ¬ 1 ≤ 0) hyjk))
        | (rw [typeVal_fin3_min2]; dsimp [y, P]; simp; linarith)

/-- `(2, 2)` Direct Branch `sp1`:
`0 ↦ (0,p₀,0), 1 ↦ (0,p₁,1), bDiff ↦ (1,0,0), 5 - bDiff ↦ (0,p₂,1)`. -/
private theorem two_two_m2_sp1
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ p₀ p₁ p₂ : ℕ} (hp₁_pos : 1 ≤ p₁) (hp_sum : p₀ + p₁ + p₂ = M₁)
    (hp₁_lo : p₂ ≤ p₁) (hp₀_lo : p₁ ≤ p₀) (hp₀_hi : p₀ ≤ p₁ + 1) (hp₀_hi2 : p₀ ≤ p₂ + 1)
    (bDiff : Fin 4) (hb_23 : bDiff = 2 ∨ bDiff = 3)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ2 : (∏ l : Fin 4, w l 1) <
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ3 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) ≤
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hsp : ((p₁ - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) +
      w bDiff 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bDiff, w l 1) ≤
      w bDiff 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bDiff, w l 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 < D at hγ1; change D < γ 2 at hγ2; change γ 2 ≤ γ 3 at hγ3
  change ((p₁ - 1 : ℕ) : ℤ) * D + γ bDiff ≤ α bDiff at hsp
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = 0 then (if k = 1 then p₀ else 0)
    else if i = 1 then (if k = 1 then p₁ else if k = 2 then 1 else 0)
    else if i = bDiff then (if k = 0 then 1 else 0)
    else (if k = 1 then p₂ else if k = 2 then 1 else 0)
  refine ⟨x, ?_, ?_⟩
  · intro k
    rcases hb_23 with rfl | rfl <;> fin_cases k <;> rw [Fin.sum_univ_four] <;>
      (simp [x]; try omega)
  · intro i j k hxk
    suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
      le_of_mul_le_mul_right hmul (hσ_pos i)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        if v = 0 then (p₀ : ℤ) * D
        else if v = 1 then (p₁ : ℤ) * D + γ u
        else if v = bDiff then α u
        else (p₂ : ℤ) * D + γ u := by
      intro u v
      rcases hb_23 with rfl | rfl <;> fin_cases v <;> rw [typeVal_fin3_min2]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [add_mul, mul_assoc (p₁ : ℤ), hσD u]
      · simp [x, α]
      · simp [x]; rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [add_mul, mul_assoc (p₁ : ℤ), hσD u]
      · simp [x]; rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]
      · simp [x, α]
    rw [sub_mul, hx_sc i j, hx_sc i i]
    have hp1_sub : ((p₁ - 1 : ℕ) : ℤ) = (p₁ : ℤ) - 1 := by omega
    have hp1_D : (p₁ : ℤ) * D = ((p₁ - 1 : ℕ) : ℤ) * D + D := by rw [hp1_sub]; ring
    have hp1_ge : (p₂ : ℤ) * D ≤ (p₁ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₁_lo) (le_of_lt hD_pos)
    have hp0_ge : (p₁ : ℤ) * D ≤ (p₀ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₀_lo) (le_of_lt hD_pos)
    have hp0_le1 : (p₀ : ℤ) * D ≤ (p₁ : ℤ) * D + D := by
      have : (p₀ : ℤ) ≤ (p₁ : ℤ) + 1 := by exact_mod_cast hp₀_hi
      have hm := mul_le_mul_of_nonneg_right this (le_of_lt hD_pos); linarith
    have hp0_le2 : (p₀ : ℤ) * D ≤ (p₂ : ℤ) * D + D := by
      have : (p₀ : ℤ) ≤ (p₂ : ℤ) + 1 := by exact_mod_cast hp₀_hi2
      have hm := mul_le_mul_of_nonneg_right this (le_of_lt hD_pos); linarith
    have hp2D_nn : 0 ≤ (p₂ : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
    have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
    have hγ_pos : 0 < γ i := mul_pos (hpos i 2) (hσ_pos i)
    rcases hb_23 with rfl | rfl
    · fin_cases j <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
      · simp [x] at hxk
      · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · simp [x] at hxk
      · simp [x] at hxk
      · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · change (if (1 : Fin 4) = 0 then _ else _) - γ i ≤ _
        fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · change (if (2 : Fin 4) = 0 then _ else _) - α i ≤ _
        fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · simp [x] at hxk
      · simp [x] at hxk
      · simp [x] at hxk
      · have hp₂_pos : 1 ≤ p₂ := by simpa [x] using hxk
        have hp2_ge1 : (1 : ℤ) * D ≤ (p₂ : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂_pos) (le_of_lt hD_pos)
        rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · change (if (3 : Fin 4) = 0 then _ else _) - γ i ≤ _
        fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
    · fin_cases j <;> fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
      · simp [x] at hxk
      · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · simp [x] at hxk
      · simp [x] at hxk
      · rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · change (if (1 : Fin 4) = 0 then _ else _) - γ i ≤ _
        fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · simp [x] at hxk
      · have hp₂_pos : 1 ≤ p₂ := by simpa [x] using hxk
        have hp2_ge1 : (1 : ℤ) * D ≤ (p₂ : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂_pos) (le_of_lt hD_pos)
        rw [hσD i]; fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · change (if (2 : Fin 4) = 0 then _ else _) - γ i ≤ _
        fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · change (if (3 : Fin 4) = 0 then _ else _) - α i ≤ _
        fin_cases i <;> simp at hα_pos hγ_pos ⊢ <;> linarith
      · simp [x] at hxk
      · simp [x] at hxk

/-- `(2, 2)` Direct Branch `ov1` (`3 ≤ M₁`):
`0 ↦ (0,p₀,0), 1 ↦ (0,p₁,0), bStar ↦ (1,0,1), 5 - bStar ↦ (0,p₂,1)`. -/
private theorem two_two_m2_ov1
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ p₀ p₁ p₂ : ℕ} (hp₂_pos : 1 ≤ p₂) (hp_sum : p₀ + p₁ + p₂ = M₁)
    (hp₁_lo : p₂ ≤ p₁) (hp₀_lo : p₁ ≤ p₀) (hp₀_hi : p₀ ≤ p₂ + 1)
    (bStar bOth : Fin 4) (hb_pair : (bStar = 2 ∧ bOth = 3) ∨ (bStar = 3 ∧ bOth = 2))
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ2 : (∏ l : Fin 4, w l 1) <
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ3 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) ≤
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hα0 : w 0 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      (p₀ : ℤ) * ∏ l : Fin 4, w l 1)
    (hα1 : w 1 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      (p₁ : ℤ) * ∏ l : Fin 4, w l 1)
    (hαo : w bOth 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bOth, w l 1) ≤
      (p₂ : ℤ) * (∏ l : Fin 4, w l 1) +
      w bOth 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bOth, w l 1))
    (hov_0 : ((p₀ - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) ≤
      w bStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bStar, w l 1) +
      w bStar 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bStar, w l 1))
    (hov_2 : ((p₂ - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) ≤
      w bStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bStar, w l 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 < D at hγ1; change D < γ 2 at hγ2; change γ 2 ≤ γ 3 at hγ3
  change α 0 ≤ (p₀ : ℤ) * D at hα0; change α 1 ≤ (p₁ : ℤ) * D at hα1
  change α bOth ≤ (p₂ : ℤ) * D + γ bOth at hαo
  change ((p₀ - 1 : ℕ) : ℤ) * D ≤ α bStar + γ bStar at hov_0
  change ((p₂ - 1 : ℕ) : ℤ) * D ≤ α bStar at hov_2
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = 0 then (if k = 1 then p₀ else 0)
    else if i = 1 then (if k = 1 then p₁ else 0)
    else if i = bStar then (if k = 0 ∨ k = 2 then 1 else 0)
    else (if k = 1 then p₂ else if k = 2 then 1 else 0)
  refine ⟨x, ?_, ?_⟩
  · intro k
    rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> rw [Fin.sum_univ_four] <;>
      (simp [x]; try omega)
  · intro i j k hxk
    suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
      le_of_mul_le_mul_right hmul (hσ_pos i)
    have hx_sc : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
        if v = 0 then (p₀ : ℤ) * D
        else if v = 1 then (p₁ : ℤ) * D
        else if v = bStar then α u + γ u
        else (p₂ : ℤ) * D + γ u := by
      intro u v
      rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases v <;> rw [typeVal_fin3_min2]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x, α, γ]; ring
      · simp [x]; rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [mul_assoc, hσD u]
      · simp [x]; rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]
      · simp [x, α, γ]; ring
    rw [sub_mul, hx_sc i j, hx_sc i i]
    have hp2_sub : ((p₂ - 1 : ℕ) : ℤ) = (p₂ : ℤ) - 1 := by omega
    have hp0_sub : ((p₀ - 1 : ℕ) : ℤ) = (p₀ : ℤ) - 1 := by omega
    have hp2_D : (p₂ : ℤ) * D = ((p₂ - 1 : ℕ) : ℤ) * D + D := by rw [hp2_sub]; ring
    have hp0_D : (p₀ : ℤ) * D = ((p₀ - 1 : ℕ) : ℤ) * D + D := by rw [hp0_sub]; ring
    have hp1_ge : (p₂ : ℤ) * D ≤ (p₁ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₁_lo) (le_of_lt hD_pos)
    have hp0_ge : (p₁ : ℤ) * D ≤ (p₀ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₀_lo) (le_of_lt hD_pos)
    have hp0_le : (p₀ : ℤ) * D ≤ (p₂ : ℤ) * D + D := by
      have : (p₀ : ℤ) ≤ (p₂ : ℤ) + 1 := by exact_mod_cast hp₀_hi
      have hm := mul_le_mul_of_nonneg_right this (le_of_lt hD_pos); linarith
    have hp2_ge1 : (1 : ℤ) * D ≤ (p₂ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂_pos) (le_of_lt hD_pos)
    have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
    have hγ_pos : 0 < γ i := mul_pos (hpos i 2) (hσ_pos i)
    rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢ <;>
      first
      | (dsimp [x] at hxk; exact False.elim ((by decide : ¬ 1 ≤ 0) hxk))
      | (rw [hσD i]; fin_cases i <;>
           simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hα_pos hγ_pos ⊢ <;>
           simp <;> linarith)
      | (fin_cases i <;>
           simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hα_pos hγ_pos ⊢ <;>
           dsimp [α, γ] at * <;> simp <;> linarith)
/-- `(2, 2)` Waterfill Branch `wfd` (`3 ≤ M₁`):
`bStar ∈ {2, 3}` gets `(1,0,1)` at `P bStar = α bStar + γ 2`, `bOth ↦ (0,0,1)` at `P bOth = γ 2`,
`0, 1 ↦ 0` at `P = 0`, `b = 1` waterfill of `M₁`. -/
private theorem two_two_m2_wfd
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ : ℕ} (hM₁ : 3 ≤ M₁)
    (bStar bOth : Fin 4) (hb_pair : (bStar = 2 ∧ bOth = 3) ∨ (bStar = 3 ∧ bOth = 2))
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ2 : (∏ l : Fin 4, w l 1) <
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ3 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) ≤
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hb_max : w bOth 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bOth, w l 1) ≤
      w bStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bStar, w l 1))
    (hb_gt_D : (∏ l : Fin 4, w l 1) <
      w bStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bStar, w l 1))
    (hmb0 : w 0 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) +
      (∏ l : Fin 4, w l 1) ≤
      w bStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bStar, w l 1) +
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hmb1 : w 1 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) +
      (∏ l : Fin 4, w l 1) ≤
      w bStar 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bStar, w l 1) +
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hma0 : w 0 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      ((M₁ / 3 : ℕ) : ℤ) * ∏ l : Fin 4, w l 1)
    (hma1 : w 1 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) ≤
      ((M₁ / 3 : ℕ) : ℤ) * ∏ l : Fin 4, w l 1)
    (hmao : w bOth 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase bOth, w l 1) ≤
      ((M₁ / 3 : ℕ) : ℤ) * ∏ l : Fin 4, w l 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  let p₂ : ℕ := M₁ / 3
  have hp₂_pos : 1 ≤ p₂ := by dsimp [p₂]; omega
  change γ 0 ≤ γ 1 at hγ0; change γ 1 < D at hγ1; change D < γ 2 at hγ2; change γ 2 ≤ γ 3 at hγ3
  change α bOth ≤ α bStar at hb_max; change D < α bStar at hb_gt_D
  change α 0 + D ≤ α bStar + γ 2 at hmb0; change α 1 + D ≤ α bStar + γ 2 at hmb1
  change α 0 ≤ (p₂ : ℤ) * D at hma0; change α 1 ≤ (p₂ : ℤ) * D at hma1
  change α bOth ≤ (p₂ : ℤ) * D at hmao
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = bStar then (if k = 0 ∨ k = 2 then 1 else 0)
    else if i = bOth then (if k = 2 then 1 else 0)
    else 0
  let P : Fin 4 → ℤ := fun i =>
    if i = bStar then α bStar + γ 2 else if i = bOth then γ 2 else 0
  have hy_scaled : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i =
        if j = bStar then α i + γ i else if j = bOth then γ i else 0 := by
    intro i j
    rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases j <;> rw [typeVal_fin3_min2] <;>
      simp [y, α, γ] <;> ring
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i; rw [hy_scaled i i]
    rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp [P] <;> linarith
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i := by
    intro i j; rw [hy_scaled i j, hy_scaled i i]
    have hγ_pos0 : 0 < γ 0 := mul_pos (hpos 0 2) (hσ_pos 0)
    rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> fin_cases j <;>
      simp [P] <;> linarith
  rcases exists_explicit_walrasian_waterfill 2 (b := 1) (fun i => hpos i 1) y P M₁
    hsurp hwal with ⟨c, hc_sum, hx_alloc_y, hc_water, _, _, hefx_mk⟩
  change ∀ u v : Fin 4, 1 ≤ c v → P v + ((c v - 1 : ℕ) : ℤ) * D ≤ P u + (c u : ℤ) * D at hc_water
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 1 then c i else 0
  refine ⟨x, ?_, hefx_mk ?_⟩
  · intro k; rw [hx_alloc_y k]
    rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;>
      rw [Fin.sum_univ_four] <;> simp [y]
  · have hc01_ge : c bStar = 0 → p₂ ≤ c 0 ∧ p₂ ≤ c 1 ∧
        (p₂ : ℤ) * D ≤ γ bOth + (c bOth : ℤ) * D := by
      intro hcb0
      have h01_step : c 1 ≤ c 0 + 1 ∧ c 0 ≤ c 1 + 1 := by
        constructor
        · by_cases h1 : c 1 = 0
          · omega
          · have hw := hc_water 0 1 (by omega)
            have hP0 : P 0 = 0 := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
            have hP1 : P 1 = 0 := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
            rw [hP0, hP1, zero_add, zero_add] at hw
            have hle : ((c 1 - 1 : ℕ) : ℤ) ≤ (c 0 : ℤ) := le_of_mul_le_mul_right hw hD_pos
            have hnat : c 1 - 1 ≤ c 0 := by exact_mod_cast hle
            omega
        · by_cases h0 : c 0 = 0
          · omega
          · have hw := hc_water 1 0 (by omega)
            have hP0 : P 0 = 0 := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
            have hP1 : P 1 = 0 := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
            rw [hP0, hP1, zero_add, zero_add] at hw
            have hle : ((c 0 - 1 : ℕ) : ℤ) ≤ (c 1 : ℤ) := le_of_mul_le_mul_right hw hD_pos
            have hnat : c 0 - 1 ≤ c 1 := by exact_mod_cast hle
            omega
      have hco_le : ∀ u : Fin 4, (u = 0 ∨ u = 1) → c bOth ≤ c u := by
        intro u hu01
        by_cases hco : c bOth = 0
        · omega
        · have hw := hc_water u bOth (by omega)
          have hPu : P u = 0 := by
            rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu01 with rfl | rfl <;> simp [P]
          have hPo : P bOth = γ 2 := by
            rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
          rw [hPu, hPo, zero_add] at hw
          have hlt : (c bOth : ℤ) * D < (c u : ℤ) * D + D := by
            have hsub : ((c bOth - 1 : ℕ) : ℤ) = (c bOth : ℤ) - 1 := by omega
            have : ((c bOth - 1 : ℕ) : ℤ) * D = (c bOth : ℤ) * D - D := by rw [hsub]; ring
            linarith
          have hle : (c bOth : ℤ) < (c u : ℤ) + 1 := by nlinarith
          have hnat : c bOth < c u + 1 := by exact_mod_cast hle
          omega
      have hsum3 : c 0 + c 1 + c bOth = M₁ := by
        have hs : c 0 + c 1 + c 2 + c 3 = M₁ := by
          simpa [Fin.sum_univ_four, add_assoc] using hc_sum
        rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hco0 := hco_le 0 (Or.inl rfl)
      have hco1 := hco_le 1 (Or.inr rfl)
      have hdiv := Nat.div_add_mod M₁ 3
      have hp0_ge : p₂ ≤ c 0 := by dsimp [p₂]; omega
      have hp1_ge : p₂ ≤ c 1 := by dsimp [p₂]; omega
      refine ⟨hp0_ge, hp1_ge, ?_⟩
      have hγo_ge : γ 2 ≤ γ bOth := by
        rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      by_cases hco_big : p₂ ≤ c bOth + 1
      · have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast hco_big : (p₂ : ℤ) ≤ (c bOth : ℤ) + 1)
          (le_of_lt hD_pos)
        linarith
      · have hmax01 : p₂ + 1 ≤ c 0 ∨ p₂ + 1 ≤ c 1 := by dsimp [p₂] at hco_big ⊢; omega
        rcases hmax01 with hc0_hi | hc1_hi
        · have hw := hc_water bOth 0 (by omega)
          have hP0 : P 0 = 0 := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
          have hPo : P bOth = γ 2 := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
          rw [hP0, hPo, zero_add] at hw
          have hm := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : p₂ ≤ c 0 - 1) : (p₂ : ℤ) ≤ ((c 0 - 1 : ℕ) : ℤ))
            (le_of_lt hD_pos)
          linarith
        · have hw := hc_water bOth 1 (by omega)
          have hP1 : P 1 = 0 := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
          have hPo : P bOth = γ 2 := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
          rw [hP1, hPo, zero_add] at hw
          have hm := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : p₂ ≤ c 1 - 1) : (p₂ : ℤ) ≤ ((c 1 - 1 : ℕ) : ℤ))
            (le_of_lt hD_pos)
          linarith
    intro i j k
    have hxi_nn : 0 ≤ typeVal (w i) (x i) := typeVal_nonneg (hw_nn i) (x i)
    have hxi_sc : typeVal (w i) (x i) * σ i = typeVal (w i) (y i) * σ i + (c i : ℤ) * D :=
      typeVal_waterfill_b1_scaled (hσD i) (y i) (c i)
    refine ⟨?_, ?_⟩
    · intro hcj0 hyjk
      by_cases hjs : j = bStar
      · subst hjs
        rcases hc01_ge hcj0 with ⟨hc0_ge, hc1_ge, hco_bd⟩
        have hc0D : (p₂ : ℤ) * D ≤ (c 0 : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc0_ge) (le_of_lt hD_pos)
        have hc1D : (p₂ : ℤ) * D ≤ (c 1 : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc1_ge) (le_of_lt hD_pos)
        have hp2_ge1 : (1 : ℤ) * D ≤ (p₂ : ℤ) * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂_pos) (le_of_lt hD_pos)
        suffices hmul : (typeVal (w i) (y j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
          le_of_mul_le_mul_right hmul (hσ_pos i)
        rw [sub_mul, hy_scaled i j, hxi_sc, hy_scaled i i]
        have hci_nn : 0 ≤ (c i : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
        have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
        have hγ_pos : 0 < γ i := mul_pos (hpos i 2) (hσ_pos i)
        rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢
        · change α i + γ i - α i ≤ _
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci_nn hα_pos hγ_pos ⊢ <;>
            simp <;> linarith
        · dsimp [y] at hyjk; exact False.elim ((by decide : ¬ 1 ≤ 0) hyjk)
        · change α i + γ i - γ i ≤ _
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci_nn hα_pos hγ_pos ⊢ <;>
            simp <;> linarith
        · change α i + γ i - α i ≤ _
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci_nn hα_pos hγ_pos ⊢ <;>
            simp <;> linarith
        · dsimp [y] at hyjk; exact False.elim ((by decide : ¬ 1 ≤ 0) hyjk)
        · change α i + γ i - γ i ≤ _
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci_nn hα_pos hγ_pos ⊢ <;>
            simp <;> linarith
      · by_cases hjo : j = bOth
        · subst hjo
          have hne : j ≠ bStar := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢
          · simp [y, hne] at hyjk
          · simp [y, hne] at hyjk
          · have h0 : typeVal (w i) (y j) - w i 2 = 0 := by
              rw [typeVal_fin3_min2]; simp [y, hne]
            linarith
        · simp [y, hjs, hjo] at hyjk
    · intro _ hkb hyjk
      by_cases hi_B : i = 2 ∨ i = 3
      · by_cases hk2 : k = 2
        · subst hk2
          left
          have h12 : D < γ i := by rcases hi_B with rfl | rfl <;> linarith
          rw [← hσD i] at h12
          exact le_of_lt (lt_of_mul_lt_mul_right h12 (le_of_lt (hσ_pos i)))
        · right; left
          have hsurp_i : P i ≤ typeVal (w i) (y i) * σ i := hsurp i
          change (typeVal (w i) (y j) - w i k) * σ i + D ≤ P j + (typeVal (w i) (y i) * σ i - P i)
          have h0_eq : ∀ u : Fin 4, u = bStar → (typeVal (w i) (y u) - w i 0) * σ i = γ i := by
            intro u hu; subst hu
            rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (rw [typeVal_fin3_min2]; dsimp [y, γ]; ring)
          by_cases hjs : j = bStar
          · subst hjs
            fin_cases k <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
            · rw [h0_eq j rfl]
              rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi_B with rfl | rfl <;>
                (rw [hy_scaled]; dsimp [P]; simp; linarith)
            · exact False.elim (hkb rfl)
            · exact False.elim (hk2 rfl)
          · by_cases hjo : j = bOth
            · subst hjo
              have hne : j ≠ bStar := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
              fin_cases k <;>
                simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
              · simp [y, hne] at hyjk
              · exact False.elim (hkb rfl)
              · exact False.elim (hk2 rfl)
            · simp [y, hjs, hjo] at hyjk
      · right; left
        have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp at hi_B ⊢
        have hsurp_i : P i ≤ typeVal (w i) (y i) * σ i := hsurp i
        change (typeVal (w i) (y j) - w i k) * σ i + D ≤ P j + (typeVal (w i) (y i) * σ i - P i)
        by_cases hjs : j = bStar
        · subst hjs
          have hPj : P j = α j + γ 2 := by
            rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
          rw [hPj]
          fin_cases k <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
          · have h0 : (typeVal (w i) (y j) - w i 0) * σ i = γ i := by
              rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (rw [typeVal_fin3_min2]; dsimp [y, γ]; ring)
            rw [h0]; rcases hi01 with rfl | rfl <;> linarith
          · exact False.elim (hkb rfl)
          · have h2 : (typeVal (w i) (y j) - w i 2) * σ i = α i := by
              rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (rw [typeVal_fin3_min2]; dsimp [y, α]; ring)
            rw [h2]; rcases hi01 with rfl | rfl <;> linarith
        · by_cases hjo : j = bOth
          · subst hjo
            have hne : j ≠ bStar := by rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            have hPj : P j = γ 2 := by
              rcases hb_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
            rw [hPj]
            fin_cases k <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
            · simp [y, hne] at hyjk
            · exact False.elim (hkb rfl)
            · have h2 : (typeVal (w i) (y j) - w i 2) * σ i = 0 := by
                rw [typeVal_fin3_min2]; simp [y, hne]
              rw [h2]; linarith
          · simp [y, hjs, hjo] at hyjk

/-- Master canonically-sorted `(2, 2)` solver at `m = (1, M₁, 2)` (`2 ≤ M₁`). -/
private theorem exists_sorted_two_two_m2_eq_two
    {w : Fin 4 → Fin 3 → ℤ} (hpos : IsPosTypeProfile w)
    {M₁ : ℕ} (hM₁ : 2 ≤ M₁)
    (hγ0 : w 0 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 0, w l 1) ≤
      w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1))
    (hγ1 : w 1 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 1, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ2 : (∏ l : Fin 4, w l 1) <
      w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1))
    (hγ3 : w 2 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 2, w l 1) ≤
      w 3 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase 3, w l 1))
    (hN₀ : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then M₁ else 2) x ∧
      IsTypeCountEFX0 w x := by
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hprod_pos : ∀ s : Finset (Fin 4), 0 < ∏ l ∈ s, w l 1 := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change γ 0 ≤ γ 1 at hγ0; change γ 1 < D at hγ1; change D < γ 2 at hγ2; change γ 2 ≤ γ 3 at hγ3
  let aStar : Fin 4 := if α 0 ≤ α 1 then 1 else 0
  have ha_01 : aStar = 0 ∨ aStar = 1 := by dsimp [aStar]; split_ifs <;> simp
  have ha_max0 : α 0 ≤ α aStar := by dsimp [aStar]; split_ifs <;> linarith
  have ha_max1 : α 1 ≤ α aStar := by dsimp [aStar]; split_ifs <;> linarith
  let bStar : Fin 4 := if α 2 ≤ α 3 then 3 else 2
  let bOth : Fin 4 := if α 2 ≤ α 3 then 2 else 3
  have hb_pair : (bStar = 2 ∧ bOth = 3) ∨ (bStar = 3 ∧ bOth = 2) := by
    dsimp [bStar, bOth]; split_ifs <;> simp
  have hb_max2 : α 2 ≤ α bStar := by dsimp [bStar]; split_ifs <;> linarith
  have hb_max3 : α 3 ≤ α bStar := by dsimp [bStar]; split_ifs <;> linarith
  have hb_max : α bOth ≤ α bStar := by dsimp [bStar, bOth]; split_ifs <;> linarith
  let bDiff : Fin 4 := if α 2 - γ 2 ≤ α 3 - γ 3 then 3 else 2
  have hbd_23 : bDiff = 2 ∨ bDiff = 3 := by dsimp [bDiff]; split_ifs <;> simp
  have hbd_max2 : α 2 - γ 2 ≤ α bDiff - γ bDiff := by dsimp [bDiff]; split_ifs <;> linarith
  have hbd_max3 : α 3 - γ 3 ≤ α bDiff - γ bDiff := by dsimp [bDiff]; split_ifs <;> linarith
  -- Branch 1 (`wfa`):
  by_cases hwfa : D ≤ α aStar ∧ α 2 ≤ α aStar + γ 2 - D ∧ α 3 ≤ α aStar + γ 3 - D
  · exact two_two_m2_wfa hpos M₁ aStar ha_01 hγ0 hγ1 hγ2 hγ3 ha_max0 ha_max1
      hwfa.1 hwfa.2.1 hwfa.2.2
  -- Deduce common consequences of `¬hwfa`:
  have hnot_wfa : 0 < α bDiff - γ bDiff ∧ D < α bStar ∧
      α aStar - D < α bDiff - γ bDiff ∧
      α 0 + D < α bStar + γ 2 ∧ α 1 + D < α bStar + γ 2 := by
    by_cases haD : D ≤ α aStar
    · have h23 : α aStar + γ 2 - D < α 2 ∨ α aStar + γ 3 - D < α 3 := by
        by_contra hboth; push Not at hboth
        exact hwfa ⟨haD, hboth.1, hboth.2⟩
      rcases h23 with h2 | h3
      · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · push Not at haD
      -- Neither `0` nor `1` is in `N₀`, so `2 ≤ |N₀|` forces `2 ∈ N₀ ∧ 3 ∈ N₀`:
      let N₀ : Finset (Fin 4) :=
        Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
      change 2 ≤ N₀.card at hN₀
      have h0_not : (0 : Fin 4) ∉ N₀ := by
        intro h0; have h10 := (Finset.mem_filter.mp h0).2.1
        have : D < α 0 := by rw [← hσD 0]; exact mul_lt_mul_of_pos_right h10 (hσ_pos 0)
        linarith
      have h1_not : (1 : Fin 4) ∉ N₀ := by
        intro h1; have h10 := (Finset.mem_filter.mp h1).2.1
        have : D < α 1 := by rw [← hσD 1]; exact mul_lt_mul_of_pos_right h10 (hσ_pos 1)
        linarith
      have hsub : N₀ ⊆ ({2, 3} : Finset (Fin 4)) := by
        intro i hi; fin_cases i
        · exact False.elim (h0_not hi)
        · exact False.elim (h1_not hi)
        · simp
        · simp
      have hN_eq : N₀ = ({2, 3} : Finset (Fin 4)) :=
        Finset.eq_of_subset_of_card_le hsub (by simp; omega)
      have h2N : (2 : Fin 4) ∈ N₀ := by rw [hN_eq]; simp
      have h3N : (3 : Fin 4) ∈ N₀ := by rw [hN_eq]; simp
      have h2_20 : γ 2 < α 2 :=
        mul_lt_mul_of_pos_right (Finset.mem_filter.mp h2N).2.2 (hσ_pos 2)
      have h3_20 : γ 3 < α 3 :=
        mul_lt_mul_of_pos_right (Finset.mem_filter.mp h3N).2.2 (hσ_pos 3)
      rcases hbd_23 with hbd2 | hbd3
      · rw [hbd2]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rw [hbd3]; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rcases hnot_wfa with ⟨hbd_pos, hb_gt_D, ha_lt_bd, hmb0, hmb1⟩
  let p₂ : ℕ := M₁ / 3
  let p₁ : ℕ := M₁ / 3 + if 2 ≤ M₁ % 3 then 1 else 0
  let p₀ : ℕ := M₁ / 3 + if 1 ≤ M₁ % 3 then 1 else 0
  have hp₁_pos : 1 ≤ p₁ := by dsimp [p₁]; split_ifs <;> omega
  have hp_sum : p₀ + p₁ + p₂ = M₁ := by
    have hdiv := Nat.div_add_mod M₁ 3
    have hmod := Nat.mod_lt M₁ (by omega : 0 < 3)
    dsimp [p₀, p₁, p₂]; split_ifs <;> omega
  have hp_bds : p₂ ≤ p₁ ∧ p₁ ≤ p₀ ∧ p₀ ≤ p₁ + 1 ∧ p₀ ≤ p₂ + 1 := by
    dsimp [p₀, p₁, p₂]; split_ifs <;> omega
  -- Branch 2 (`sp1`):
  by_cases hsp1 : ((p₁ - 1 : ℕ) : ℤ) * D + γ bDiff ≤ α bDiff
  · exact two_two_m2_sp1 hpos hp₁_pos hp_sum hp_bds.1 hp_bds.2.1 hp_bds.2.2.1 hp_bds.2.2.2
      bDiff hbd_23 hγ0 hγ1 hγ2 hγ3 hsp1
  push Not at hsp1
  -- Since `0 < α bDiff - γ bDiff`, `p₁ = 1` (`M₁ = 2`) is impossible, so `3 ≤ M₁`:
  have hM₁_ge3 : 3 ≤ M₁ := by
    by_contra hlt3
    have hp1_eq1 : p₁ = 1 := by
      have : M₁ = 2 := by omega
      dsimp [p₁]; rw [this]; decide
    rw [hp1_eq1] at hsp1; simp at hsp1; linarith
  have hp₂_pos : 1 ≤ p₂ := by dsimp [p₂]; omega
  have hp1_sub : ((p₁ - 1 : ℕ) : ℤ) = (p₁ : ℤ) - 1 := by omega
  have hp2_sub : ((p₂ - 1 : ℕ) : ℤ) = (p₂ : ℤ) - 1 := by omega
  have ha_lt_p1 : α aStar < (p₁ : ℤ) * D := by
    have : ((p₁ - 1 : ℕ) : ℤ) * D + D = (p₁ : ℤ) * D := by rw [hp1_sub]; ring
    linarith
  have hp0_ge_p1 : (p₁ : ℤ) * D ≤ (p₀ : ℤ) * D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hp_bds.2.1) (le_of_lt hD_pos)
  have hp1m1_le_p2 : ((p₁ - 1 : ℕ) : ℤ) * D ≤ (p₂ : ℤ) * D :=
    mul_le_mul_of_nonneg_right (by omega) (le_of_lt hD_pos)
  have hαo_le : α bOth ≤ (p₂ : ℤ) * D + γ bOth := by
    have ho_bd : α bOth - γ bOth ≤ α bDiff - γ bDiff := by
      rcases hb_pair with ⟨_, hbo⟩ | ⟨_, hbo⟩ <;> rw [hbo] <;> [exact hbd_max3; exact hbd_max2]
    linarith
  -- Branch 3 (`ov1`):
  by_cases hov1 : ((p₀ - 1 : ℕ) : ℤ) * D ≤ α bStar + γ bStar ∧ ((p₂ - 1 : ℕ) : ℤ) * D ≤ α bStar
  · exact two_two_m2_ov1 hpos hp₂_pos hp_sum hp_bds.1 hp_bds.2.1 hp_bds.2.2.2 bStar bOth hb_pair
      hγ0 hγ1 hγ2 hγ3 (by linarith) (by linarith) hαo_le hov1.1 hov1.2
  -- Branch 4 (`wfd`):
  have hb_lt_p2m1 : α bStar < ((p₂ - 1 : ℕ) : ℤ) * D := by
    have hγb_gt : D < γ bStar := by
      rcases hb_pair with ⟨hbs, _⟩ | ⟨hbs, _⟩ <;> rw [hbs] <;> linarith
    have hp0m1_le : ((p₀ - 1 : ℕ) : ℤ) * D ≤ ((p₂ - 1 : ℕ) : ℤ) * D + D := by
      have : ((p₀ - 1 : ℕ) : ℤ) ≤ ((p₂ - 1 : ℕ) : ℤ) + 1 := by omega
      have hm := mul_le_mul_of_nonneg_right this (le_of_lt hD_pos); linarith
    by_cases h2 : ((p₂ - 1 : ℕ) : ℤ) * D ≤ α bStar
    · exfalso; exact hov1 ⟨by linarith, h2⟩
    · exact lt_of_not_ge h2
  have hbd_le_bs : α bDiff ≤ α bStar := by
    rcases hbd_23 with hbd | hbd <;> rw [hbd] <;> [exact hb_max2; exact hb_max3]
  have hγbd_gt : D < γ bDiff := by
    rcases hbd_23 with hbd | hbd <;> rw [hbd] <;> linarith
  have hp2_D : ((p₂ - 1 : ℕ) : ℤ) * D + D = (p₂ : ℤ) * D := by rw [hp2_sub]; ring
  have ha_lt_p2 : α aStar < (p₂ : ℤ) * D := by linarith
  exact two_two_m2_wfd hpos hM₁_ge3 bStar bOth hb_pair hγ0 hγ1 hγ2 hγ3 hb_max hb_gt_D
    (le_of_lt hmb0) (le_of_lt hmb1) (by linarith) (by linarith) (by linarith)

/-- **Unconditional `m₀ = 1, min(m₁, m₂) ≤ 2` Four-Agent Complete `EFX₀` Theorem**:
For any strictly positive, strict-order four-agent three-type valuation profile `w : Fin 4 → Fin 3 → ℤ`
with `m 0 = 1`, `1 < |N₀|`, and `m 1 ≤ 2 ∨ m 2 ≤ 2`, a complete `IsTypeCountEFX0 w` allocation of
`m` exists unconditionally. -/
theorem exists_typeCount_efx0_one_zero_min_subfav_le_two
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hmin : m 1 ≤ 2 ∨ m 2 ≤ 2) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  by_cases hle1 : m 1 ≤ 1 ∨ m 2 ≤ 1
  · exact exists_typeCount_efx0_one_zero_min_subfav_le_one hpos hstrict hm0 hm0_lt hle1
  push Not at hle1
  -- Helper for `m 2 = 2` with `2 ≤ m 1`:
  have hm2_eq2_solver : ∀ (w₀ : Fin 4 → Fin 3 → ℤ) (m₀ : Fin 3 → ℕ),
      IsPosTypeProfile w₀ → IsStrictTypeOrder w₀ →
      m₀ 0 = 1 → 2 ≤ m₀ 1 → m₀ 2 = 2 →
      m₀ 0 < (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)).card →
      ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m₀ x ∧ IsTypeCountEFX0 w₀ x := by
    intro w₀ m₀ hpos₀ hstrict₀ hm₀0 hm₀1 hm₀2 hm₀_lt
    let A₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w₀ i 2 < w₀ i 1)
    let B₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 2)
    have hdisj : Disjoint A₀ B₀ := by
      rw [Finset.disjoint_left]
      intro i hiA hiB; linarith [(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2]
    have hunion : A₀ ∪ B₀ = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, A₀, B₀, Finset.mem_filter, true_and]
      rcases lt_or_gt_of_ne (hstrict₀ i (by decide : (1 : Fin 3) ≠ 2)) with h12 | h21
      · exact Or.inr h12
      · exact Or.inl h21
    have hsum : A₀.card + B₀.card = 4 := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h; simpa using h.symm
    by_cases hB_ge3 : 3 ≤ B₀.card
    · exact exists_typeCount_efx0_one_zero_scarce_subfav hpos₀ hstrict₀ hm₀0 hm₀_lt
        (Or.inr (by change m₀ 2 < B₀.card; omega))
    by_cases hB0 : B₀.card = 0
    · have hallA : ∀ i : Fin 4, w₀ i 2 < w₀ i 1 := by
        intro i; have hi : i ∈ A₀ ∪ B₀ := by rw [hunion]; exact Finset.mem_univ i
        rw [Finset.card_eq_zero.mp hB0] at hi
        have hiA : i ∈ A₀ := by simpa using hi
        exact (Finset.mem_filter.mp hiA).2
      exact exists_typeCount_efx0_one_zero_all_same_subfav hpos₀ hm₀0 hm₀_lt (Or.inl hallA)
    -- Now `B₀.card ∈ {1, 2}`. Permute agents so `γ` is nondecreasing:
    let σ₀ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w₀ l 1
    rcases exists_sort_fin4 (fun i => w₀ i 2 * σ₀ i) with ⟨e, he01, he12, he23⟩
    let wS : Fin 4 → Fin 3 → ℤ := fun i k => w₀ (e i) k
    have hposS : IsPosTypeProfile wS := fun i k => hpos₀ (e i) k
    have hstrictS : IsStrictTypeOrder wS := fun i _ _ hab => hstrict₀ (e i) hab
    let DS : ℤ := ∏ l : Fin 4, wS l 1
    let σS : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, wS l 1
    have hDS_eq : DS = ∏ l : Fin 4, w₀ l 1 :=
      Equiv.Perm.prod_comp e Finset.univ (fun l => w₀ l 1) (by simp)
    have hσS_eq : ∀ i : Fin 4, σS i = σ₀ (e i) := by
      intro i
      have h1 : wS i 1 * σS i = DS :=
        Finset.mul_prod_erase Finset.univ (fun l => wS l 1) (Finset.mem_univ i)
      have h2 : w₀ (e i) 1 * σ₀ (e i) = ∏ l : Fin 4, w₀ l 1 :=
        Finset.mul_prod_erase Finset.univ (fun l => w₀ l 1) (Finset.mem_univ (e i))
      rw [hDS_eq] at h1
      exact mul_left_cancel₀ (ne_of_gt (hpos₀ (e i) 1)) (h1.trans h2.symm)
    have hσS_pos : ∀ i : Fin 4, 0 < σS i := fun i =>
      Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hposS l 1)
    have hσSD : ∀ i : Fin 4, wS i 1 * σS i = DS := fun i =>
      Finset.mul_prod_erase Finset.univ (fun l => wS l 1) (Finset.mem_univ i)
    have hγS_ord : wS 0 2 * σS 0 ≤ wS 1 2 * σS 1 ∧
        wS 1 2 * σS 1 ≤ wS 2 2 * σS 2 ∧ wS 2 2 * σS 2 ≤ wS 3 2 * σS 3 := by
      simp only [wS, hσS_eq]; exact ⟨he01, he12, he23⟩
    have hN₀S_card :
        (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 0 ∧ wS i 2 < wS i 0)).card =
        (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)).card := by
      rw [← Finset.card_map e.toEmbedding]
      congr 1; ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hBS_card :
        (Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2)).card = B₀.card := by
      rw [← Finset.card_map e.toEmbedding]
      congr 1; ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, wS, B₀]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
    have hγ_ne_D : ∀ i : Fin 4, wS i 2 * σS i ≠ DS := by
      intro i hEq; rw [← hσSD i] at hEq
      exact hstrictS i (by decide : (2 : Fin 3) ≠ 1)
        (mul_right_cancel₀ (ne_of_gt (hσS_pos i)) hEq)
    have hB_iff : ∀ i : Fin 4, wS i 1 < wS i 2 ↔ DS < wS i 2 * σS i := by
      intro i; rw [← hσSD i]
      exact ⟨fun h => mul_lt_mul_of_pos_right h (hσS_pos i),
             fun h => lt_of_mul_lt_mul_right h (le_of_lt (hσS_pos i))⟩
    have hexS : ∃ xS : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 1 else if k = 1 then m₀ 1 else 2) xS ∧
        IsTypeCountEFX0 wS xS := by
      by_cases hB1 : B₀.card = 1
      · have hA3 : A₀.card = 3 := by omega
        by_cases hm1_lt3 : m₀ 1 < 3
        · rcases exists_typeCount_efx0_one_zero_scarce_subfav hposS hstrictS
            (m := fun k : Fin 3 => if k = 0 then 1 else if k = 1 then m₀ 1 else 2)
            rfl (by simp only [↓reduceIte]; omega) (Or.inl (by
              have hAS : (Finset.univ.filter (fun i : Fin 4 => wS i 2 < wS i 1)).card = 3 := by
                rw [← Finset.card_map e.toEmbedding]
                have : Finset.map e.toEmbedding
                    (Finset.univ.filter (fun i : Fin 4 => wS i 2 < wS i 1)) = A₀ := by
                  ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    Equiv.toEmbedding_apply, wS, A₀]
                  exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi,
                         fun hj => ⟨e.symm j, by simpa using hj, by simp⟩⟩
                rw [this, hA3]
              simp only [(by decide : (1 : Fin 3) ≠ 0), ↓reduceIte, hAS]; omega))
            with ⟨xS, haS, heS⟩
          exact ⟨xS, haS, heS⟩
        · have hγ2_lt : wS 2 2 * σS 2 < DS := by
            by_contra hge; push Not at hge
            have h2gt : DS < wS 2 2 * σS 2 := lt_of_le_of_ne hge (hγ_ne_D 2).symm
            have h3gt : DS < wS 3 2 * σS 3 := lt_of_lt_of_le h2gt hγS_ord.2.2
            have hsub23 : ({2, 3} : Finset (Fin 4)) ⊆
                Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hB_iff i).mpr ?_⟩
              rcases hi with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub23
            rw [hBS_card, hB1] at hc; simp at hc
          have hγ3_gt : DS < wS 3 2 * σS 3 := by
            by_contra hle; push Not at hle
            have h3lt : wS 3 2 * σS 3 < DS := lt_of_le_of_ne hle (hγ_ne_D 3)
            have hemp : Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro i _; rw [hB_iff]
              fin_cases i <;>
                simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
                linarith [hγS_ord.1, hγS_ord.2.1, hγS_ord.2.2]
            have hc := congrArg Finset.card hemp
            rw [hBS_card, hB1] at hc; simp at hc
          exact exists_sorted_three_one_m2_eq_two hposS (by omega)
            hγS_ord.1 hγS_ord.2.1 hγ2_lt hγ3_gt (by omega)
      · have hB2 : B₀.card = 2 := by omega
        have hγ1_lt : wS 1 2 * σS 1 < DS := by
          by_contra hge; push Not at hge
          have h1gt : DS < wS 1 2 * σS 1 := lt_of_le_of_ne hge (hγ_ne_D 1).symm
          have hsub123 : ({1, 2, 3} : Finset (Fin 4)) ⊆
              Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2) := by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hB_iff i).mpr ?_⟩
            rcases hi with rfl | rfl | rfl <;> linarith [hγS_ord.2.1, hγS_ord.2.2]
          have hc := Finset.card_le_card hsub123
          rw [hBS_card, hB2] at hc; simp at hc
        have hγ2_gt : DS < wS 2 2 * σS 2 := by
          by_contra hle; push Not at hle
          have h2lt : wS 2 2 * σS 2 < DS := lt_of_le_of_ne hle (hγ_ne_D 2)
          have hsub3 : Finset.univ.filter (fun i : Fin 4 => wS i 1 < wS i 2) ⊆ {3} := by
            intro i hi; have hgt := (hB_iff i).mp (Finset.mem_filter.mp hi).2
            fin_cases i <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hgt ⊢ <;>
              [exfalso; exfalso; exfalso; simp] <;>
              linarith [hγS_ord.1, hγS_ord.2.1]
          have hc := Finset.card_le_card hsub3
          rw [hBS_card, hB2] at hc; simp at hc
        exact exists_sorted_two_two_m2_eq_two hposS hm₀1
          hγS_ord.1 hγ1_lt hγ2_gt hγS_ord.2.2 (by omega)
    rcases hexS with ⟨xS, haS, heS⟩
    refine ⟨fun i k => xS (e.symm i) k, ?_, ?_⟩
    · intro k
      have hk := haS k
      rw [Equiv.Perm.sum_comp e.symm Finset.univ (fun l => xS l k) (by simp)]
      fin_cases k <;> simpa [hm₀0, hm₀2] using hk
    · intro i j k hxk
      have h := heS (e.symm i) (e.symm j) k hxk
      simpa [wS] using h
  rcases hmin with hm1_le2 | hm2_le2
  · have hm1_eq2 : m 1 = 2 := by omega
    let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
    have hsw_inj : Function.Injective sw := fun a b h => by
      have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
    let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
    let m' : Fin 3 → ℕ := fun k => m (sw k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
    have hstrict' : IsStrictTypeOrder w' := fun i _ _ hab =>
      hstrict i (fun h => hab (hsw_inj h))
    have hN₀_eq : (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
        (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)) := by
      ext i; simp [w', sw, and_comm]
    rcases hm2_eq2_solver w' m' hpos' hstrict' hm0 (by dsimp [m', sw]; omega)
      (by dsimp [m', sw]; exact hm1_eq2) (by rw [hN₀_eq]; exact hm0_lt) with ⟨x', hx'_alloc, hx'_efx⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k => x' i (sw k)
    have hx_val : ∀ i j : Fin 4, typeVal (w i) (x j) = typeVal (w' i) (x' j) := by
      intro i j; rw [typeVal_fin3_min2, typeVal_fin3_min2]; dsimp [x, w', sw]; ring
    refine ⟨x, ?_, ?_⟩
    · intro k; have h := hx'_alloc (sw k); fin_cases k <;> simpa [x, m', sw] using h
    · intro i j k hxk; rw [hx_val i j, hx_val i i]
      simpa [w', hsw_inv k] using hx'_efx i j (sw k) hxk
  · exact hm2_eq2_solver w m hpos hstrict hm0 (by omega) (by omega) hm0_lt

end OneZeroMinSubfavTwo

end TruthMines.AdditiveEFX
