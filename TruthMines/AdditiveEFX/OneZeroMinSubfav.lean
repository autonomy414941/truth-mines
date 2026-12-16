/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.OneZeroAllSameSubfav
public import TruthMines.AdditiveEFX.SellerOptimalWaterfill

/-!
# Unconditional `m₀ = 1, min(m₁, m₂) ≤ 1` Four-Agent Complete `EFX₀` Closure

While `exists_typeCount_efx0_one_zero_scarce_subfav` solves `m 0 = 1` whenever `m 1 < |A|` or
`m 2 < |B|`, the boundary configurations `(|A|, |B|) = (3, 1)` with `m 2 = 1 ≤ |B|` (`3 ≤ m 1`)
and `(|A|, |B|) = (1, 3)` with `m 1 = 1 ≤ |A|` (`3 ≤ m 2`) lie on the non-scarce side of both
sub-favorite axes.

This module closes those boundary configurations unconditionally across all `m 1 ∈ ℕ` and
`m 2 ∈ ℕ` (`exists_typeCount_efx0_one_zero_min_subfav_le_one`) by combining:
1. Two-singleton explicit-price water-filling (`a₀ ↦ (1,0,0), b₃ ↦ (0,0,1)`, numéraire `b = 1`)
   whenever `α b₃ ≤ α a₀ + γ b₃ - D`,
2. Explicit 1-frozen 3-agent equitable partitioning (`a₀ ↦ (0,p₀,0), a₁ ↦ (0,p₁,0), a₂ ↦ (0,p₂,1),
   b₃ ↦ (1,0,0)`) whenever `((p₂ - 1 : ℕ) : ℤ) * D + γ b₃ ≤ α b₃`, and
3. Single-bundle combined water-filling (`b₃ ↦ (1,0,1)`, `P b₃ = α b₃ + γ b₃`, numéraire `b = 1`)
   on the remaining region where `α a₀ < (p₂ : ℤ) * D`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section OneZeroMinSubfav

private theorem typeVal_fin3_min1 (u : Fin 3 → ℤ) (c : Fin 3 → ℕ) :
    typeVal u c = (c 0 : ℤ) * u 0 + (c 1 : ℤ) * u 1 + (c 2 : ℤ) * u 2 := by
  unfold typeVal
  rw [Fin.sum_univ_three]

/-- Branch 1 of `exists_one_zero_three_A_one_B_m2_eq_one`:
when `α b₃ ≤ α a₀ + γ b₃ - D`, two-singleton water-filling (`a₀ ↦ (1,0,0), b₃ ↦ (0,0,1)`)
with numéraire `b = 1` yields a complete `IsTypeCountEFX0 w` allocation. -/
private theorem branch1_two_singleton_wf
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hm0 : m 0 = 1) (hm2 : m 2 = 1)
    {a₀ a₁ a₂ b₃ : Fin 4}
    (ha₁_ne0 : a₁ ≠ a₀) (ha₂_ne0 : a₂ ≠ a₀)
    (ha₀_neb : a₀ ≠ b₃) (ha₁_neb : a₁ ≠ b₃) (ha₂_neb : a₂ ≠ b₃)
    (huniv4 : (Finset.univ : Finset (Fin 4)) =
      insert a₀ (insert a₁ ({a₂, b₃} : Finset (Fin 4))))
    (hnot_a₀ : a₀ ∉ insert a₁ ({a₂, b₃} : Finset (Fin 4)))
    (hnot_a₁ : a₁ ∉ ({a₂, b₃} : Finset (Fin 4)))
    (hfour_cases : ∀ i : Fin 4, i = a₀ ∨ i = a₁ ∨ i = a₂ ∨ i = b₃)
    (hD_lt_αa₀ : (∏ l : Fin 4, w l 1) <
      w a₀ 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1)
    (hD_lt_γb₃ : (∏ l : Fin 4, w l 1) <
      w b₃ 2 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1)
    (hγ0 : w a₀ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ1 : w a₁ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₁, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ2 : w a₂ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₂, w l 1) < ∏ l : Fin 4, w l 1)
    (hmax1 : w a₁ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₁, w l 1) ≤
      w a₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1))
    (hmax2 : w a₂ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₂, w l 1) ≤
      w a₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1))
    (hbr1 : w b₃ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1) ≤
      w a₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1) +
      w b₃ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1) -
      ∏ l : Fin 4, w l 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  change D < α a₀ at hD_lt_αa₀
  change D < γ b₃ at hD_lt_γb₃
  change γ a₀ < D at hγ0
  change γ a₁ < D at hγ1
  change γ a₂ < D at hγ2
  change α a₁ ≤ α a₀ at hmax1
  change α a₂ ≤ α a₀ at hmax2
  change α b₃ ≤ α a₀ + γ b₃ - D at hbr1
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = a₀ then (if k = 0 then 1 else 0)
    else if i = b₃ then (if k = 2 then 1 else 0)
    else 0
  let Pb₃ : ℤ := min (γ b₃) (γ b₃ - α b₃ + α a₀)
  let P : Fin 4 → ℤ := fun i =>
    if i = a₀ then α a₀ else if i = b₃ then Pb₃ else 0
  have hD_le_Pb₃ : D ≤ Pb₃ := le_min (le_of_lt hD_lt_γb₃) (by linarith)
  have hPb₃_le_γ : Pb₃ ≤ γ b₃ := min_le_left _ _
  have hPb₃_le_sw : Pb₃ ≤ γ b₃ - α b₃ + α a₀ := min_le_right _ _
  have hy_scaled : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i =
        if j = a₀ then α i else if j = b₃ then γ i else 0 := by
    intro i j
    rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj, typeVal_fin3_min1]
    · simp [y, α]
    · simp [y, ha₁_ne0, ha₁_neb]
    · simp [y, ha₂_ne0, ha₂_neb]
    · simp [y, γ, ha₀_neb.symm]
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i; rw [hy_scaled i i]
    rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi]
    · simp [P]
    · simp [P, ha₁_ne0, ha₁_neb]
    · simp [P, ha₂_ne0, ha₂_neb]
    · simp [P, ha₀_neb.symm, hPb₃_le_γ]
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i := by
    intro i j
    have hα_pos : 0 < α i := mul_pos (hpos i 0) (hσ_pos i)
    rw [hy_scaled i j, hy_scaled i i]
    rcases hfour_cases i with hi | hi | hi | hi
    · rw [hi] at hα_pos ⊢
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] <;>
        simp only [P, ha₁_ne0, ha₂_ne0, ha₀_neb.symm, ha₁_neb, ha₂_neb, ↓reduceIte] <;>
        linarith
    · rw [hi] at hα_pos ⊢
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] <;>
        simp only [P, ha₁_ne0, ha₂_ne0, ha₀_neb.symm, ha₁_neb, ha₂_neb, ↓reduceIte] <;>
        linarith
    · rw [hi] at hα_pos ⊢
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] <;>
        simp only [P, ha₁_ne0, ha₂_ne0, ha₀_neb.symm, ha₁_neb, ha₂_neb, ↓reduceIte] <;>
        linarith
    · rw [hi] at hα_pos ⊢
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] <;>
        simp only [P, ha₁_ne0, ha₂_ne0, ha₀_neb.symm, ha₁_neb, ha₂_neb, ↓reduceIte] <;>
        linarith
  rcases exists_explicit_walrasian_waterfill 2 (b := 1) (fun i => hpos i 1) y P (m 1)
    hsurp hwal with ⟨c, _, hx_alloc_y, _, _, _, hefx_mk⟩
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 1 then c i else 0
  have hy_sum : ∀ k : Fin 3, (∑ i : Fin 4, y i k) =
      if k = 0 then 1 else if k = 2 then 1 else 0 := by
    intro k
    rw [huniv4, Finset.sum_insert hnot_a₀, Finset.sum_insert hnot_a₁, Finset.sum_pair ha₂_neb]
    simp only [y, ↓reduceIte, ha₁_ne0, ha₂_ne0, ha₀_neb.symm, ha₁_neb, ha₂_neb]
    fin_cases k <;> simp
  refine ⟨x, ?_, hefx_mk ?_⟩
  · intro k
    rw [hx_alloc_y k, hy_sum k]
    fin_cases k <;> simp [hm0, hm2]
  · intro i j k
    have hxi_nn : 0 ≤ typeVal (w i) (x i) := typeVal_nonneg (hw_nn i) (x i)
    refine ⟨?_, ?_⟩
    · intro _ hyjk
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] at hyjk ⊢
      · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢
        · have h0 : typeVal (w i) (y a₀) - w i 0 = 0 := by rw [typeVal_fin3_min1]; simp [y]
          linarith
        · simp [y] at hyjk
        · simp [y] at hyjk
      · simp [y, ha₁_ne0, ha₁_neb] at hyjk
      · simp [y, ha₂_ne0, ha₂_neb] at hyjk
      · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢
        · simp [y, ha₀_neb.symm] at hyjk
        · simp [y, ha₀_neb.symm] at hyjk
        · have h2 : typeVal (w i) (y b₃) - w i 2 = 0 := by
            rw [typeVal_fin3_min1]; simp [y, ha₀_neb.symm]
          linarith
    · intro _ hkb hyjk
      right; left
      have hsurp_i : P i ≤ typeVal (w i) (y i) * σ i := hsurp i
      change (typeVal (w i) (y j) - w i k) * σ i + D ≤ P j + (typeVal (w i) (y i) * σ i - P i)
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] at hyjk ⊢
      · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
        · have h0 : (typeVal (w i) (y a₀) - w i 0) * σ i = 0 := by
            rw [typeVal_fin3_min1]; simp [y]
          rw [h0]; have hPa₀ : P a₀ = α a₀ := by simp [P]
          rw [hPa₀]; linarith
        · exact False.elim (hkb rfl)
        · simp [y] at hyjk
      · simp [y, ha₁_ne0, ha₁_neb] at hyjk
      · simp [y, ha₂_ne0, ha₂_neb] at hyjk
      · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
        · simp [y, ha₀_neb.symm] at hyjk
        · exact False.elim (hkb rfl)
        · have h2 : (typeVal (w i) (y b₃) - w i 2) * σ i = 0 := by
            rw [typeVal_fin3_min1]; simp [y, ha₀_neb.symm]
          rw [h2]; have hPb : P b₃ = Pb₃ := by simp [P, ha₀_neb.symm]
          rw [hPb]; linarith
/-- Branch 2 of `exists_one_zero_three_A_one_B_m2_eq_one`:
when `((m 1 / 3 - 1 : ℕ) : ℤ) * D + γ b₃ ≤ α b₃`, explicit 1-frozen 3-agent equitable partitioning
(`a₀ ↦ (0,p₀,0), a₁ ↦ (0,p₁,0), a₂ ↦ (0,p₂,1), b₃ ↦ (1,0,0)`) is `IsTypeCountEFX0 w`. -/
private theorem branch2_froz3_equit
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hm0 : m 0 = 1) (hm2 : m 2 = 1) (hM₁ : 3 ≤ m 1)
    {a₀ a₁ a₂ b₃ : Fin 4}
    (ha₁_ne0 : a₁ ≠ a₀) (ha₂_ne0 : a₂ ≠ a₀) (ha₁₂ : a₁ ≠ a₂)
    (ha₀_neb : a₀ ≠ b₃) (ha₁_neb : a₁ ≠ b₃) (ha₂_neb : a₂ ≠ b₃)
    (huniv4 : (Finset.univ : Finset (Fin 4)) =
      insert a₀ (insert a₁ ({a₂, b₃} : Finset (Fin 4))))
    (hnot_a₀ : a₀ ∉ insert a₁ ({a₂, b₃} : Finset (Fin 4)))
    (hnot_a₁ : a₁ ∉ ({a₂, b₃} : Finset (Fin 4)))
    (hfour_cases : ∀ i : Fin 4, i = a₀ ∨ i = a₁ ∨ i = a₂ ∨ i = b₃)
    (hD_lt_γb₃ : (∏ l : Fin 4, w l 1) <
      w b₃ 2 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1)
    (hγ0 : w a₀ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ1 : w a₁ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₁, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ2 : w a₂ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₂, w l 1) < ∏ l : Fin 4, w l 1)
    (hfroz3 : ((m 1 / 3 - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) +
      w b₃ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1) ≤
      w b₃ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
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
  change D < γ b₃ at hD_lt_γb₃
  change γ a₀ < D at hγ0
  change γ a₁ < D at hγ1
  change γ a₂ < D at hγ2
  let p₂ : ℕ := m 1 / 3
  let p₁ : ℕ := m 1 / 3 + if 2 ≤ m 1 % 3 then 1 else 0
  let p₀ : ℕ := m 1 / 3 + if 1 ≤ m 1 % 3 then 1 else 0
  change ((p₂ - 1 : ℕ) : ℤ) * D + γ b₃ ≤ α b₃ at hfroz3
  have hp₂_pos : 1 ≤ p₂ := by dsimp [p₂]; omega
  have hp_sum : p₀ + p₁ + p₂ = m 1 := by
    have hdiv := Nat.div_add_mod (m 1) 3
    have hmod := Nat.mod_lt (m 1) (by omega : 0 < 3)
    dsimp [p₀, p₁, p₂]; split_ifs <;> omega
  have hp_bounds : p₂ ≤ p₁ ∧ p₁ ≤ p₀ ∧ p₀ ≤ p₂ + 1 := by
    dsimp [p₀, p₁, p₂]; split_ifs <;> omega
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = a₀ then (if k = 1 then p₀ else 0)
    else if i = a₁ then (if k = 1 then p₁ else 0)
    else if i = a₂ then (if k = 1 then p₂ else if k = 2 then 1 else 0)
    else (if k = 0 then 1 else 0)
  have hx_alloc : IsTypeCountAlloc m x := by
    intro k
    rw [huniv4, Finset.sum_insert hnot_a₀, Finset.sum_insert hnot_a₁, Finset.sum_pair ha₂_neb]
    simp only [x, ↓reduceIte, ha₁_ne0, ha₂_ne0, ha₁₂.symm, ha₀_neb.symm, ha₁_neb.symm,
      ha₂_neb.symm]
    fin_cases k <;> simp <;> omega
  refine ⟨x, hx_alloc, ?_⟩
  intro i j k hxk
  suffices hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
    le_of_mul_le_mul_right hmul (hσ_pos i)
  have hx_val : ∀ u v : Fin 4, typeVal (w u) (x v) * σ u =
      if v = a₀ then (p₀ : ℤ) * D
      else if v = a₁ then (p₁ : ℤ) * D
      else if v = a₂ then (p₂ : ℤ) * D + γ u
      else α u := by
    intro u v
    rcases hfour_cases v with hv | hv | hv | hv <;> rw [hv]
    · rw [typeVal_fin3_min1]; simp [x]; rw [mul_assoc, hσD u]
    · rw [typeVal_fin3_min1]; simp [x, ha₁_ne0]; rw [mul_assoc, hσD u]
    · rw [typeVal_fin3_min1]; simp [x, ha₂_ne0, ha₁₂.symm]
      rw [add_mul, mul_assoc (p₂ : ℤ), hσD u]
    · rw [typeVal_fin3_min1]; simp [x, ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm, α]
  rw [sub_mul, hx_val i j, hx_val i i]
  have hp2_sub : ((p₂ - 1 : ℕ) : ℤ) = (p₂ : ℤ) - 1 := by omega
  have hp0_le : (p₀ : ℤ) ≤ (p₂ : ℤ) + 1 := by exact_mod_cast hp_bounds.2.2
  have hp1_le : (p₁ : ℤ) ≤ (p₀ : ℤ) := by exact_mod_cast hp_bounds.2.1
  have hp2_le : (p₂ : ℤ) ≤ (p₁ : ℤ) := by exact_mod_cast hp_bounds.1
  have hp2_D : (p₂ : ℤ) * D = ((p₂ - 1 : ℕ) : ℤ) * D + D := by rw [hp2_sub]; ring
  have hp0m1_D : (p₀ : ℤ) * D - D ≤ (p₂ : ℤ) * D := by
    have : ((p₀ : ℤ) - 1) * D ≤ (p₂ : ℤ) * D :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hD_pos)
    linarith
  have hp1_ge_p2_D : (p₂ : ℤ) * D ≤ (p₁ : ℤ) * D :=
    mul_le_mul_of_nonneg_right hp2_le (le_of_lt hD_pos)
  have hp0_ge_p1_D : (p₁ : ℤ) * D ≤ (p₀ : ℤ) * D :=
    mul_le_mul_of_nonneg_right hp1_le (le_of_lt hD_pos)
  have hα_nn : 0 ≤ α i := le_of_lt (mul_pos (hpos i 0) (hσ_pos i))
  have hγ_nn : 0 ≤ γ i := le_of_lt (mul_pos (hpos i 2) (hσ_pos i))
  have hp2D_nn : 0 ≤ (p₂ : ℤ) * D := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
  rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] at hxk ⊢ <;>
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hxk ⊢
  · simp [x] at hxk
  · rw [hσD i]; simp only [↓reduceIte]
    rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi] at hα_nn hγ_nn ⊢ <;>
      simp only [ha₁_ne0, ha₂_ne0, ha₁₂.symm, ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm, ↓reduceIte] <;>
      linarith
  · simp [x] at hxk
  · simp [x, ha₁_ne0] at hxk
  · rw [hσD i]; simp only [ha₁_ne0, ↓reduceIte]
    rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi] at hα_nn hγ_nn ⊢ <;>
      simp only [ha₁_ne0, ha₂_ne0, ha₁₂.symm, ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm, ↓reduceIte] <;>
      linarith
  · simp [x, ha₁_ne0] at hxk
  · simp [x, ha₂_ne0, ha₁₂.symm] at hxk
  · rw [hσD i]; simp only [ha₂_ne0, ha₁₂.symm, ↓reduceIte]
    rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi] at hα_nn hγ_nn ⊢ <;>
      simp only [ha₁_ne0, ha₂_ne0, ha₁₂.symm, ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm, ↓reduceIte] <;>
      linarith
  · simp only [ha₂_ne0, ha₁₂.symm, ↓reduceIte]
    change (p₂ : ℤ) * D + γ i - γ i ≤ _
    rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi] at hα_nn hγ_nn ⊢ <;>
      simp only [ha₁_ne0, ha₂_ne0, ha₁₂.symm, ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm, ↓reduceIte] <;>
      linarith
  · simp only [ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm, ↓reduceIte]
    change α i - α i ≤ _
    rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi] at hα_nn hγ_nn ⊢ <;>
      simp only [ha₁_ne0, ha₂_ne0, ha₁₂.symm, ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm, ↓reduceIte] <;>
      linarith
  · simp [x, ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm] at hxk
  · simp [x, ha₀_neb.symm, ha₁_neb.symm, ha₂_neb.symm] at hxk

/-- Branch 3 of `exists_one_zero_three_A_one_B_m2_eq_one`:
when `α a₀ + γ b₃ - D < α b₃` and `α b₃ < ((m 1 / 3 - 1 : ℕ) : ℤ) * D + γ b₃`, single-bundle
combined water-filling (`b₃ ↦ (1,0,1)`, `P b₃ = α b₃ + γ b₃`, numéraire `b = 1`) yields a complete
`IsTypeCountEFX0 w` allocation. -/
private theorem branch3_combined_wf
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hm0 : m 0 = 1) (hm2 : m 2 = 1) (hM₁ : 3 ≤ m 1)
    {a₀ a₁ a₂ b₃ : Fin 4}
    (ha₀_neb : a₀ ≠ b₃) (ha₁_neb : a₁ ≠ b₃) (ha₂_neb : a₂ ≠ b₃)
    (huniv4 : (Finset.univ : Finset (Fin 4)) =
      insert a₀ (insert a₁ ({a₂, b₃} : Finset (Fin 4))))
    (hnot_a₀ : a₀ ∉ insert a₁ ({a₂, b₃} : Finset (Fin 4)))
    (hnot_a₁ : a₁ ∉ ({a₂, b₃} : Finset (Fin 4)))
    (hfour_cases : ∀ i : Fin 4, i = a₀ ∨ i = a₁ ∨ i = a₂ ∨ i = b₃)
    (hD_lt_αa₀ : (∏ l : Fin 4, w l 1) <
      w a₀ 0 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1)
    (hD_lt_γb₃ : (∏ l : Fin 4, w l 1) <
      w b₃ 2 * ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1)
    (hγ0 : w a₀ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ1 : w a₁ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₁, w l 1) < ∏ l : Fin 4, w l 1)
    (hγ2 : w a₂ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₂, w l 1) < ∏ l : Fin 4, w l 1)
    (hmax1 : w a₁ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₁, w l 1) ≤
      w a₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1))
    (hmax2 : w a₂ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₂, w l 1) ≤
      w a₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1))
    (hbr1_neg : w a₀ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase a₀, w l 1) +
      w b₃ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1) -
      (∏ l : Fin 4, w l 1) <
      w b₃ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1))
    (hfroz3_neg : w b₃ 0 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1) <
      ((m 1 / 3 - 1 : ℕ) : ℤ) * (∏ l : Fin 4, w l 1) +
      w b₃ 2 * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase b₃, w l 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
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
  let p₂ : ℕ := m 1 / 3
  change D < α a₀ at hD_lt_αa₀
  change D < γ b₃ at hD_lt_γb₃
  change γ a₀ < D at hγ0
  change γ a₁ < D at hγ1
  change γ a₂ < D at hγ2
  change α a₁ ≤ α a₀ at hmax1
  change α a₂ ≤ α a₀ at hmax2
  change α a₀ + γ b₃ - D < α b₃ at hbr1_neg
  change α b₃ < ((p₂ - 1 : ℕ) : ℤ) * D + γ b₃ at hfroz3_neg
  have hp₂_pos : 1 ≤ p₂ := by dsimp [p₂]; omega
  have hp2_sub : ((p₂ - 1 : ℕ) : ℤ) = (p₂ : ℤ) - 1 := by omega
  have hαa₀_lt_p₂D : α a₀ < (p₂ : ℤ) * D := by
    have : ((p₂ - 1 : ℕ) : ℤ) * D + D = (p₂ : ℤ) * D := by rw [hp2_sub]; ring
    linarith
  have hD_lt_αb₃ : D < α b₃ := by linarith
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if i = b₃ then (if k = 0 ∨ k = 2 then 1 else 0) else 0
  let P : Fin 4 → ℤ := fun i =>
    if i = b₃ then α b₃ + γ b₃ else 0
  have hy_scaled : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i = if j = b₃ then α i + γ i else 0 := by
    intro i j
    rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj]
    · rw [typeVal_fin3_min1]; simp [y, ha₀_neb]
    · rw [typeVal_fin3_min1]; simp [y, ha₁_neb]
    · rw [typeVal_fin3_min1]; simp [y, ha₂_neb]
    · rw [typeVal_fin3_min1]; simp [y, α, γ]; ring
  have hsurp : ∀ i : Fin 4, P i ≤ typeVal (w i) (y i) * σ i := by
    intro i; rw [hy_scaled i i]
    rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi] <;>
      simp [P, ha₀_neb, ha₁_neb, ha₂_neb]
  have hwal : ∀ i j : Fin 4,
      typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i := by
    intro i j; rw [hy_scaled i j, hy_scaled i i]
    rcases hfour_cases i with hi | hi | hi | hi
    · rw [hi]
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] <;>
        simp only [P, ha₀_neb, ha₁_neb, ha₂_neb, ↓reduceIte] <;> linarith
    · rw [hi]
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] <;>
        simp only [P, ha₀_neb, ha₁_neb, ha₂_neb, ↓reduceIte] <;> linarith
    · rw [hi]
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] <;>
        simp only [P, ha₀_neb, ha₁_neb, ha₂_neb, ↓reduceIte] <;> linarith
    · rw [hi]
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] <;>
        simp only [P, ha₀_neb, ha₁_neb, ha₂_neb, ↓reduceIte] <;> linarith
  rcases exists_explicit_walrasian_waterfill 2 (b := 1) (fun i => hpos i 1) y P (m 1)
    hsurp hwal with ⟨c, hc_sum, hx_alloc_y, hc_water, _, _, hefx_mk⟩
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = 1 then c i else 0
  have hy_sum : ∀ k : Fin 3, (∑ i : Fin 4, y i k) =
      if k = 0 ∨ k = 2 then 1 else 0 := by
    intro k
    rw [huniv4, Finset.sum_insert hnot_a₀, Finset.sum_insert hnot_a₁, Finset.sum_pair ha₂_neb]
    simp only [y, ↓reduceIte, ha₀_neb, ha₁_neb, ha₂_neb]
    fin_cases k <;> simp
  refine ⟨x, ?_, hefx_mk ?_⟩
  · intro k
    rw [hx_alloc_y k, hy_sum k]
    fin_cases k <;> simp [hm0, hm2]
  · have hc_ge_p₂ : c b₃ = 0 → ∀ u : Fin 4, u ≠ b₃ → p₂ ≤ c u := by
      intro hcb0 u hub
      have hA_step : ∀ v₁ v₂ : Fin 4, v₁ ≠ b₃ → v₂ ≠ b₃ → c v₂ ≤ c v₁ + 1 := by
        intro v₁ v₂ hv₁ hv₂
        by_cases hcv₂ : c v₂ = 0
        · omega
        · have hpos_v₂ : 1 ≤ c v₂ := by omega
          have hw := hc_water v₁ v₂ hpos_v₂
          have hPv₁ : P v₁ = 0 := by simp [P, hv₁]
          have hPv₂ : P v₂ = 0 := by simp [P, hv₂]
          rw [hPv₁, hPv₂, zero_add, zero_add] at hw
          have hle : ((c v₂ - 1 : ℕ) : ℤ) ≤ (c v₁ : ℤ) := le_of_mul_le_mul_right hw hD_pos
          have hnat : c v₂ - 1 ≤ c v₁ := by exact_mod_cast hle
          omega
      have hcA_sum : c a₀ + c a₁ + c a₂ = m 1 := by
        have hs := hc_sum
        rw [huniv4, Finset.sum_insert hnot_a₀, Finset.sum_insert hnot_a₁,
          Finset.sum_pair ha₂_neb, hcb0] at hs
        omega
      have hs0 := hA_step u a₀ hub ha₀_neb
      have hs1 := hA_step u a₁ hub ha₁_neb
      have hs2 := hA_step u a₂ hub ha₂_neb
      have hdiv := Nat.div_add_mod (m 1) 3
      dsimp [p₂]
      rcases hfour_cases u with hu | hu | hu | hu
      · rw [hu] at hs1 hs2 ⊢; omega
      · rw [hu] at hs0 hs2 ⊢; omega
      · rw [hu] at hs0 hs1 ⊢; omega
      · exact False.elim (hub hu)
    intro i j k
    refine ⟨?_, ?_⟩
    · intro hcj0 hyjk
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] at hcj0 hyjk ⊢
      · simp [y, ha₀_neb] at hyjk
      · simp [y, ha₁_neb] at hyjk
      · simp [y, ha₂_neb] at hyjk
      · by_cases hib : i = b₃
        · rw [hib]
          have hle : typeVal (w b₃) (y b₃) - w b₃ k ≤ typeVal (w b₃) (y b₃) := by
            linarith [hpos b₃ k]
          have hxi : typeVal (w b₃) (y b₃) ≤ typeVal (w b₃) (x b₃) := by
            rw [typeVal_fin3_min1, typeVal_fin3_min1]; dsimp [x]
            linarith [mul_nonneg (Nat.cast_nonneg (c b₃)) (le_of_lt (hpos b₃ 1))]
          linarith
        · have hci_ge : p₂ ≤ c i := hc_ge_p₂ hcj0 i hib
          have hci_D : (p₂ : ℤ) * D ≤ (c i : ℤ) * D :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hci_ge) (le_of_lt hD_pos)
          have hp₂_ge1 : (1 : ℤ) * D ≤ (p₂ : ℤ) * D :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂_pos) (le_of_lt hD_pos)
          have hγi_lt : γ i < D := by
            rcases hfour_cases i with hi | hi | hi | hi
            · rw [hi]; exact hγ0
            · rw [hi]; exact hγ1
            · rw [hi]; exact hγ2
            · exact False.elim (hib hi)
          have hαi_le : α i ≤ α a₀ := by
            rcases hfour_cases i with hi | hi | hi | hi
            · rw [hi]
            · rw [hi]; exact hmax1
            · rw [hi]; exact hmax2
            · exact False.elim (hib hi)
          suffices hmul : (typeVal (w i) (y b₃) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i from
            le_of_mul_le_mul_right hmul (hσ_pos i)
          have hxi_sc : typeVal (w i) (x i) * σ i = (c i : ℤ) * D := by
            rw [typeVal_fin3_min1]; simp [x, y, hib]; rw [mul_assoc, hσD i]
          rw [sub_mul, hy_scaled i b₃, hxi_sc]
          simp only [↓reduceIte]
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hyjk ⊢
          · change α i + γ i - α i ≤ (c i : ℤ) * D
            linarith
          · simp [y] at hyjk
          · change α i + γ i - γ i ≤ (c i : ℤ) * D
            linarith
    · intro _ hkb hyjk
      right; left
      have hsurp_i : P i ≤ typeVal (w i) (y i) * σ i := hsurp i
      change (typeVal (w i) (y j) - w i k) * σ i + D ≤ P j + (typeVal (w i) (y i) * σ i - P i)
      rcases hfour_cases j with hj | hj | hj | hj <;> rw [hj] at hyjk ⊢
      · simp [y, ha₀_neb] at hyjk
      · simp [y, ha₁_neb] at hyjk
      · simp [y, ha₂_neb] at hyjk
      · have hPb : P b₃ = α b₃ + γ b₃ := by simp [P]
        rw [hPb]
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hkb hyjk ⊢
        · have h0 : (typeVal (w i) (y b₃) - w i 0) * σ i = γ i := by
            rw [typeVal_fin3_min1]; simp [y, γ]
          rw [h0]
          rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi] at hsurp_i ⊢ <;> linarith
        · exact False.elim (hkb rfl)
        · have h2 : (typeVal (w i) (y b₃) - w i 2) * σ i = α i := by
            rw [typeVal_fin3_min1]; simp [y, α]
          rw [h2]
          rcases hfour_cases i with hi | hi | hi | hi <;> rw [hi] at hsurp_i ⊢ <;> linarith

/-- Oriented boundary core `m = (1, M₁, 1)` with `|A| = 3`, `|B| = 1`, `2 ≤ |N₀|`, and `3 ≤ M₁`. -/
private theorem exists_one_zero_three_A_one_B_m2_eq_one
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hm0 : m 0 = 1)
    (hm2 : m 2 = 1)
    (hM₁ : 3 ≤ m 1)
    (hN₀ : 2 ≤ (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hA3 : (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card = 3) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
  change 2 ≤ N₀.card at hN₀
  change A.card = 3 at hA3
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB; linarith [(Finset.mem_filter.mp hiA).2, (Finset.mem_filter.mp hiB).2]
  have hunion_AB : A ∪ B = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_filter, true_and]
    rcases lt_or_gt_of_ne (hstrict i (by decide : (1 : Fin 3) ≠ 2)) with h12 | h21
    · exact Or.inr h12
    · exact Or.inl h21
  have hAB_sum : A.card + B.card = 4 := by
    have h := Finset.card_union_of_disjoint hdisj_AB
    rw [hunion_AB] at h; simpa using h.symm
  have hB1 : B.card = 1 := by omega
  rcases Finset.card_eq_one.mp hB1 with ⟨b₃, hB_eq⟩
  have hb₃_B : b₃ ∈ B := by rw [hB_eq]; simp
  have hb₃_notA : b₃ ∉ A := Finset.disjoint_right.mp hdisj_AB hb₃_B
  have hb₃_lt : w b₃ 1 < w b₃ 2 := (Finset.mem_filter.mp hb₃_B).2
  let D : ℤ := ∏ l : Fin 4, w l 1
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 1
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hpos l 1)
  have hσD : ∀ i : Fin 4, w i 1 * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l 1) (Finset.mem_univ i)
  let α : Fin 4 → ℤ := fun i => w i 0 * σ i
  let γ : Fin 4 → ℤ := fun i => w i 2 * σ i
  have hγ_lt_D : ∀ u ∈ A, γ u < D := by
    intro u hu; rw [← hσD u]
    exact mul_lt_mul_of_pos_right (Finset.mem_filter.mp hu).2 (hσ_pos u)
  have hD_lt_γb₃ : D < γ b₃ := by
    rw [← hσD b₃]; exact mul_lt_mul_of_pos_right hb₃_lt (hσ_pos b₃)
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_max_image A α hA_ne with ⟨a₀, ha₀_A, ha₀_max⟩
  have hNA_ne : (N₀ ∩ A).Nonempty := by
    have hNB_le : (N₀ ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hN_eq : N₀ = (N₀ ∩ A) ∪ (N₀ ∩ B) := by
      rw [← Finset.inter_union_distrib_left, hunion_AB, Finset.inter_univ]
    have hN_le : N₀.card ≤ (N₀ ∩ A).card + (N₀ ∩ B).card :=
      calc N₀.card = ((N₀ ∩ A) ∪ (N₀ ∩ B)).card := congrArg Finset.card hN_eq
        _ ≤ (N₀ ∩ A).card + (N₀ ∩ B).card := Finset.card_union_le (N₀ ∩ A) (N₀ ∩ B)
    exact Finset.card_pos.mp (by omega)
  rcases hNA_ne with ⟨z₀, hz₀_NA⟩
  have hD_lt_αa₀ : D < α a₀ := by
    have hz₀_N : z₀ ∈ N₀ := (Finset.mem_inter.mp hz₀_NA).1
    have hz₀_A : z₀ ∈ A := (Finset.mem_inter.mp hz₀_NA).2
    have h10 : w z₀ 1 < w z₀ 0 := (Finset.mem_filter.mp hz₀_N).2.1
    have hD_lt_z₀ : D < α z₀ := by
      rw [← hσD z₀]; exact mul_lt_mul_of_pos_right h10 (hσ_pos z₀)
    exact lt_of_lt_of_le hD_lt_z₀ (ha₀_max z₀ hz₀_A)
  have hAer_card : (A.erase a₀).card = 2 := by rw [Finset.card_erase_of_mem ha₀_A, hA3]
  rcases Finset.card_eq_two.mp hAer_card with ⟨a₁, a₂, ha₁₂, hAer_eq⟩
  have ha₁_er : a₁ ∈ A.erase a₀ := by rw [hAer_eq]; simp
  have ha₂_er : a₂ ∈ A.erase a₀ := by rw [hAer_eq]; simp
  have ha₁_ne0 : a₁ ≠ a₀ := (Finset.mem_erase.mp ha₁_er).1
  have ha₁_A : a₁ ∈ A := (Finset.mem_erase.mp ha₁_er).2
  have ha₂_ne0 : a₂ ≠ a₀ := (Finset.mem_erase.mp ha₂_er).1
  have ha₂_A : a₂ ∈ A := (Finset.mem_erase.mp ha₂_er).2
  have ha₀_neb : a₀ ≠ b₃ := fun h => hb₃_notA (h ▸ ha₀_A)
  have ha₁_neb : a₁ ≠ b₃ := fun h => hb₃_notA (h ▸ ha₁_A)
  have ha₂_neb : a₂ ≠ b₃ := fun h => hb₃_notA (h ▸ ha₂_A)
  have hA_eq : A = insert a₀ ({a₁, a₂} : Finset (Fin 4)) := by
    rw [← hAer_eq, Finset.insert_erase ha₀_A]
  have huniv4 : (Finset.univ : Finset (Fin 4)) =
      insert a₀ (insert a₁ ({a₂, b₃} : Finset (Fin 4))) := by
    ext i
    have hi : i ∈ A ∪ B := by rw [hunion_AB]; exact Finset.mem_univ i
    rw [hA_eq, hB_eq] at hi
    simpa [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hi
  have hfour_cases : ∀ i : Fin 4, i = a₀ ∨ i = a₁ ∨ i = a₂ ∨ i = b₃ := by
    intro i
    have hi : i ∈ insert a₀ (insert a₁ ({a₂, b₃} : Finset (Fin 4))) := by
      rw [← huniv4]; exact Finset.mem_univ i
    simpa [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hi
  have hnot_a₁ : a₁ ∉ ({a₂, b₃} : Finset (Fin 4)) := by simp [ha₁₂, ha₁_neb]
  have hnot_a₀ : a₀ ∉ insert a₁ ({a₂, b₃} : Finset (Fin 4)) := by
    simp [ha₁_ne0.symm, ha₂_ne0.symm, ha₀_neb]
  by_cases hbr1 : α b₃ ≤ α a₀ + γ b₃ - D
  · exact branch1_two_singleton_wf hpos hm0 hm2 ha₁_ne0 ha₂_ne0 ha₀_neb ha₁_neb ha₂_neb
      huniv4 hnot_a₀ hnot_a₁ hfour_cases hD_lt_αa₀ hD_lt_γb₃
      (hγ_lt_D a₀ ha₀_A) (hγ_lt_D a₁ ha₁_A) (hγ_lt_D a₂ ha₂_A)
      (ha₀_max a₁ ha₁_A) (ha₀_max a₂ ha₂_A) hbr1
  · push Not at hbr1
    by_cases hfroz3 : ((m 1 / 3 - 1 : ℕ) : ℤ) * D + γ b₃ ≤ α b₃
    · exact branch2_froz3_equit hpos hm0 hm2 hM₁ ha₁_ne0 ha₂_ne0 ha₁₂ ha₀_neb ha₁_neb ha₂_neb
        huniv4 hnot_a₀ hnot_a₁ hfour_cases hD_lt_γb₃
        (hγ_lt_D a₀ ha₀_A) (hγ_lt_D a₁ ha₁_A) (hγ_lt_D a₂ ha₂_A) hfroz3
    · push Not at hfroz3
      exact branch3_combined_wf hpos hm0 hm2 hM₁ ha₀_neb ha₁_neb ha₂_neb
        huniv4 hnot_a₀ hnot_a₁ hfour_cases hD_lt_αa₀ hD_lt_γb₃
        (hγ_lt_D a₀ ha₀_A) (hγ_lt_D a₁ ha₁_A) (hγ_lt_D a₂ ha₂_A)
        (ha₀_max a₁ ha₁_A) (ha₀_max a₂ ha₂_A) hbr1 hfroz3

/-- **Unconditional `m₀ = 1, min(m₁, m₂) ≤ 1` Four-Agent Complete `EFX₀` Theorem**:
For any strictly positive, strict-order four-agent three-type valuation profile `w : Fin 4 → Fin 3 → ℤ`
with `m 0 = 1`, `1 < |N₀|`, and `m 1 ≤ 1 ∨ m 2 ≤ 1`, a complete `IsTypeCountEFX0 w` allocation of
`m` exists unconditionally. -/
theorem exists_typeCount_efx0_one_zero_min_subfav_le_one
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hm0 : m 0 = 1)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hmin : m 1 ≤ 1 ∨ m 2 ≤ 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  have hw_nn : IsNonnegTypeProfile w := fun i k => le_of_lt (hpos i k)
  by_cases hm10 : m 1 = 0
  · exact exists_typeCount_efx0_three_types_of_zero_stock hw_nn 1 hm10
  by_cases hm20 : m 2 = 0
  · exact exists_typeCount_efx0_three_types_of_zero_stock hw_nn 2 hm20
  have hm2_eq1_solver : ∀ (w₀ : Fin 4 → Fin 3 → ℤ) (m₀ : Fin 3 → ℕ),
      IsPosTypeProfile w₀ → IsStrictTypeOrder w₀ →
      m₀ 0 = 1 → 1 ≤ m₀ 1 → m₀ 2 = 1 →
      m₀ 0 < (Finset.univ.filter (fun i : Fin 4 => w₀ i 1 < w₀ i 0 ∧ w₀ i 2 < w₀ i 0)).card →
      ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m₀ x ∧ IsTypeCountEFX0 w₀ x := by
    intro w₀ m₀ hpos₀ hstrict₀ hm₀0 hm₀1_pos hm₀2 hm₀_lt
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
    by_cases hB_ge2 : 2 ≤ B₀.card
    · exact exists_typeCount_efx0_one_zero_scarce_subfav hpos₀ hstrict₀ hm₀0 hm₀_lt
        (Or.inr (by change m₀ 2 < B₀.card; omega))
    · by_cases hB0 : B₀.card = 0
      · have hallA : ∀ i : Fin 4, w₀ i 2 < w₀ i 1 := by
          intro i
          have hi : i ∈ A₀ ∪ B₀ := by rw [hunion]; exact Finset.mem_univ i
          rw [Finset.card_eq_zero.mp hB0] at hi
          have hiA : i ∈ A₀ := by simpa using hi
          exact (Finset.mem_filter.mp hiA).2
        exact exists_typeCount_efx0_one_zero_all_same_subfav hpos₀ hm₀0 hm₀_lt (Or.inl hallA)
      · have hB1 : B₀.card = 1 := by omega
        have hA3 : A₀.card = 3 := by omega
        by_cases hlt3 : m₀ 1 < 3
        · exact exists_typeCount_efx0_one_zero_scarce_subfav hpos₀ hstrict₀ hm₀0 hm₀_lt
            (Or.inl (by change m₀ 1 < A₀.card; omega))
        · exact exists_one_zero_three_A_one_B_m2_eq_one hpos₀ hstrict₀ hm₀0 hm₀2 (by omega)
            (by omega) hA3
  rcases hmin with hm1_le1 | hm2_le1
  · have hm1_eq1 : m 1 = 1 := by omega
    let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
    have hsw_inj : Function.Injective sw := fun a b h => by
      have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
    let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
    let m' : Fin 3 → ℕ := fun k => m (sw k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
    have hstrict' : IsStrictTypeOrder w' := fun i _ _ hab heq =>
      hstrict i (fun h => hab (hsw_inj h)) heq
    have hN₀_eq : (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)) =
        (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)) := by
      ext i; simp [w', sw, and_comm]
    rcases hm2_eq1_solver w' m' hpos' hstrict' hm0 (by dsimp [m', sw]; omega)
      (by dsimp [m', sw]; exact hm1_eq1) (by rw [hN₀_eq]; exact hm0_lt) with ⟨x', hx'_alloc, hx'_efx⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k => x' i (sw k)
    have hx_val : ∀ i j : Fin 4, typeVal (w i) (x j) = typeVal (w' i) (x' j) := by
      intro i j; rw [typeVal_fin3_min1, typeVal_fin3_min1]; dsimp [x, w', sw]; ring
    refine ⟨x, ?_, ?_⟩
    · intro k; have h := hx'_alloc (sw k); fin_cases k <;> simpa [x, m', sw] using h
    · intro i j k hxk; rw [hx_val i j, hx_val i i]
      simpa [w', hsw_inv k] using hx'_efx i j (sw k) hxk
  · exact hm2_eq1_solver w m hpos hstrict hm0 (by omega) (by omega) hm0_lt

end OneZeroMinSubfav

end TruthMines.AdditiveEFX
