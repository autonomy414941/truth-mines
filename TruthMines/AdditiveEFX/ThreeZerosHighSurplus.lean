/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.SeparableWalrasian
public import TruthMines.AdditiveEFX.SubFavoriteLifting
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-!
# Explicit Dual Walrasian Water-Filling for Four-Agent Three-Type `m₀ = 3` High-Surplus Profiles

When four agents (`Fin 4`) have strict preferences over three good types (`Fin 3`) with
`m 0 = 3 < |N₀|` (so all four agents rank type `0` strictly first) and `max_worst ≤ 2`
(so exactly two agents rank `0 > 1 > 2` and two rank `0 > 2 > 1`), peeling off
`p = min (m 1 / 2) (m 2 / 2)` sub-favorite rounds via `isTypeCountEFX0_add_subfavRound_mul`
leaves residual multiplicities `(3, r₁, r₂)` with `min r₁ r₂ ≤ 1`.

This module proves the **Dual High-Surplus `m₀ = 3` Theorem**
(`exists_typeCount_efx0_three_zeros_high_surplus`):
whenever `r₁ ≤ 1` and `∃ i, w i 0 ≤ (r₂ : ℤ) * w i 2`, or symmetrically `r₂ ≤ 1` and
`∃ i, w i 0 ≤ (r₁ : ℤ) * w i 1`, an explicit closed-form Walrasian equilibrium and discrete
water-filling lifted by `p` sub-favorite rounds yields an unconditional complete
`IsTypeCountEFX0 w` allocation:

1. **`r₁ = 0` (`exists_three_zeros_r1_zero_high_surplus`)**:
   Assign `0` to `u = argmin_i (w i 0 * σ i)` and `e₀` to `i ≠ u` with explicit Walrasian prices
   `P u = 0`, `P i = w u 0 * σ u` (`i ≠ u`).
2. **`r₁ = 1`, Regime A (`¬ ∃ j₀ ∈ B, ∀ i ∈ A, v₀ j₀ < v₀ i`)**:
   Assign `e₁` to `t = argmin_i ((w i 0 - w i 1) * σ i)` and `e₀` to `i ≠ t` with explicit
   Walrasian prices `P₀ = min_i (w i 0 * σ i)` and `P₁ = P₀ + (w t 1 - w t 0) * σ t > D`.
3. **`r₁ = 1`, Regime B (`∃ j₀ ∈ B, ∀ i ∈ A, v₀ j₀ < v₀ i`)**:
   Assign `0` to `u = argmin_i (w i 0 * σ i)` (proved `u ∈ B`), `e₀ + e₁` to
   `a₁ = argmax_{i ∈ A} (w i 1 * σ i)`, and `e₀` to the remaining two agents (`a₂ ∈ A`, `b₂ ∈ B`),
   with explicit Walrasian prices `P u = 0`, `P(e₀) = w u 0 * σ u`,
   `P(e₀ + e₁) = w u 0 * σ u + w a₂ 1 * σ a₂` (`P(e₀ + e₁) - P(e₀) > D`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section ThreeZerosHighSurplus

private lemma prod_pos_fin4 {w : Fin 4 → Fin 3 → ℤ} {b : Fin 3}
    (hwb : ∀ i : Fin 4, 0 < w i b) (s : Finset (Fin 4)) :
    0 < ∏ l ∈ s, w l b :=
  Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hwb l)

private lemma mul_erase_prod_fin4 (w : Fin 4 → Fin 3 → ℤ) (b : Fin 3) (i : Fin 4) :
    w i b * (∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l b) =
      ∏ l : Fin 4, w l b :=
  Finset.mul_prod_erase (Finset.univ : Finset (Fin 4)) (fun l => w l b) (Finset.mem_univ i)

/-- **Case `r₁ = 0` High-Surplus Water-Filling**:
For four agents all ranking `0` strictly above `2`, if `∃ i, w i 0 ≤ (r₂ : ℤ) * w i 2`, then
assigning `0` to the agent `u` minimizing `w i 0 * σ i`, `e₀` to `i ≠ u`, and water-filling `r₂`
copies of type `2` above `P u = 0`, `P i = w u 0 * σ u` produces an `IsTypeCountEFX0` allocation
of `(3, 0, r₂)` satisfying the catch-up bound
`∀ i j, typeVal (w i) (x j) ≤ typeVal (w i) (x i) + max (w i 1) (w i 2)`. -/
theorem exists_three_zeros_r1_zero_high_surplus
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hfav0 : ∀ i : Fin 4, w i 1 < w i 0 ∧ w i 2 < w i 0)
    (r₂ : ℕ)
    (hsurp_catch : ∃ i : Fin 4, w i 0 ≤ (r₂ : ℤ) * w i 2) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then 0 else r₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i j : Fin 4, typeVal (w i) (x j) ≤ typeVal (w i) (x i) + max (w i 1) (w i 2)) := by
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  have hD_pos : 0 < D := prod_pos_fin4 (fun i => hpos i 2) Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => prod_pos_fin4 (fun l => hpos l 2) _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i => mul_erase_prod_fin4 w 2 i
  let v0 : Fin 4 → ℤ := fun i => w i 0 * σ i
  rcases Finset.exists_min_image (Finset.univ : Finset (Fin 4)) v0 Finset.univ_nonempty with
    ⟨u, _, hu_min⟩
  have hu_le : ∀ i : Fin 4, v0 u ≤ v0 i := fun i => hu_min i (Finset.mem_univ i)
  let P : Fin 4 → ℤ := fun i => if i = u then 0 else v0 u
  rcases exists_discrete_waterfill P hD_pos r₂ with ⟨c, hc_sum, hc_water⟩
  let x : Fin 4 → Fin 3 → ℕ := fun i k =>
    if k = 0 then (if i = u then 0 else 1)
    else if k = 1 then 0
    else c i
  have hx_val : ∀ i j : Fin 4,
      typeVal (w i) (x j) = (if j = u then 0 else w i 0) + (c j : ℤ) * w i 2 := by
    intro i j
    rw [typeVal_fin3]
    by_cases hju : j = u <;> simp [x, hju]
  have hx_scaled : ∀ i j : Fin 4,
      typeVal (w i) (x j) * σ i = (if j = u then 0 else v0 i) + (c j : ℤ) * D := by
    intro i j
    rw [hx_val i j, add_mul, mul_assoc, hσD i]
    by_cases hju : j = u <;> simp [v0, hju]
  have hwal : ∀ i j : Fin 4,
      (if j = u then (0 : ℤ) else v0 i) - P j ≤ (if i = u then 0 else v0 i) - P i := by
    intro i j
    by_cases hiu : i = u <;> by_cases hju : j = u <;> simp [P, hiu, hju, hu_le i]
  have hnum_efx : ∀ i j : Fin 4, 1 ≤ c j →
      typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i) := by
    intro i j hcj
    have hmul : (typeVal (w i) (x j) - w i 2) * σ i ≤ typeVal (w i) (x i) * σ i := by
      rw [sub_mul, hx_scaled i j, hx_scaled i i, hσD i]
      have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
        have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
        rw [this, sub_mul, one_mul]
      linarith [hc_water i j hcj, hwal i j]
    exact le_of_mul_le_mul_right hmul (hσ_pos i)
  have hu_catch : v0 u ≤ (c u : ℤ) * D := by
    by_cases hother : ∃ j : Fin 4, j ≠ u ∧ 1 ≤ c j
    · rcases hother with ⟨j, hju, hcj⟩
      have hw_step := hc_water u j hcj
      simp only [P, ↓reduceIte, hju, zero_add] at hw_step
      have hnn : (0 : ℤ) ≤ ((c j - 1 : ℕ) : ℤ) * D := by positivity
      linarith
    · push Not at hother
      have hcu_eq : c u = r₂ := by
        have hsum_eq : ∑ j : Fin 4, c j = c u := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          have hzero : ∑ j ∈ Finset.univ.erase u, c j = 0 :=
            Finset.sum_eq_zero (fun j hj => by
              have hne : j ≠ u := (Finset.mem_erase.mp hj).1
              have := hother j hne; omega)
          omega
        omega
      rcases hsurp_catch with ⟨i₀, hi₀⟩
      have hmul : v0 i₀ ≤ (r₂ : ℤ) * D := by
        have h1 : w i₀ 0 * σ i₀ ≤ ((r₂ : ℤ) * w i₀ 2) * σ i₀ :=
          mul_le_mul_of_nonneg_right hi₀ (le_of_lt (hσ_pos i₀))
        rw [mul_assoc, hσD i₀] at h1
        exact h1
      rw [hcu_eq]
      exact le_trans (hu_le i₀) hmul
  have hval_nonneg : ∀ i : Fin 4, 0 ≤ typeVal (w i) (x i) := by
    intro i
    rw [hx_val i i]
    have h1 : 0 ≤ (c i : ℤ) * w i 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
    by_cases hiu : i = u
    · simp only [hiu, ↓reduceIte, zero_add]
      exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos u 2))
    · simp only [hiu, ↓reduceIte]
      linarith [hpos i 0]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · change (∑ i : Fin 4, if i = u then (0 : ℕ) else 1) = 3
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase u, (if i = u then (0 : ℕ) else 1) =
          ∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase u, (1 : ℕ) :=
        Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
      simp only [↓reduceIte, zero_add, h1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u)]
      simp
    · change (∑ _i : Fin 4, (0 : ℕ)) = 0; simp
    · simpa [x] using hc_sum
  · intro i j k hxk
    fin_cases k
    · change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
      by_cases hcj0 : c j = 0
      · have hne : j ≠ u := by
          intro h; simp [x, h] at hxk
        rw [hx_val i j]
        simp only [hne, ↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero, sub_self]
        exact hval_nonneg i
      · have hcj : 1 ≤ c j := by omega
        linarith [hnum_efx i j hcj, (hfav0 i).2]
    · simp [x] at hxk
    · exact hnum_efx i j (by simpa [x] using hxk)
  · intro i j
    by_cases hcj : 1 ≤ c j
    · have h1 := hnum_efx i j hcj
      have h2 : w i 2 ≤ max (w i 1) (w i 2) := le_max_right _ _
      linarith
    · have hcj0 : c j = 0 := by omega
      have hmax_pos : 0 ≤ max (w i 1) (w i 2) := le_trans (le_of_lt (hpos i 2)) (le_max_right _ _)
      by_cases hju : j = u
      · rw [hx_val i j, hcj0]
        simp only [hju, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
        linarith [hval_nonneg i]
      · rw [hx_val i j]
        simp only [hju, ↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero]
        by_cases hiu : i = u
        · subst i
          have hmul : w u 0 * σ u ≤ typeVal (w u) (x u) * σ u := by
            rw [hx_scaled u u]
            simp only [↓reduceIte, zero_add]
            exact hu_catch
          have hle : w u 0 ≤ typeVal (w u) (x u) := le_of_mul_le_mul_right hmul (hσ_pos u)
          linarith
        · rw [hx_val i i]
          simp only [hiu, ↓reduceIte]
          have h1 : 0 ≤ (c i : ℤ) * w i 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
          linarith

/-- **Case `r₁ = 1` High-Surplus Dual Water-Filling**:
For four agents all ranking `0` strictly first with exactly two agents in
`A = {i | w i 2 < w i 1}` and two in `B = {i | w i 1 < w i 2}`, if
`∃ i, w i 0 ≤ (r₂ : ℤ) * w i 2`, then either Regime A (`y₀ = [e₀, e₀, e₀, e₁]`) or Regime B
(`y₀' = [e₀ + e₁, e₀, e₀, 0]`) with explicit closed-form Walrasian prices and discrete
water-filling produces an `IsTypeCountEFX0` allocation of `(3, 1, r₂)` satisfying the catch-up
bound `∀ i j, typeVal (w i) (x j) ≤ typeVal (w i) (x i) + max (w i 1) (w i 2)`. -/
theorem exists_three_zeros_r1_one_high_surplus
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hfav0 : ∀ i : Fin 4, w i 1 < w i 0 ∧ w i 2 < w i 0)
    (hcardA : (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card = 2)
    (r₂ : ℕ)
    (hsurp_catch : ∃ i : Fin 4, w i 0 ≤ (r₂ : ℤ) * w i 2) :
    ∃ x : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then 1 else r₂) x ∧
      IsTypeCountEFX0 w x ∧
      (∀ i j : Fin 4, typeVal (w i) (x j) ≤ typeVal (w i) (x i) + max (w i 1) (w i 2)) := by
  let D : ℤ := ∏ l : Fin 4, w l 2
  let σ : Fin 4 → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset (Fin 4)).erase i, w l 2
  have hD_pos : 0 < D := prod_pos_fin4 (fun i => hpos i 2) Finset.univ
  have hσ_pos : ∀ i : Fin 4, 0 < σ i := fun i => prod_pos_fin4 (fun l => hpos l 2) _
  have hσD : ∀ i : Fin 4, w i 2 * σ i = D := fun i => mul_erase_prod_fin4 w 2 i
  let v0 : Fin 4 → ℤ := fun i => w i 0 * σ i
  let v1 : Fin 4 → ℤ := fun i => w i 1 * σ i
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  have hv1_gt_D : ∀ i ∈ A, D < v1 i := by
    intro i hi
    have hlt : w i 2 < w i 1 := (Finset.mem_filter.mp hi).2
    have := mul_lt_mul_of_pos_right hlt (hσ_pos i)
    rwa [hσD i] at this
  have hv1_lt_D : ∀ i : Fin 4, i ∉ A → v1 i < D := by
    intro i hi
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    have hle : w i 1 ≤ w i 2 := by
      by_contra hlt; push Not at hlt
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    have hlt : w i 1 < w i 2 := lt_of_le_of_ne hle hne
    have := mul_lt_mul_of_pos_right hlt (hσ_pos i)
    rwa [hσD i] at this
  have hA_nonempty : A.Nonempty := Finset.card_pos.mp (by dsimp [A]; omega)
  by_cases hB : ∃ j₀ : Fin 4, j₀ ∉ A ∧ ∀ i ∈ A, v0 j₀ < v0 i
  · -- **Regime B**: `y₀' = [e₀ + e₁, e₀, e₀, 0]`
    rcases hB with ⟨j₀, hj₀B, hj₀_lt⟩
    rcases Finset.exists_min_image (Finset.univ : Finset (Fin 4)) v0 Finset.univ_nonempty with
      ⟨u, _, hu_min⟩
    have hu_le : ∀ i : Fin 4, v0 u ≤ v0 i := fun i => hu_min i (Finset.mem_univ i)
    have huB : u ∉ A := by
      intro huA
      have h1 := hu_le j₀
      have h2 := hj₀_lt u huA
      linarith
    rcases Finset.exists_max_image A v1 hA_nonempty with ⟨a₁, ha₁A, ha₁_max⟩
    have ha₂_card : (A.erase a₁).card = 1 := by
      rw [Finset.card_erase_of_mem ha₁A]; dsimp [A]; omega
    rcases Finset.card_eq_one.mp ha₂_card with ⟨a₂, ha₂_eq⟩
    have ha₂_mem_erase : a₂ ∈ A.erase a₁ := by rw [ha₂_eq]; simp
    have ha₂_ne_a₁ : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_mem_erase).1
    have ha₂A : a₂ ∈ A := (Finset.mem_erase.mp ha₂_mem_erase).2
    have ha₁_ne_u : a₁ ≠ u := fun h => huB (h ▸ ha₁A)
    have hu_ne_a₁ : u ≠ a₁ := ha₁_ne_u.symm
    have ha₂_ne_u : a₂ ≠ u := fun h => huB (h ▸ ha₂A)
    have hv1_a₂_le_a₁ : v1 a₂ ≤ v1 a₁ := ha₁_max a₂ ha₂A
    have hA_pair : ∀ i ∈ A, i = a₁ ∨ i = a₂ := by
      intro i hi
      by_cases hia₁ : i = a₁
      · exact Or.inl hia₁
      · right
        have hmem : i ∈ A.erase a₁ := Finset.mem_erase.mpr ⟨hia₁, hi⟩
        rw [ha₂_eq, Finset.mem_singleton] at hmem
        exact hmem
    let P : Fin 4 → ℤ := fun i =>
      if i = u then 0 else if i = a₁ then v0 u + v1 a₂ else v0 u
    rcases exists_discrete_waterfill P hD_pos r₂ with ⟨c, hc_sum, hc_water⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k = 0 then (if i = u then 0 else 1)
      else if k = 1 then (if i = a₁ then 1 else 0)
      else c i
    have hx_val : ∀ i j : Fin 4,
        typeVal (w i) (x j) =
          (if j = u then 0 else w i 0) + (if j = a₁ then w i 1 else 0) + (c j : ℤ) * w i 2 := by
      intro i j
      rw [typeVal_fin3]
      by_cases hju : j = u <;> by_cases hja₁ : j = a₁ <;> simp [x, hju, hja₁]
    have hx_scaled : ∀ i j : Fin 4,
        typeVal (w i) (x j) * σ i =
          (if j = u then 0 else v0 i) + (if j = a₁ then v1 i else 0) + (c j : ℤ) * D := by
      intro i j
      rw [hx_val i j, add_mul, add_mul, mul_assoc, hσD i]
      by_cases hju : j = u <;> by_cases hja₁ : j = a₁ <;> simp [v0, v1, hju, hja₁]
    have hwal : ∀ i j : Fin 4,
        ((if j = u then (0 : ℤ) else v0 i) + (if j = a₁ then v1 i else 0)) - P j ≤
        ((if i = u then (0 : ℤ) else v0 i) + (if i = a₁ then v1 i else 0)) - P i := by
      intro i j
      have hv1_a₂_gt : D < v1 a₂ := hv1_gt_D a₂ ha₂A
      have hdiff_i : ∀ l : Fin 4, l ≠ a₁ → v1 l ≤ v1 a₂ := by
        intro l hla₁
        by_cases hlA : l ∈ A
        · rcases hA_pair l hlA with rfl | rfl
          · exact absurd rfl hla₁
          · exact le_refl _
        · linarith [hv1_lt_D l hlA, hv1_a₂_gt]
      by_cases hiu : i = u
      · subst i
        by_cases hju : j = u
        · subst j; simp [P]
        · by_cases hja₁ : j = a₁
          · subst j
            simp only [P, ↓reduceIte, ha₁_ne_u, hu_ne_a₁]
            linarith [hdiff_i u hu_ne_a₁]
          · simp [P, hju, hja₁, hu_ne_a₁]
      · by_cases hia₁ : i = a₁
        · subst i
          by_cases hju : j = u
          · subst j
            simp only [P, ↓reduceIte, ha₁_ne_u, hu_ne_a₁]
            linarith [hu_le a₁, hv1_a₂_le_a₁]
          · by_cases hja₁ : j = a₁
            · subst j; simp [P]
            · simp only [P, ↓reduceIte, hju, hja₁, ha₁_ne_u]
              linarith [hv1_a₂_le_a₁]
        · by_cases hju : j = u
          · subst j
            simp only [P, ↓reduceIte, hiu, hia₁, hu_ne_a₁]
            linarith [hu_le i]
          · by_cases hja₁ : j = a₁
            · subst j
              simp only [P, ↓reduceIte, hiu, hia₁, ha₁_ne_u]
              linarith [hdiff_i i hia₁]
            · simp [P, hiu, hia₁, hju, hja₁]
    have hnum_efx : ∀ i j : Fin 4, 1 ≤ c j →
        typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i) := by
      intro i j hcj
      have hmul : (typeVal (w i) (x j) - w i 2) * σ i ≤ typeVal (w i) (x i) * σ i := by
        rw [sub_mul, hx_scaled i j, hx_scaled i i, hσD i]
        have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
          have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
          rw [this, sub_mul, one_mul]
        linarith [hc_water i j hcj, hwal i j]
      exact le_of_mul_le_mul_right hmul (hσ_pos i)
    have hu_catch : v0 u ≤ (c u : ℤ) * D := by
      by_cases hother : ∃ j : Fin 4, j ≠ u ∧ 1 ≤ c j
      · rcases hother with ⟨j, hju, hcj⟩
        have hw_step := hc_water u j hcj
        have hPj_ge : v0 u ≤ P j := by
          by_cases hja₁ : j = a₁
          · simp only [P, hja₁, ha₁_ne_u, ↓reduceIte]
            linarith [hv1_gt_D a₂ ha₂A, hD_pos]
          · simp [P, hju, hja₁]
        simp only [P, ↓reduceIte, zero_add] at hw_step
        have hnn : (0 : ℤ) ≤ ((c j - 1 : ℕ) : ℤ) * D := by positivity
        linarith
      · push Not at hother
        have hcu_eq : c u = r₂ := by
          have hsum_eq : ∑ j : Fin 4, c j = c u := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
            have hzero : ∑ j ∈ Finset.univ.erase u, c j = 0 :=
              Finset.sum_eq_zero (fun j hj => by
                have hne : j ≠ u := (Finset.mem_erase.mp hj).1
                have := hother j hne; omega)
            omega
          omega
        rcases hsurp_catch with ⟨i₀, hi₀⟩
        have hmul : v0 i₀ ≤ (r₂ : ℤ) * D := by
          have h1 : w i₀ 0 * σ i₀ ≤ ((r₂ : ℤ) * w i₀ 2) * σ i₀ :=
            mul_le_mul_of_nonneg_right hi₀ (le_of_lt (hσ_pos i₀))
          rw [mul_assoc, hσD i₀] at h1
          exact h1
        rw [hcu_eq]
        exact le_trans (hu_le i₀) hmul
    have hu_val_ge : w u 0 ≤ typeVal (w u) (x u) := by
      have hmul : w u 0 * σ u ≤ typeVal (w u) (x u) * σ u := by
        rw [hx_scaled u u]
        simp only [↓reduceIte, hu_ne_a₁, zero_add]
        exact hu_catch
      exact le_of_mul_le_mul_right hmul (hσ_pos u)
    have hvi_ge_e0 : ∀ i : Fin 4, w i 0 ≤ typeVal (w i) (x i) := by
      intro i
      by_cases hiu : i = u
      · subst i; exact hu_val_ge
      · rw [hx_val i i]
        simp only [hiu, ↓reduceIte]
        have h1 : 0 ≤ (c i : ℤ) * w i 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
        by_cases hia₁ : i = a₁
        · simp only [hia₁, ↓reduceIte]
          have h1' : 0 ≤ (c a₁ : ℤ) * w a₁ 2 :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos a₁ 2))
          linarith [hpos a₁ 1]
        · simp only [hia₁, ↓reduceIte, add_zero]
          linarith
    refine ⟨x, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · change (∑ i : Fin 4, if i = u then (0 : ℕ) else 1) = 3
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase u, (if i = u then (0 : ℕ) else 1) =
            ∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase u, (1 : ℕ) :=
          Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
        simp only [↓reduceIte, zero_add, h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u)]
        simp
      · change (∑ i : Fin 4, if i = a₁ then (1 : ℕ) else 0) = 1
        simp
      · simpa [x] using hc_sum
    · intro i j k hxk
      fin_cases k
      · change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
        by_cases hcj : 1 ≤ c j
        · linarith [hnum_efx i j hcj, (hfav0 i).2]
        · have hcj0 : c j = 0 := by omega
          have hju : j ≠ u := by intro h; simp [x, h] at hxk
          rw [hx_val i j]
          simp only [hju, ↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero]
          by_cases hja₁ : j = a₁
          · simp only [hja₁, ↓reduceIte]
            linarith [hvi_ge_e0 i, (hfav0 i).1]
          · simp only [hja₁, ↓reduceIte, add_zero, sub_self]
            linarith [hvi_ge_e0 i, hpos i 0]
      · change typeVal (w i) (x j) - w i 1 ≤ typeVal (w i) (x i)
        have hja₁ : j = a₁ := by
          by_contra hne; simp [x, hne] at hxk
        subst j
        by_cases hcj : 1 ≤ c a₁
        · have hw_step := hc_water i a₁ hcj
          have hwal_a₂ := hwal i a₂
          have hmul : (typeVal (w i) (x a₁) - w i 1) * σ i ≤ typeVal (w i) (x i) * σ i := by
            rw [sub_mul, hx_scaled i a₁, hx_scaled i i]
            simp only [ha₁_ne_u, ↓reduceIte]
            have hcast : ((c a₁ - 1 : ℕ) : ℤ) * D = (c a₁ : ℤ) * D - D := by
              have : ((c a₁ - 1 : ℕ) : ℤ) = (c a₁ : ℤ) - 1 := by omega
              rw [this, sub_mul, one_mul]
            simp only [P, ha₁_ne_u, ↓reduceIte] at hw_step
            simp only [P, ha₂_ne_u, ha₂_ne_a₁, ↓reduceIte] at hwal_a₂
            have hv1_a₂_gt : D < v1 a₂ := hv1_gt_D a₂ ha₂A
            linarith
          exact le_of_mul_le_mul_right hmul (hσ_pos i)
        · have hcj0 : c a₁ = 0 := by omega
          rw [hx_val i a₁]
          simp only [ha₁_ne_u, ↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero,
            add_sub_cancel_right]
          exact hvi_ge_e0 i
      · exact hnum_efx i j (by simpa [x] using hxk)
    · intro i j
      by_cases hcj : 1 ≤ c j
      · linarith [hnum_efx i j hcj, le_max_right (w i 1) (w i 2)]
      · have hcj0 : c j = 0 := by omega
        by_cases hju : j = u
        · rw [hx_val i j, hcj0]
          simp only [hju, ↓reduceIte, hu_ne_a₁, Nat.cast_zero, zero_mul, add_zero]
          linarith [hvi_ge_e0 i, hpos i 0, hpos i 2, le_max_right (w i 1) (w i 2)]
        · by_cases hja₁ : j = a₁
          · rw [hx_val i j, hcj0]
            simp only [hja₁, ha₁_ne_u, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
            linarith [hvi_ge_e0 i, le_max_left (w i 1) (w i 2)]
          · rw [hx_val i j]
            simp only [hju, hja₁, ↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero]
            linarith [hvi_ge_e0 i, hpos i 2, le_max_right (w i 1) (w i 2)]
  · -- **Regime A**: `¬ ∃ j₀ ∉ A, ∀ i ∈ A, v0 j₀ < v0 i` -> `y₀ = [e₀, e₀, e₀, e₁]`
    push Not at hB
    rcases Finset.exists_min_image (Finset.univ : Finset (Fin 4))
        (fun i => v0 i - v1 i) Finset.univ_nonempty with ⟨t, _, ht_min⟩
    have ht_le : ∀ i : Fin 4, v0 t - v1 t ≤ v0 i - v1 i := fun i => ht_min i (Finset.mem_univ i)
    rcases Finset.exists_min_image (Finset.univ : Finset (Fin 4)) v0 Finset.univ_nonempty with
      ⟨i₀, _, hi₀_min⟩
    have hi₀_le : ∀ i : Fin 4, v0 i₀ ≤ v0 i := fun i => hi₀_min i (Finset.mem_univ i)
    let P₀ : ℤ := v0 i₀
    let P₁ : ℤ := P₀ + v1 t - v0 t
    have hD_lt_P₁ : D < P₁ := by
      by_cases hi₀A : i₀ ∈ A
      · have h1 := ht_le i₀
        have h2 := hv1_gt_D i₀ hi₀A
        dsimp [P₁, P₀]; linarith
      · rcases hB i₀ hi₀A with ⟨a, haA, ha_le⟩
        have h1 := ht_le a
        have h2 := hv1_gt_D a haA
        dsimp [P₁, P₀]; linarith
    let P : Fin 4 → ℤ := fun i => if i = t then P₁ else P₀
    rcases exists_discrete_waterfill P hD_pos r₂ with ⟨c, hc_sum, hc_water⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k = 0 then (if i = t then 0 else 1)
      else if k = 1 then (if i = t then 1 else 0)
      else c i
    have hx_val : ∀ i j : Fin 4,
        typeVal (w i) (x j) = (if j = t then w i 1 else w i 0) + (c j : ℤ) * w i 2 := by
      intro i j
      rw [typeVal_fin3]
      by_cases hjt : j = t <;> simp [x, hjt]
    have hx_scaled : ∀ i j : Fin 4,
        typeVal (w i) (x j) * σ i = (if j = t then v1 i else v0 i) + (c j : ℤ) * D := by
      intro i j
      rw [hx_val i j, add_mul, mul_assoc, hσD i]
      by_cases hjt : j = t <;> simp [v0, v1, hjt]
    have hsurp : ∀ i : Fin 4, P i ≤ if i = t then v1 i else v0 i := by
      intro i
      by_cases hit : i = t
      · subst i; simp only [P, ↓reduceIte, P₁, P₀]; linarith [hi₀_le t]
      · simp only [P, hit, ↓reduceIte, P₀]; exact hi₀_le i
    have hwal : ∀ i j : Fin 4,
        (if j = t then v1 i else v0 i) - P j ≤ (if i = t then v1 i else v0 i) - P i := by
      intro i j
      by_cases hit : i = t <;> by_cases hjt : j = t
      · simp [P, hit, hjt]
      · subst i; simp only [P, ↓reduceIte, hjt, P₁]; linarith
      · subst j; simp only [P, ↓reduceIte, hit, P₁]; linarith [ht_le i]
      · simp [P, hit, hjt]
    have hnum_efx : ∀ i j : Fin 4, 1 ≤ c j →
        typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i) := by
      intro i j hcj
      have hmul : (typeVal (w i) (x j) - w i 2) * σ i ≤ typeVal (w i) (x i) * σ i := by
        rw [sub_mul, hx_scaled i j, hx_scaled i i, hσD i]
        have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
          have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
          rw [this, sub_mul, one_mul]
        linarith [hc_water i j hcj, hwal i j]
      exact le_of_mul_le_mul_right hmul (hσ_pos i)
    have ht_catch : v0 t ≤ v1 t + (c t : ℤ) * D := by
      by_cases hother : ∃ j : Fin 4, j ≠ t ∧ 1 ≤ c j
      · rcases hother with ⟨j, hjt, hcj⟩
        have hw_step := hc_water t j hcj
        simp only [P, ↓reduceIte, hjt] at hw_step
        have hnn : (0 : ℤ) ≤ ((c j - 1 : ℕ) : ℤ) * D := by positivity
        dsimp [P₁] at hw_step
        linarith
      · push Not at hother
        have hct_eq : c t = r₂ := by
          have hsum_eq : ∑ j : Fin 4, c j = c t := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
            have hzero : ∑ j ∈ Finset.univ.erase t, c j = 0 :=
              Finset.sum_eq_zero (fun j hj => by
                have hne : j ≠ t := (Finset.mem_erase.mp hj).1
                have := hother j hne; omega)
            omega
          omega
        rcases hsurp_catch with ⟨i₁, hi₁⟩
        have hmul : v0 i₁ ≤ (r₂ : ℤ) * D := by
          have h1 : w i₁ 0 * σ i₁ ≤ ((r₂ : ℤ) * w i₁ 2) * σ i₁ :=
            mul_le_mul_of_nonneg_right hi₁ (le_of_lt (hσ_pos i₁))
          rw [mul_assoc, hσD i₁] at h1
          exact h1
        have hv1_pos : 0 < v1 i₁ := mul_pos (hpos i₁ 1) (hσ_pos i₁)
        rw [hct_eq]
        linarith [ht_le i₁]
    have hval_nonneg : ∀ i : Fin 4, 0 ≤ typeVal (w i) (x i) := by
      intro i
      rw [hx_val i i]
      have h1 : 0 ≤ (c i : ℤ) * w i 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
      by_cases hit : i = t
      · simp only [hit, ↓reduceIte]
        have h1' : 0 ≤ (c t : ℤ) * w t 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos t 2))
        linarith [hpos t 1]
      · simp only [hit, ↓reduceIte]
        linarith [hpos i 0]
    refine ⟨x, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · change (∑ i : Fin 4, if i = t then (0 : ℕ) else 1) = 3
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
        have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, (if i = t then (0 : ℕ) else 1) =
            ∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase t, (1 : ℕ) :=
          Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
        simp only [↓reduceIte, zero_add, h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ t)]
        simp
      · change (∑ i : Fin 4, if i = t then (1 : ℕ) else 0) = 1
        simp
      · simpa [x] using hc_sum
    · intro i j k hxk
      fin_cases k
      · change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
        by_cases hcj : 1 ≤ c j
        · linarith [hnum_efx i j hcj, (hfav0 i).2]
        · have hcj0 : c j = 0 := by omega
          have hjt : j ≠ t := by intro h; simp [x, h] at hxk
          rw [hx_val i j]
          simp only [hjt, ↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero, sub_self]
          exact hval_nonneg i
      · change typeVal (w i) (x j) - w i 1 ≤ typeVal (w i) (x i)
        have hjt : j = t := by by_contra hne; simp [x, hne] at hxk
        subst j
        by_cases hcj : 1 ≤ c t
        · have hmul : (typeVal (w i) (x t) - w i 1) * σ i ≤ typeVal (w i) (x i) * σ i := by
            rw [sub_mul, hx_scaled i t, hx_scaled i i]
            simp only [↓reduceIte]
            have hcast : ((c t - 1 : ℕ) : ℤ) * D = (c t : ℤ) * D - D := by
              have : ((c t - 1 : ℕ) : ℤ) = (c t : ℤ) - 1 := by omega
              rw [this, sub_mul, one_mul]
            have hw_step := hc_water i t hcj
            simp only [P, ↓reduceIte] at hw_step
            have hs := hsurp i
            dsimp [P] at hs
            linarith
          exact le_of_mul_le_mul_right hmul (hσ_pos i)
        · have hcj0 : c t = 0 := by omega
          rw [hx_val i t]
          simp only [↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero, sub_self]
          exact hval_nonneg i
      · exact hnum_efx i j (by simpa [x] using hxk)
    · intro i j
      by_cases hcj : 1 ≤ c j
      · linarith [hnum_efx i j hcj, le_max_right (w i 1) (w i 2)]
      · have hcj0 : c j = 0 := by omega
        by_cases hjt : j = t
        · subst j
          rw [hx_val i t]
          simp only [↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero]
          linarith [hval_nonneg i, le_max_left (w i 1) (w i 2)]
        · rw [hx_val i j]
          simp only [hjt, ↓reduceIte, hcj0, Nat.cast_zero, zero_mul, add_zero]
          by_cases hit : i = t
          · subst i
            have hmul : w t 0 * σ t ≤ typeVal (w t) (x t) * σ t := by
              rw [hx_scaled t t]
              simp only [↓reduceIte]
              exact ht_catch
            have hle : w t 0 ≤ typeVal (w t) (x t) := le_of_mul_le_mul_right hmul (hσ_pos t)
            linarith [hpos t 2, le_max_right (w t 1) (w t 2)]
          · rw [hx_val i i]
            simp only [hit, ↓reduceIte]
            have h1 : 0 ≤ (c i : ℤ) * w i 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
            linarith [hpos i 2, le_max_right (w i 1) (w i 2)]

/-- **Dual High-Surplus `m₀ = 3` Complete `EFX₀` Existence Theorem (Type-1-Scarce Orientation)**:
For four agents with strict positive valuations, `max_worst ≤ 2`, `m 0 = 3 < |N₀|`, and
`p = min (m 1 / 2) (m 2 / 2)`, if `r₁ = m 1 - 2 * p ≤ 1` and at least one agent satisfies
`w i 0 ≤ ((m 2 - 2 * p : ℕ) : ℤ) * w i 2`, then an unconditional complete `IsTypeCountEFX0 w`
allocation of `m` exists. -/
theorem exists_typeCount_efx0_three_zeros_high_surplus_left
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 3)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hr1_le : m 1 - 2 * min (m 1 / 2) (m 2 / 2) ≤ 1)
    (hsurp_catch : ∃ i : Fin 4, w i 0 ≤ ((m 2 - 2 * min (m 1 / 2) (m 2 / 2) : ℕ) : ℤ) * w i 2) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  have hN₀_card : N₀.card = 4 := by
    have hle : N₀.card ≤ 4 := le_trans (Finset.card_le_univ _) (by simp)
    dsimp only [N₀] at *
    omega
  have hfav0 : ∀ i : Fin 4, w i 1 < w i 0 ∧ w i 2 < w i 0 := by
    intro i
    have hmem : i ∈ N₀ := by
      rw [Finset.eq_univ_of_card N₀ (by simpa using hN₀_card)]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
  have hA_sub : A ⊆ Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i 2 ≤ w i k) := by
    intro i hi
    have h12 : w i 2 < w i 1 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => ?_⟩
    fin_cases k
    · exact le_of_lt (hfav0 i).2
    · exact le_of_lt h12
    · exact le_refl _
  have hB_sub : B ⊆ Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i 1 ≤ w i k) := by
    intro i hi
    have h12 : w i 1 < w i 2 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun k => ?_⟩
    fin_cases k
    · exact le_of_lt (hfav0 i).1
    · exact le_refl _
    · exact le_of_lt h12
  have hA_le2 : A.card ≤ 2 := le_trans (Finset.card_le_card hA_sub) (hmw 2)
  have hB_le2 : B.card ≤ 2 := le_trans (Finset.card_le_card hB_sub) (hmw 1)
  have hAB_cov : (Finset.univ : Finset (Fin 4)) ⊆ A ∪ B := by
    intro i _
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
  have hAB_sum : 4 ≤ A.card + B.card := by
    have h1 : 4 ≤ (A ∪ B).card := by
      have := Finset.card_le_card hAB_cov; simpa using this
    exact le_trans h1 (Finset.card_union_le A B)
  have hcardA : A.card = 2 := by omega
  have hcardB : B.card = 2 := by omega
  let p : ℕ := min (m 1 / 2) (m 2 / 2)
  let r₁ : ℕ := m 1 - 2 * p
  let r₂ : ℕ := m 2 - 2 * p
  have hbase : ∃ y : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then r₁ else r₂) y ∧
      IsTypeCountEFX0 w y ∧
      (∀ i j : Fin 4, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) := by
    have hr1_cases : r₁ = 0 ∨ r₁ = 1 := by dsimp [r₁, p]; omega
    rcases hr1_cases with hr1_0 | hr1_1
    · rw [hr1_0]
      exact exists_three_zeros_r1_zero_high_surplus hpos hfav0 r₂ hsurp_catch
    · rw [hr1_1]
      exact exists_three_zeros_r1_one_high_surplus hpos hstrict hfav0 hcardA r₂ hsurp_catch
  rcases hbase with ⟨y, hy_alloc, hy_efx, hy_catch⟩
  let f : Fin 4 → Fin 3 := fun i => if w i 2 < w i 1 then 1 else 2
  have hfA : ∀ j : Fin 4, f j ∈ ({1, 2} : Set (Fin 3)) := by
    intro j; dsimp [f]; split_ifs <;> simp
  have hfavA : ∀ i : Fin 4, ∀ k ∈ ({1, 2} : Set (Fin 3)), w i k ≤ w i (f i) := by
    intro i k hk
    rcases hk with rfl | rfl
    · dsimp [f]; split_ifs with h
      · exact le_refl _
      · linarith
    · dsimp [f]; split_ifs with h
      · exact le_of_lt h
      · exact le_refl _
  have hwf_eq : ∀ i : Fin 4, w i (f i) = max (w i 1) (w i 2) := by
    intro i; dsimp [f]; split_ifs with h
    · exact (max_eq_left (le_of_lt h)).symm
    · exact (max_eq_right (le_of_not_gt h)).symm
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = f i then p else 0
  have hx_efx : IsTypeCountEFX0 w x :=
    isTypeCountEFX0_add_subfavRound_mul hfA hfavA hy_efx p (fun _ i j => by
      rw [hwf_eq i]; exact hy_catch i j)
  refine ⟨x, ?_, hx_efx⟩
  intro k
  dsimp [x]
  rw [Finset.sum_add_distrib, hy_alloc k]
  have h2p_le1 : 2 * p ≤ m 1 := by dsimp [p]; omega
  have h2p_le2 : 2 * p ≤ m 2 := by dsimp [p]; omega
  fin_cases k
  · have hzero : ∑ i : Fin 4, (if (0 : Fin 3) = f i then p else 0) = 0 :=
      Finset.sum_eq_zero (fun i _ => by
        have hne : (0 : Fin 3) ≠ f i := by dsimp [f]; split_ifs <;> decide
        simp [hne])
    change 3 + ∑ i : Fin 4, (if (0 : Fin 3) = f i then p else 0) = m 0
    rw [hzero, add_zero, hm0]
  · have hsum1 : ∑ i : Fin 4, (if (1 : Fin 3) = f i then p else 0) = A.card * p := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          (if (1 : Fin 3) = f i then p else 0) = (if i ∈ A then p else 0) := by
        intro i _
        by_cases h : w i 2 < w i 1
        · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          simp [f, h, hiA]
        · have hiA : i ∉ A := fun hm => h (Finset.mem_filter.mp hm).2
          simp [f, h, hiA]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul]
    change r₁ + ∑ i : Fin 4, (if (1 : Fin 3) = f i then p else 0) = m 1
    rw [hsum1, hcardA]
    dsimp [r₁]; omega
  · have hsum2 : ∑ i : Fin 4, (if (2 : Fin 3) = f i then p else 0) = B.card * p := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          (if (2 : Fin 3) = f i then p else 0) = (if i ∈ B then p else 0) := by
        intro i _
        have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
        by_cases h : w i 2 < w i 1
        · have hiB : i ∉ B := fun hm => by linarith [(Finset.mem_filter.mp hm).2]
          simp [f, h, hiB]
        · have hlt : w i 1 < w i 2 := lt_of_le_of_ne (le_of_not_gt h) hne
          have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
          simp [f, h, hiB]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul]
    change r₂ + ∑ i : Fin 4, (if (2 : Fin 3) = f i then p else 0) = m 2
    rw [hsum2, hcardB]
    dsimp [r₂]; omega

/-- **Dual High-Surplus `m₀ = 3` Complete `EFX₀` Existence Theorem (Symmetric Form)**:
For four agents with strict positive valuations, `max_worst ≤ 2`, `m 0 = 3 < |N₀|`, and
`p = min (m 1 / 2) (m 2 / 2)`, if either:
- `m 1 ≤ m 2` and `∃ i, w i 0 ≤ ((m 2 - 2 * p : ℕ) : ℤ) * w i 2`, or
- `m 2 ≤ m 1` and `∃ i, w i 0 ≤ ((m 1 - 2 * p : ℕ) : ℤ) * w i 1`,
then an unconditional complete `IsTypeCountEFX0 w` allocation of `m` exists. -/
theorem exists_typeCount_efx0_three_zeros_high_surplus
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 3)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hhigh :
      (m 1 ≤ m 2 ∧ ∃ i : Fin 4, w i 0 ≤ ((m 2 - 2 * min (m 1 / 2) (m 2 / 2) : ℕ) : ℤ) * w i 2) ∨
      (m 2 ≤ m 1 ∧ ∃ i : Fin 4, w i 0 ≤ ((m 1 - 2 * min (m 1 / 2) (m 2 / 2) : ℕ) : ℤ) * w i 1)) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  rcases hhigh with ⟨hle, hcatch⟩ | ⟨hle, hcatch⟩
  · have hr1_le : m 1 - 2 * min (m 1 / 2) (m 2 / 2) ≤ 1 := by omega
    exact exists_typeCount_efx0_three_zeros_high_surplus_left
      hpos hstrict hmw hm0 hm0_lt hr1_le hcatch
  · let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
    have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
    have hsw_inj : Function.Injective sw := fun a b h => by
      have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
    let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
    let m' : Fin 3 → ℕ := fun k => m (sw k)
    have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
    have hstrict' : IsStrictTypeOrder w' := fun i _ _ hne =>
      hstrict i (fun h => hne (hsw_inj h))
    have hmw' : ∀ c : Fin 3,
        (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k)).card ≤ 2 := by
      intro c
      have heq : Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w' i c ≤ w' i k) =
          Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i (sw c) ≤ w i k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w']
        constructor
        · intro h k; simpa [hsw_inv k] using h (sw k)
        · intro h k; exact h (sw k)
      rw [heq]; exact hmw (sw c)
    have hm0' : m' 0 = 3 := hm0
    have hm0_lt' : m' 0 <
        (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card := by
      have heq : Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0) =
          Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0) := by
        ext i; simp [w', sw, and_comm]
      rw [heq]; exact hm0_lt
    have hr1_le' : m' 1 - 2 * min (m' 1 / 2) (m' 2 / 2) ≤ 1 := by
      change m 2 - 2 * min (m 2 / 2) (m 1 / 2) ≤ 1; omega
    have hcatch' : ∃ i : Fin 4,
        w' i 0 ≤ ((m' 2 - 2 * min (m' 1 / 2) (m' 2 / 2) : ℕ) : ℤ) * w' i 2 := by
      change ∃ i : Fin 4, w i 0 ≤ ((m 1 - 2 * min (m 2 / 2) (m 1 / 2) : ℕ) : ℤ) * w i 1
      simpa [min_comm] using hcatch
    rcases exists_typeCount_efx0_three_zeros_high_surplus_left
      hpos' hstrict' hmw' hm0' hm0_lt' hr1_le' hcatch' with ⟨x', hx'_alloc, hx'_efx⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k => x' i (sw k)
    have hx_val : ∀ i j : Fin 4, typeVal (w i) (x j) = typeVal (w' i) (x' j) := by
      intro i j
      rw [typeVal_fin3, typeVal_fin3]
      simp [w', x, sw]; ring
    refine ⟨x, ?_, ?_⟩
    · intro k
      have h := hx'_alloc (sw k)
      simpa [x, m', hsw_inv k] using h
    · intro i j k hxk
      rw [hx_val i j, hx_val i i]
      have h := hx'_efx i j (sw k) hxk
      simpa [w', hsw_inv k] using h

end ThreeZerosHighSurplus

end TruthMines.AdditiveEFX
