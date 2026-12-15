/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.ThreeTypesReduction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-!
# Boundary Pure-Corner and Top/Right Equitable 1-Type Allocations for `m₀ = 3`

For four agents (`Fin 4`) all ranking good type `0` strictly first (`w i 1 < w i 0 ∧ w i 2 < w i 0`)
with two agents in `A = {i | w i 2 < w i 1}` and two in `B = {i | w i 1 < w i 2}`, this module
formalizes the boundary 1-vs-3 equitable allocations on `(3, M₁, M₂)` (`M₁ ≥ 2, M₂ ≥ 2`) together
with their sub-favorite lifting catch-up bounds:

1. **Pure-Axis Corners (`exists_three_zeros_pure_corner_left`)**:
   When `(M₁ - 1) * w i 1 < w i 0` for all `i` and some `t` satisfies
   `w t 0 + ⌊(M₂ - 1) / 3⌋ * w t 2 ≤ M₁ * w t 1`, assigning `(0, M₁, 0)` to `t` and `(1, 0, d₂ s)`
   (`d₂` equitable of `M₂` on `Finset.univ.erase t`) is `IsTypeCountEFX0 w` and satisfies `hcatch`.
2. **Top-Edge / Right-Edge Cross-Ratio Dichotomy (`exists_three_zeros_top_or_right_edge`)**:
   Whenever both pure-axis corners lie strictly below catch-up while `(M₁, M₂)` catches up (with
   optional `+ max (w i 1) (w i 2)` slack when `useMax = true`), either the minimal catching-up
   Right-Edge point `(0, M₁, c₂)` or the minimal catching-up Top-Edge point `(0, c₁, M₂)` yields a
   complete `IsTypeCountEFX0 w` allocation satisfying `hcatch` (when `useMax = true`); simultaneous
   failure yields an algebraic cross-ratio contradiction between `A` and `B`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section ThreeZerosTopRight

/-- Equitable distribution of `K : ℕ` items across the `3`-agent complement
`Finset.univ.erase t` (`t : Fin 4`), returning `d : Fin 4 → ℕ` with `d t = 0`,
`∑ i, d i = K`, `∀ o ≠ t, K / 3 ≤ d o ∧ d o ≤ K / 3 + 1`, and
`1 ≤ K → ∀ o ≠ t, (d o : ℤ) - 1 ≤ (((K - 1) / 3 : ℕ) : ℤ)`. -/
lemma exists_equitable_erase_fin4 (t : Fin 4) (K : ℕ) :
    ∃ d : Fin 4 → ℕ,
      d t = 0 ∧
      (∑ i : Fin 4, d i = K) ∧
      (∀ o : Fin 4, o ≠ t → K / 3 ≤ d o ∧ d o ≤ K / 3 + 1) ∧
      (1 ≤ K → ∀ o : Fin 4, o ≠ t → (d o : ℤ) - 1 ≤ (((K - 1) / 3 : ℕ) : ℤ)) := by
  let S : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase t
  have hScard : S.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t)]; simp
  let q : ℕ := K / 3
  let r : ℕ := K % 3
  have hr_le : r ≤ S.card := by rw [hScard]; dsimp [r]; omega
  rcases Finset.exists_subset_card_eq hr_le with ⟨T, hT_sub, hT_card⟩
  let d : Fin 4 → ℕ := fun i => if i = t then 0 else q + (if i ∈ T then 1 else 0)
  refine ⟨d, by simp [d], ?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    have h1 : ∑ i ∈ S, d i = ∑ i ∈ S, (q + if i ∈ T then 1 else 0) :=
      Finset.sum_congr rfl (fun i hi => by simp [d, (Finset.mem_erase.mp hi).1])
    simp only [d, ↓reduceIte, zero_add] at h1 ⊢
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, hScard, smul_eq_mul, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hT_sub, Finset.sum_const, hT_card, smul_eq_mul, mul_one]
    dsimp [q, r]; omega
  · intro o ho
    by_cases hT : o ∈ T <;> simp [d, ho, hT, q]
  · intro hK o ho
    by_cases hT : o ∈ T
    · have hr_pos : 1 ≤ r := by
        have : 0 < T.card := Finset.card_pos.mpr ⟨o, hT⟩
        omega
      have hqh : q = (K - 1) / 3 := by dsimp [q, r] at *; omega
      simp only [d, ho, hT, ↓reduceIte]
      omega
    · have hqh : (q : ℤ) - 1 ≤ (((K - 1) / 3 : ℕ) : ℤ) := by dsimp [q]; omega
      simp only [d, ho, hT, ↓reduceIte, add_zero]
      exact hqh

/-- **Pure-Axis Corner `(0, M₁, 0)` Allocation (`exists_three_zeros_pure_corner_left`)**:
If `1 ≤ M₁`, `1 ≤ M₂`, `∀ i, ((M₁ - 1 : ℕ) : ℤ) * w i 1 < w i 0`, and some `t : Fin 4` satisfies
`w t 0 + (((M₂ - 1) / 3 : ℕ) : ℤ) * w t 2 ≤ (M₁ : ℤ) * w t 1`, then assigning `(0, M₁, 0)` to `t`
and `(1, 0, d₂ o)` (`o ≠ t`) produces a complete `IsTypeCountEFX0 w` allocation of `(3, M₁, M₂)`
satisfying the sub-favorite catch-up bound. -/
theorem exists_three_zeros_pure_corner_left
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hfav0 : ∀ i : Fin 4, w i 1 < w i 0 ∧ w i 2 < w i 0)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hstep1 : ∀ i : Fin 4, ((M₁ - 1 : ℕ) : ℤ) * w i 1 < w i 0)
    {t : Fin 4}
    (hcatch_t : w t 0 + (((M₂ - 1) / 3 : ℕ) : ℤ) * w t 2 ≤ (M₁ : ℤ) * w t 1) :
    ∃ y : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then M₁ else M₂) y ∧
      IsTypeCountEFX0 w y ∧
      (∀ i j : Fin 4, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) := by
  rcases exists_equitable_erase_fin4 t M₂ with ⟨d₂, hd₂_t, hd₂_sum, hd₂_bds, hd₂_ceil⟩
  let y : Fin 4 → Fin 3 → ℕ := fun i k =>
    if k = 0 then (if i = t then 0 else 1)
    else if k = 1 then (if i = t then M₁ else 0)
    else d₂ i
  have hy_val : ∀ i j : Fin 4,
      typeVal (w i) (y j) = if j = t then (M₁ : ℤ) * w i 1 else w i 0 + (d₂ j : ℤ) * w i 2 := by
    intro i j
    rw [typeVal_fin3]
    by_cases hjt : j = t <;> simp [y, hjt, hd₂_t]
  have hy_efx : IsTypeCountEFX0 w y := by
    intro i j k hyk
    fin_cases k
    · change typeVal (w i) (y j) - w i 0 ≤ typeVal (w i) (y i)
      have hjt : j ≠ t := by intro h; simp [y, h] at hyk
      rw [hy_val i j]; simp only [hjt, ↓reduceIte, add_sub_cancel_left]
      by_cases hit : i = t
      · subst i
        rw [hy_val t t]; simp only [↓reduceIte]
        have hle1 : (d₂ j : ℤ) - 1 ≤ (((M₂ - 1) / 3 : ℕ) : ℤ) := hd₂_ceil hM₂ j hjt
        have hmul : ((d₂ j : ℤ) - 1) * w t 2 ≤ (((M₂ - 1) / 3 : ℕ) : ℤ) * w t 2 :=
          mul_le_mul_of_nonneg_right hle1 (le_of_lt (hpos t 2))
        rw [sub_mul, one_mul] at hmul
        linarith [(hfav0 t).2]
      · rw [hy_val i i]; simp only [hit, ↓reduceIte]
        have h1 := (hd₂_bds i hit).1
        have h2 := (hd₂_bds j hjt).2
        have hcnt : (d₂ j : ℤ) - 1 ≤ (d₂ i : ℤ) := by omega
        have hmul : ((d₂ j : ℤ) - 1) * w i 2 ≤ (d₂ i : ℤ) * w i 2 :=
          mul_le_mul_of_nonneg_right hcnt (le_of_lt (hpos i 2))
        rw [sub_mul, one_mul] at hmul
        linarith [(hfav0 i).2]
    · change typeVal (w i) (y j) - w i 1 ≤ typeVal (w i) (y i)
      have hjt : j = t := by by_contra h; simp [y, h] at hyk
      rw [hy_val i j]; simp only [hjt, ↓reduceIte]
      by_cases hit : i = t
      · subst i; rw [hy_val t t]; simp only [↓reduceIte]; linarith [hpos t 1]
      · rw [hy_val i i]; simp only [hit, ↓reduceIte]
        have hcast : (M₁ : ℤ) * w i 1 - w i 1 = ((M₁ - 1 : ℕ) : ℤ) * w i 1 := by
          have : ((M₁ - 1 : ℕ) : ℤ) = (M₁ : ℤ) - 1 := by omega
          rw [this, sub_mul, one_mul]
        have hnn : (0 : ℤ) ≤ (d₂ i : ℤ) * w i 2 :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
        linarith [hstep1 i]
    · change typeVal (w i) (y j) - w i 2 ≤ typeVal (w i) (y i)
      have hjt : j ≠ t := by intro h; simp [y, h, hd₂_t] at hyk
      rw [hy_val i j]; simp only [hjt, ↓reduceIte]
      by_cases hit : i = t
      · subst i
        rw [hy_val t t]; simp only [↓reduceIte]
        have hle1 : (d₂ j : ℤ) - 1 ≤ (((M₂ - 1) / 3 : ℕ) : ℤ) := hd₂_ceil hM₂ j hjt
        have hmul : ((d₂ j : ℤ) - 1) * w t 2 ≤ (((M₂ - 1) / 3 : ℕ) : ℤ) * w t 2 :=
          mul_le_mul_of_nonneg_right hle1 (le_of_lt (hpos t 2))
        rw [sub_mul, one_mul] at hmul
        linarith
      · rw [hy_val i i]; simp only [hit, ↓reduceIte]
        have h1 := (hd₂_bds i hit).1
        have h2 := (hd₂_bds j hjt).2
        have hcnt : (d₂ j : ℤ) - 1 ≤ (d₂ i : ℤ) := by omega
        have hmul : ((d₂ j : ℤ) - 1) * w i 2 ≤ (d₂ i : ℤ) * w i 2 :=
          mul_le_mul_of_nonneg_right hcnt (le_of_lt (hpos i 2))
        rw [sub_mul, one_mul] at hmul
        linarith
  refine ⟨y, ?_, hy_efx, ?_⟩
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
    · change (∑ i : Fin 4, if i = t then M₁ else 0) = M₁; simp
    · simpa [y] using hd₂_sum
  · intro i j
    by_cases hjt : j = t
    · subst j
      have h1 : 1 ≤ y t 1 := by simp [y, hM₁]
      linarith [hy_efx i t 1 h1, le_max_left (w i 1) (w i 2)]
    · by_cases hdpos : 1 ≤ d₂ j
      · have h2 : 1 ≤ y j 2 := by simp [y, hdpos]
        linarith [hy_efx i j 2 h2, le_max_right (w i 1) (w i 2)]
      · have hdj0 : d₂ j = 0 := by omega
        rw [hy_val i j]; simp only [hjt, ↓reduceIte, hdj0, Nat.cast_zero, zero_mul, add_zero]
        by_cases hit : i = t
        · subst i
          rw [hy_val t t]; simp only [↓reduceIte]
          have hnn : (0 : ℤ) ≤ (((M₂ - 1) / 3 : ℕ) : ℤ) * w t 2 :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos t 2))
          linarith [hpos t 2, le_max_right (w t 1) (w t 2)]
        · rw [hy_val i i]; simp only [hit, ↓reduceIte]
          have hnn : (0 : ℤ) ≤ (d₂ i : ℤ) * w i 2 :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
          linarith [hpos i 2, le_max_right (w i 1) (w i 2)]

/-- **Right-Edge / Top-Edge Cross-Ratio Dichotomy (`exists_three_zeros_top_or_right_edge`)**:
Suppose `2 ≤ M₁`, `2 ≤ M₂`, all four agents rank `0` strictly first with exactly two agents in
`A = {i | w i 2 < w i 1}`, neither pure-axis corner catches up, and `(M₁, M₂)` catches up with
slack `if useMax then max (w i 1) (w i 2) else 0`. Then an `IsTypeCountEFX0 w` allocation of
`(3, M₁, M₂)` exists (and satisfies the sub-favorite catch-up bound whenever `useMax = true`). -/
theorem exists_three_zeros_top_or_right_edge
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hfav0 : ∀ i : Fin 4, w i 1 < w i 0 ∧ w i 2 < w i 0)
    (hcardA : (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card = 2)
    {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) (hM₂ : 2 ≤ M₂)
    (useMax : Bool)
    (hno_cA : ∀ i : Fin 4, (M₁ : ℤ) * w i 1 < w i 0 + (((M₂ - 1) / 3 : ℕ) : ℤ) * w i 2)
    (hno_cB : ∀ i : Fin 4, (M₂ : ℤ) * w i 2 < w i 0 + (((M₁ - 1) / 3 : ℕ) : ℤ) * w i 1)
    (hcatch_top : ∃ i : Fin 4,
      w i 0 ≤ (M₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2 +
        (if useMax then max (w i 1) (w i 2) else 0)) :
    ∃ y : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then M₁ else M₂) y ∧
      IsTypeCountEFX0 w y ∧
      (useMax = true →
        ∀ i j : Fin 4, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) := by
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
  have hAB_iff : ∀ i : Fin 4, i ∈ B ↔ i ∉ A := by
    intro i
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h1 h2; linarith
    · intro h2; exact lt_of_le_of_ne (le_of_not_gt h2) hne
  have hB_card : B.card = 2 := by
    have hpart : B = Finset.univ \ A := by
      ext i; simp [hAB_iff i]
    rw [hpart, Finset.card_sdiff_of_subset (Finset.subset_univ A)]
    have : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
    dsimp [A] at *; omega
  let Bmax : Fin 4 → ℤ := fun i => if useMax then max (w i 1) (w i 2) else 0
  have hBmax_nn : ∀ i : Fin 4, 0 ≤ Bmax i := by
    intro i; dsimp [Bmax]; split_ifs
    · exact le_trans (le_of_lt (hpos i 2)) (le_max_right _ _)
    · exact le_refl _
  let catchR : ℕ → Fin 4 → Prop := fun c₂ i =>
    if c₂ < M₂ then
      w i 0 + (((M₂ - c₂ - 1) / 3 : ℕ) : ℤ) * w i 2 ≤ (M₁ : ℤ) * w i 1 + (c₂ : ℤ) * w i 2
    else
      w i 0 ≤ (M₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2 + Bmax i
  have hexR : ∃ c₂ : ℕ, c₂ ≤ M₂ ∧ ∃ i : Fin 4, catchR c₂ i := by
    rcases hcatch_top with ⟨i₀, hi₀⟩
    refine ⟨M₂, le_refl _, i₀, ?_⟩
    dsimp only [catchR]; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hi₀
  let c₂ : ℕ := Nat.find hexR
  have hc₂_spec : c₂ ≤ M₂ ∧ ∃ i : Fin 4, catchR c₂ i := Nat.find_spec hexR
  have hc₂_le : c₂ ≤ M₂ := hc₂_spec.1
  have hc₂_pos : 1 ≤ c₂ := by
    by_contra h0
    have hc0 : c₂ = 0 := by omega
    rcases hc₂_spec.2 with ⟨i₀, hi₀⟩
    rw [hc0] at hi₀
    have hlt0 : 0 < M₂ := by omega
    dsimp only [catchR] at hi₀
    simp only [hlt0, ↓reduceIte, Nat.sub_zero] at hi₀
    have hz : ((0 : ℕ) : ℤ) * w i₀ 2 = 0 := by simp
    linarith [hno_cA i₀]
  let q₂ : ℕ := (M₂ - c₂) / 3
  have hminR : ∀ i : Fin 4, (M₁ : ℤ) * w i 1 + ((c₂ : ℤ) - 1 - (q₂ : ℤ)) * w i 2 < w i 0 := by
    intro i
    by_cases hc1 : c₂ = 1
    · have hq : (q₂ : ℤ) = (((M₂ - 1) / 3 : ℕ) : ℤ) := by dsimp [q₂]; rw [hc1]
      have hc_cast : (c₂ : ℤ) = 1 := by exact_mod_cast hc1
      rw [hc_cast, hq]
      linarith [hno_cA i]
    · have hlt_find : c₂ - 1 < c₂ := by omega
      have hnot := Nat.find_min hexR hlt_find
      have hle' : c₂ - 1 ≤ M₂ := by omega
      have hltM : c₂ - 1 < M₂ := by omega
      have hnc : ¬ catchR (c₂ - 1) i := fun hc => hnot ⟨hle', i, hc⟩
      dsimp only [catchR] at hnc
      simp only [hltM, ↓reduceIte, not_le] at hnc
      have hsub : M₂ - (c₂ - 1) - 1 = M₂ - c₂ := by omega
      have hq : (((M₂ - (c₂ - 1) - 1) / 3 : ℕ) : ℤ) = (q₂ : ℤ) := by dsimp [q₂]; rw [hsub]
      have hcast : ((c₂ - 1 : ℕ) : ℤ) = (c₂ : ℤ) - 1 := by omega
      rw [hq, hcast] at hnc
      linarith
  have htryR : ∀ t : Fin 4, catchR c₂ t →
      (∀ o ∈ B, o ≠ t → ((M₁ - 1 : ℕ) : ℤ) * w o 1 + ((c₂ : ℤ) - (q₂ : ℤ)) * w o 2 ≤ w o 0) →
      ∃ y : Fin 4 → Fin 3 → ℕ,
        IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then M₁ else M₂) y ∧
        IsTypeCountEFX0 w y ∧
        (useMax = true →
          ∀ i j : Fin 4, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) := by
    intro t ht_catch hB_ok
    rcases exists_equitable_erase_fin4 t (M₂ - c₂) with ⟨d₂, hd₂_t, hd₂_sum, hd₂_bds, hd₂_ceil⟩
    let y : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k = 0 then (if i = t then 0 else 1)
      else if k = 1 then (if i = t then M₁ else 0)
      else if i = t then c₂ else d₂ i
    have hy_val : ∀ i j : Fin 4,
        typeVal (w i) (y j) =
          if j = t then (M₁ : ℤ) * w i 1 + (c₂ : ℤ) * w i 2
          else w i 0 + (d₂ j : ℤ) * w i 2 := by
      intro i j; rw [typeVal_fin3]; by_cases hjt : j = t <;> simp [y, hjt]
    have hy_efx : IsTypeCountEFX0 w y := by
      intro i j k hyk
      fin_cases k
      · change typeVal (w i) (y j) - w i 0 ≤ typeVal (w i) (y i)
        have hjt : j ≠ t := by intro h; simp [y, h] at hyk
        rw [hy_val i j]; simp only [hjt, ↓reduceIte, add_sub_cancel_left]
        by_cases hit : i = t
        · subst i
          rw [hy_val t t]; simp only [↓reduceIte]
          by_cases hcM : c₂ < M₂
          · have hK : 1 ≤ M₂ - c₂ := by omega
            have hle1 : (d₂ j : ℤ) - 1 ≤ (((M₂ - c₂ - 1) / 3 : ℕ) : ℤ) := hd₂_ceil hK j hjt
            have hmul := mul_le_mul_of_nonneg_right hle1 (le_of_lt (hpos t 2))
            rw [sub_mul, one_mul] at hmul
            have htc := ht_catch
            dsimp only [catchR] at htc; simp only [hcM, ↓reduceIte] at htc
            linarith [(hfav0 t).2, hpos t 1]
          · have hd0 : d₂ j = 0 := by
              have hsum0 : ∑ l : Fin 4, d₂ l = 0 := by omega
              have hle := Finset.single_le_sum (f := d₂) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              omega
            rw [hd0]; simp only [Nat.cast_zero, zero_mul]
            exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos t 1)))
              (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos t 2)))
        · rw [hy_val i i]; simp only [hit, ↓reduceIte]
          have h1 := (hd₂_bds i hit).1
          have h2 := (hd₂_bds j hjt).2
          have hcnt : (d₂ j : ℤ) - 1 ≤ (d₂ i : ℤ) := by dsimp [q₂] at *; omega
          have hmul := mul_le_mul_of_nonneg_right hcnt (le_of_lt (hpos i 2))
          rw [sub_mul, one_mul] at hmul
          linarith [(hfav0 i).2]
      · change typeVal (w i) (y j) - w i 1 ≤ typeVal (w i) (y i)
        have hjt : j = t := by by_contra h; simp [y, h] at hyk
        rw [hy_val i j]; simp only [hjt, ↓reduceIte]
        by_cases hit : i = t
        · subst i; rw [hy_val t t]; simp only [↓reduceIte]; linarith [hpos t 1]
        · rw [hy_val i i]; simp only [hit, ↓reduceIte]
          have hdi_ge : (q₂ : ℤ) * w i 2 ≤ (d₂ i : ℤ) * w i 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (hd₂_bds i hit).1) (le_of_lt (hpos i 2))
          have hcast1 : (M₁ : ℤ) * w i 1 - w i 1 = ((M₁ - 1 : ℕ) : ℤ) * w i 1 := by
            have : ((M₁ - 1 : ℕ) : ℤ) = (M₁ : ℤ) - 1 := by omega
            rw [this, sub_mul, one_mul]
          by_cases hiA : i ∈ A
          · have hw12 : w i 2 < w i 1 := (Finset.mem_filter.mp hiA).2
            linarith [hminR i]
          · have hiB : i ∈ B := (hAB_iff i).mpr hiA
            linarith [hB_ok i hiB hit]
      · change typeVal (w i) (y j) - w i 2 ≤ typeVal (w i) (y i)
        by_cases hjt : j = t
        · rw [hy_val i j]; simp only [hjt, ↓reduceIte]
          by_cases hit : i = t
          · subst i; rw [hy_val t t]; simp only [↓reduceIte]; linarith [hpos t 2]
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]
            have hdi_ge : (q₂ : ℤ) * w i 2 ≤ (d₂ i : ℤ) * w i 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (hd₂_bds i hit).1) (le_of_lt (hpos i 2))
            linarith [hminR i]
        · have hdpos : 1 ≤ d₂ j := by simpa [y, hjt] using hyk
          have hK : 1 ≤ M₂ - c₂ := by
            have hle := Finset.single_le_sum (f := d₂) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          have hcM : c₂ < M₂ := by omega
          rw [hy_val i j]; simp only [hjt, ↓reduceIte]
          by_cases hit : i = t
          · subst i
            rw [hy_val t t]; simp only [↓reduceIte]
            have hle1 : (d₂ j : ℤ) - 1 ≤ (((M₂ - c₂ - 1) / 3 : ℕ) : ℤ) := hd₂_ceil hK j hjt
            have hmul := mul_le_mul_of_nonneg_right hle1 (le_of_lt (hpos t 2))
            rw [sub_mul, one_mul] at hmul
            have htc := ht_catch
            dsimp only [catchR] at htc; simp only [hcM, ↓reduceIte] at htc
            linarith
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]
            have h1 := (hd₂_bds i hit).1
            have h2 := (hd₂_bds j hjt).2
            have hcnt : (d₂ j : ℤ) - 1 ≤ (d₂ i : ℤ) := by dsimp [q₂] at *; omega
            have hmul := mul_le_mul_of_nonneg_right hcnt (le_of_lt (hpos i 2))
            rw [sub_mul, one_mul] at hmul
            linarith
    refine ⟨y, ?_, hy_efx, ?_⟩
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
      · change (∑ i : Fin 4, if i = t then M₁ else 0) = M₁; simp
      · change (∑ i : Fin 4, if i = t then c₂ else d₂ i) = M₂
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
        have hsum_er : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, d₂ i = M₂ - c₂ := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) d₂ (Finset.mem_univ t)
          omega
        have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, (if i = t then c₂ else d₂ i) =
            ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, d₂ i :=
          Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
        simp only [↓reduceIte, h1, hsum_er]; omega
    · intro huse i j
      by_cases hjt : j = t
      · subst j
        have h1 : 1 ≤ y t 1 := by simp [y]; omega
        linarith [hy_efx i t 1 h1, le_max_left (w i 1) (w i 2)]
      · by_cases hdpos : 1 ≤ d₂ j
        · have h2 : 1 ≤ y j 2 := by simp [y, hjt, hdpos]
          linarith [hy_efx i j 2 h2, le_max_right (w i 1) (w i 2)]
        · have hdj0 : d₂ j = 0 := by omega
          rw [hy_val i j]; simp only [hjt, ↓reduceIte, hdj0, Nat.cast_zero, zero_mul, add_zero]
          by_cases hit : i = t
          · subst i
            rw [hy_val t t]; simp only [↓reduceIte]
            have htc := ht_catch
            dsimp only [catchR, Bmax] at htc
            rw [huse] at htc
            by_cases hcM : c₂ < M₂
            · simp only [hcM, ↓reduceIte] at htc
              have hnn : (0 : ℤ) ≤ (((M₂ - c₂ - 1) / 3 : ℕ) : ℤ) * w t 2 :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos t 2))
              linarith [hpos t 2, le_max_right (w t 1) (w t 2)]
            · simp only [hcM, ↓reduceIte] at htc
              have hcEq : (c₂ : ℤ) = (M₂ : ℤ) := by exact_mod_cast (by omega : c₂ = M₂)
              rw [hcEq]; linarith
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]
            have hnn : (0 : ℤ) ≤ (d₂ i : ℤ) * w i 2 :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
            linarith [hpos i 2, le_max_right (w i 1) (w i 2)]
  by_cases hR_good : ∃ t : Fin 4, catchR c₂ t ∧
      ∀ o ∈ B, o ≠ t → ((M₁ - 1 : ℕ) : ℤ) * w o 1 + ((c₂ : ℤ) - (q₂ : ℤ)) * w o 2 ≤ w o 0
  · rcases hR_good with ⟨t, ht1, ht2⟩
    exact htryR t ht1 ht2
  · push Not at hR_good
    have hB_imp_catchR : ∀ b ∈ B,
        w b 0 < ((M₁ - 1 : ℕ) : ℤ) * w b 1 + ((c₂ : ℤ) - (q₂ : ℤ)) * w b 2 → catchR c₂ b := by
      intro b _ hgt
      have hcast1 : ((M₁ - 1 : ℕ) : ℤ) * w b 1 + w b 1 = (M₁ : ℤ) * w b 1 := by
        have : ((M₁ - 1 : ℕ) : ℤ) = (M₁ : ℤ) - 1 := by omega
        rw [this]; ring
      dsimp only [catchR]
      by_cases hcM : c₂ < M₂
      · simp only [hcM, ↓reduceIte]
        have hle_q : (((M₂ - c₂ - 1) / 3 : ℕ) : ℤ) ≤ (q₂ : ℤ) := by dsimp [q₂]; omega
        have hmul := mul_le_mul_of_nonneg_right hle_q (le_of_lt (hpos b 2))
        linarith [hpos b 1]
      · simp only [hcM, ↓reduceIte]
        have hcEq : (c₂ : ℤ) = (M₂ : ℤ) := by exact_mod_cast (by omega : c₂ = M₂)
        have hq0 : (q₂ : ℤ) = 0 := by exact_mod_cast (by dsimp [q₂]; omega : q₂ = 0)
        rw [hcEq, hq0] at hgt
        linarith [hpos b 1, hBmax_nn b]
    have hallB : ∀ b ∈ B,
        w b 0 < ((M₁ - 1 : ℕ) : ℤ) * w b 1 + ((c₂ : ℤ) - (q₂ : ℤ)) * w b 2 := by
      rcases hc₂_spec.2 with ⟨t₀, ht₀⟩
      rcases hR_good t₀ ht₀ with ⟨b₁, hb₁B, _, hb₁_gt⟩
      have hb₁_catch : catchR c₂ b₁ := hB_imp_catchR b₁ hb₁B hb₁_gt
      rcases hR_good b₁ hb₁_catch with ⟨b₂, hb₂B, hb₂_ne, hb₂_gt⟩
      intro b hbB
      by_cases hb1 : b = b₁
      · subst b; exact hb₁_gt
      · by_cases hb2 : b = b₂
        · subst b; exact hb₂_gt
        · exfalso
          have hsub : ({b₁, b₂, b} : Finset (Fin 4)) ⊆ B := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard3 : ({b₁, b₂, b} : Finset (Fin 4)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hb₂_ne.symm, Ne.symm hb1]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hb2]), Finset.card_singleton]
          have := Finset.card_le_card hsub
          omega
    let catchT : ℕ → Fin 4 → Prop := fun c₁ i =>
      if c₁ < M₁ then
        w i 0 + (((M₁ - c₁ - 1) / 3 : ℕ) : ℤ) * w i 1 ≤ (c₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2
      else
        w i 0 ≤ (M₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2 + Bmax i
    have hexT : ∃ c₁ : ℕ, c₁ ≤ M₁ ∧ ∃ i : Fin 4, catchT c₁ i := by
      rcases hcatch_top with ⟨i₀, hi₀⟩
      refine ⟨M₁, le_refl _, i₀, ?_⟩
      dsimp only [catchT]; simp only [Nat.lt_irrefl, ↓reduceIte]; exact hi₀
    let c₁ : ℕ := Nat.find hexT
    have hc₁_spec : c₁ ≤ M₁ ∧ ∃ i : Fin 4, catchT c₁ i := Nat.find_spec hexT
    have hc₁_le : c₁ ≤ M₁ := hc₁_spec.1
    have hc₁_pos : 1 ≤ c₁ := by
      by_contra h0
      have hc0 : c₁ = 0 := by omega
      rcases hc₁_spec.2 with ⟨i₀, hi₀⟩
      rw [hc0] at hi₀
      have hlt0 : 0 < M₁ := by omega
      dsimp only [catchT] at hi₀
      simp only [hlt0, ↓reduceIte, Nat.sub_zero] at hi₀
      have hz : ((0 : ℕ) : ℤ) * w i₀ 1 = 0 := by simp
      linarith [hno_cB i₀]
    let q₁ : ℕ := (M₁ - c₁) / 3
    have hminT : ∀ i : Fin 4, ((c₁ : ℤ) - 1 - (q₁ : ℤ)) * w i 1 + (M₂ : ℤ) * w i 2 < w i 0 := by
      intro i
      by_cases hc1 : c₁ = 1
      · have hq : (q₁ : ℤ) = (((M₁ - 1) / 3 : ℕ) : ℤ) := by dsimp [q₁]; rw [hc1]
        have hc_cast : (c₁ : ℤ) = 1 := by exact_mod_cast hc1
        rw [hc_cast, hq]
        linarith [hno_cB i]
      · have hlt_find : c₁ - 1 < c₁ := by omega
        have hnot := Nat.find_min hexT hlt_find
        have hle' : c₁ - 1 ≤ M₁ := by omega
        have hltM : c₁ - 1 < M₁ := by omega
        have hnc : ¬ catchT (c₁ - 1) i := fun hc => hnot ⟨hle', i, hc⟩
        dsimp only [catchT] at hnc
        simp only [hltM, ↓reduceIte, not_le] at hnc
        have hsub : M₁ - (c₁ - 1) - 1 = M₁ - c₁ := by omega
        have hq : (((M₁ - (c₁ - 1) - 1) / 3 : ℕ) : ℤ) = (q₁ : ℤ) := by dsimp [q₁]; rw [hsub]
        have hcast : ((c₁ - 1 : ℕ) : ℤ) = (c₁ : ℤ) - 1 := by omega
        rw [hq, hcast] at hnc
        linarith
    have hT_good : ∃ t : Fin 4, catchT c₁ t ∧
        ∀ o ∈ A, o ≠ t → ((c₁ : ℤ) - (q₁ : ℤ)) * w o 1 + ((M₂ - 1 : ℕ) : ℤ) * w o 2 ≤ w o 0 := by
      by_contra hbad
      push Not at hbad
      rcases hc₁_spec.2 with ⟨t₁, ht₁⟩
      rcases hbad t₁ ht₁ with ⟨a₀, ha₀A, _, ha₀_gt⟩
      rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨b₀, hb₀B⟩
      have hb₀_R := hallB b₀ hb₀B
      have hb₀_T := hminT b₀
      have ha₀_R := hminR a₀
      have hw_b12 : w b₀ 1 < w b₀ 2 := (Finset.mem_filter.mp hb₀B).2
      have hw_a21 : w a₀ 2 < w a₀ 1 := (Finset.mem_filter.mp ha₀A).2
      let U₁ : ℤ := (M₁ : ℤ) - 1
      let V₂ : ℤ := (c₂ : ℤ) - (q₂ : ℤ)
      let V₁ : ℤ := (c₁ : ℤ) - (q₁ : ℤ)
      let U₂ : ℤ := (M₂ : ℤ) - 1
      have hU₁_cast : ((M₁ - 1 : ℕ) : ℤ) = U₁ := by dsimp [U₁]; omega
      have hU₂_cast : ((M₂ - 1 : ℕ) : ℤ) = U₂ := by dsimp [U₂]; omega
      rw [hU₁_cast] at hb₀_R
      rw [hU₂_cast] at ha₀_gt
      have hV₂_le : V₂ - U₂ - 1 ≤ 0 := by dsimp [V₂, U₂]; omega
      have hV₁_le : V₁ - U₁ - 1 ≤ 0 := by dsimp [V₁, U₁]; omega
      have hmul_b : (V₂ - U₂ - 1) * w b₀ 2 ≤ (V₂ - U₂ - 1) * w b₀ 1 :=
        mul_le_mul_of_nonpos_left (le_of_lt hw_b12) hV₂_le
      have hpos_diff : 0 < (U₁ - V₁ + V₂ - U₂) * w b₀ 1 := by
        dsimp [U₁, V₂, V₁, U₂] at *; linarith
      have hgt0 : 0 < U₁ - V₁ + V₂ - U₂ :=
        pos_of_mul_pos_left hpos_diff (le_of_lt (hpos b₀ 1))
      have hmul_a : (V₁ - U₁ - 1) * w a₀ 1 ≤ (V₁ - U₁ - 1) * w a₀ 2 :=
        mul_le_mul_of_nonpos_left (le_of_lt hw_a21) hV₁_le
      have hneg_diff : 0 < -(U₁ - V₁ + V₂ - U₂) * w a₀ 2 := by
        dsimp [U₁, V₂, V₁, U₂] at *; linarith
      have hlt0 : 0 < -(U₁ - V₁ + V₂ - U₂) :=
        pos_of_mul_pos_left hneg_diff (le_of_lt (hpos a₀ 2))
      omega
    rcases hT_good with ⟨t, ht_catch, hA_ok⟩
    rcases exists_equitable_erase_fin4 t (M₁ - c₁) with ⟨d₁, hd₁_t, hd₁_sum, hd₁_bds, hd₁_ceil⟩
    let y : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k = 0 then (if i = t then 0 else 1)
      else if k = 1 then (if i = t then c₁ else d₁ i)
      else if i = t then M₂ else 0
    have hy_val : ∀ i j : Fin 4,
        typeVal (w i) (y j) =
          if j = t then (c₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2
          else w i 0 + (d₁ j : ℤ) * w i 1 := by
      intro i j; rw [typeVal_fin3]; by_cases hjt : j = t <;> simp [y, hjt]
    have hy_efx : IsTypeCountEFX0 w y := by
      intro i j k hyk
      fin_cases k
      · change typeVal (w i) (y j) - w i 0 ≤ typeVal (w i) (y i)
        have hjt : j ≠ t := by intro h; simp [y, h] at hyk
        rw [hy_val i j]; simp only [hjt, ↓reduceIte, add_sub_cancel_left]
        by_cases hit : i = t
        · subst i
          rw [hy_val t t]; simp only [↓reduceIte]
          by_cases hcM : c₁ < M₁
          · have hK : 1 ≤ M₁ - c₁ := by omega
            have hle1 : (d₁ j : ℤ) - 1 ≤ (((M₁ - c₁ - 1) / 3 : ℕ) : ℤ) := hd₁_ceil hK j hjt
            have hmul := mul_le_mul_of_nonneg_right hle1 (le_of_lt (hpos t 1))
            rw [sub_mul, one_mul] at hmul
            have htc := ht_catch
            dsimp only [catchT] at htc; simp only [hcM, ↓reduceIte] at htc
            linarith [(hfav0 t).1, hpos t 2]
          · have hd0 : d₁ j = 0 := by
              have hsum0 : ∑ l : Fin 4, d₁ l = 0 := by omega
              have hle := Finset.single_le_sum (f := d₁) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              omega
            rw [hd0]; simp only [Nat.cast_zero, zero_mul]
            exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos t 1)))
              (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos t 2)))
        · rw [hy_val i i]; simp only [hit, ↓reduceIte]
          have h1 := (hd₁_bds i hit).1
          have h2 := (hd₁_bds j hjt).2
          have hcnt : (d₁ j : ℤ) - 1 ≤ (d₁ i : ℤ) := by dsimp [q₁] at *; omega
          have hmul := mul_le_mul_of_nonneg_right hcnt (le_of_lt (hpos i 1))
          rw [sub_mul, one_mul] at hmul
          linarith [(hfav0 i).1]
      · change typeVal (w i) (y j) - w i 1 ≤ typeVal (w i) (y i)
        by_cases hjt : j = t
        · rw [hy_val i j]; simp only [hjt, ↓reduceIte]
          by_cases hit : i = t
          · subst i; rw [hy_val t t]; simp only [↓reduceIte]; linarith [hpos t 1]
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]
            have hdi_ge : (q₁ : ℤ) * w i 1 ≤ (d₁ i : ℤ) * w i 1 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (hd₁_bds i hit).1) (le_of_lt (hpos i 1))
            linarith [hminT i]
        · have hdpos : 1 ≤ d₁ j := by simpa [y, hjt] using hyk
          have hK : 1 ≤ M₁ - c₁ := by
            have hle := Finset.single_le_sum (f := d₁) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          have hcM : c₁ < M₁ := by omega
          rw [hy_val i j]; simp only [hjt, ↓reduceIte]
          by_cases hit : i = t
          · subst i
            rw [hy_val t t]; simp only [↓reduceIte]
            have hle1 : (d₁ j : ℤ) - 1 ≤ (((M₁ - c₁ - 1) / 3 : ℕ) : ℤ) := hd₁_ceil hK j hjt
            have hmul := mul_le_mul_of_nonneg_right hle1 (le_of_lt (hpos t 1))
            rw [sub_mul, one_mul] at hmul
            have htc := ht_catch
            dsimp only [catchT] at htc; simp only [hcM, ↓reduceIte] at htc
            linarith
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]
            have h1 := (hd₁_bds i hit).1
            have h2 := (hd₁_bds j hjt).2
            have hcnt : (d₁ j : ℤ) - 1 ≤ (d₁ i : ℤ) := by dsimp [q₁] at *; omega
            have hmul := mul_le_mul_of_nonneg_right hcnt (le_of_lt (hpos i 1))
            rw [sub_mul, one_mul] at hmul
            linarith
      · change typeVal (w i) (y j) - w i 2 ≤ typeVal (w i) (y i)
        have hjt : j = t := by by_contra h; simp [y, h] at hyk
        rw [hy_val i j]; simp only [hjt, ↓reduceIte]
        by_cases hit : i = t
        · subst i; rw [hy_val t t]; simp only [↓reduceIte]; linarith [hpos t 2]
        · rw [hy_val i i]; simp only [hit, ↓reduceIte]
          have hdi_ge : (q₁ : ℤ) * w i 1 ≤ (d₁ i : ℤ) * w i 1 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (hd₁_bds i hit).1) (le_of_lt (hpos i 1))
          have hcast2 : (M₂ : ℤ) * w i 2 - w i 2 = ((M₂ - 1 : ℕ) : ℤ) * w i 2 := by
            have : ((M₂ - 1 : ℕ) : ℤ) = (M₂ : ℤ) - 1 := by omega
            rw [this, sub_mul, one_mul]
          by_cases hiA : i ∈ A
          · linarith [hA_ok i hiA hit]
          · have hiB : i ∈ B := (hAB_iff i).mpr hiA
            have hw21 : w i 1 < w i 2 := (Finset.mem_filter.mp hiB).2
            linarith [hminT i]
    refine ⟨y, ?_, hy_efx, ?_⟩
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
      · change (∑ i : Fin 4, if i = t then c₁ else d₁ i) = M₁
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
        have hsum_er : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, d₁ i = M₁ - c₁ := by
          have := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) d₁ (Finset.mem_univ t)
          omega
        have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, (if i = t then c₁ else d₁ i) =
            ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, d₁ i :=
          Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
        simp only [↓reduceIte, h1, hsum_er]; omega
      · change (∑ i : Fin 4, if i = t then M₂ else 0) = M₂; simp
    · intro huse i j
      by_cases hjt : j = t
      · subst j
        have h2 : 1 ≤ y t 2 := by simp [y]; omega
        linarith [hy_efx i t 2 h2, le_max_right (w i 1) (w i 2)]
      · by_cases hdpos : 1 ≤ d₁ j
        · have h1 : 1 ≤ y j 1 := by simp [y, hjt, hdpos]
          linarith [hy_efx i j 1 h1, le_max_left (w i 1) (w i 2)]
        · have hdj0 : d₁ j = 0 := by omega
          rw [hy_val i j]; simp only [hjt, ↓reduceIte, hdj0, Nat.cast_zero, zero_mul, add_zero]
          by_cases hit : i = t
          · subst i
            rw [hy_val t t]; simp only [↓reduceIte]
            have htc := ht_catch
            dsimp only [catchT, Bmax] at htc
            rw [huse] at htc
            by_cases hcM : c₁ < M₁
            · simp only [hcM, ↓reduceIte] at htc
              have hnn : (0 : ℤ) ≤ (((M₁ - c₁ - 1) / 3 : ℕ) : ℤ) * w t 1 :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos t 1))
              linarith [hpos t 1, le_max_left (w t 1) (w t 2)]
            · simp only [hcM, ↓reduceIte] at htc
              have hcEq : (c₁ : ℤ) = (M₁ : ℤ) := by exact_mod_cast (by omega : c₁ = M₁)
              rw [hcEq]; linarith
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]
            have hnn : (0 : ℤ) ≤ (d₁ i : ℤ) * w i 1 :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 1))
            linarith [hpos i 1, le_max_left (w i 1) (w i 2)]

end ThreeZerosTopRight

end TruthMines.AdditiveEFX
