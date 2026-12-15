/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.ThreeZerosHighSurplus
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-!
# Unconditional `m₀ = 3` Complete `EFX₀` Existence When `min (m 1) (m 2) ≤ 1`

Combining `ThreeZerosHighSurplus` with a closed-form low-surplus catch-up and balanced distribution
construction, this module proves `exists_typeCount_efx0_three_zeros_min_subfav_le_one`:
for four agents with strict positive valuations, `max_worst ≤ 2`, `m 0 = 3 < |N₀|`, and
`m 1 ≤ 1 ∨ m 2 ≤ 1`, an unconditional complete `IsTypeCountEFX0 w` allocation of `m` exists for
all multiplicities of the remaining good type.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section ThreeZerosScarceSubfav

/-- Unconditional `m 0 = 3`, `m 1 ≤ 1` complete `EFX₀` existence for arbitrary `m 2 : ℕ`. -/
theorem exists_typeCount_efx0_three_zeros_m1_le_one
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 3)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hm1 : m 1 ≤ 1) :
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
  have hAB_cov : (Finset.univ : Finset (Fin 4)) ⊆ A ∪ B := by
    intro i _
    have hne : w i 1 ≠ w i 2 := hstrict i (by decide : (1 : Fin 3) ≠ 2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
  have hcardA : A.card = 2 := by
    have hA_le2 : A.card ≤ 2 := le_trans (Finset.card_le_card hA_sub) (hmw 2)
    have hB_le2 : B.card ≤ 2 := le_trans (Finset.card_le_card hB_sub) (hmw 1)
    have h1 : 4 ≤ (A ∪ B).card := by
      have := Finset.card_le_card hAB_cov; simpa using this
    have h2 : 4 ≤ A.card + B.card := le_trans h1 (Finset.card_union_le A B)
    omega
  by_cases hhigh : ∃ i : Fin 4, w i 0 ≤ (m 2 : ℤ) * w i 2
  · have hp0 : min (m 1 / 2) (m 2 / 2) = 0 := by omega
    exact exists_typeCount_efx0_three_zeros_high_surplus_left hpos hstrict hmw hm0 hm0_lt
      (by omega) (by simpa [hp0] using hhigh)
  · push Not at hhigh
    have hm1_cases : m 1 = 0 ∨ m 1 = 1 := by omega
    rcases hm1_cases with hm1_0 | hm1_1
    · -- Low-Surplus `m = (3, 0, m 2)`: agent `0 ↦ (0, 0, m 2)`, others `↦ (1, 0, 0)`
      let x : Fin 4 → Fin 3 → ℕ := fun i k =>
        if k = 0 then (if i = 0 then 0 else 1)
        else if k = 1 then 0
        else if i = 0 then m 2 else 0
      have hx_val : ∀ i j : Fin 4,
          typeVal (w i) (x j) = if j = 0 then (m 2 : ℤ) * w i 2 else w i 0 := by
        intro i j
        rw [typeVal_fin3]
        by_cases hj : j = 0 <;> simp [x, hj]
      refine ⟨x, ?_, ?_⟩
      · intro k
        fin_cases k
        · change (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℕ) else 1) = m 0
          rw [hm0]; decide
        · change (∑ _i : Fin 4, (0 : ℕ)) = m 1
          simp [hm1_0]
        · change (∑ i : Fin 4, if i = (0 : Fin 4) then m 2 else 0) = m 2
          simp
      · intro i j k hxk
        have hnn : 0 ≤ typeVal (w i) (x i) := by
          rw [hx_val i i]
          by_cases hi : i = 0
          · simp only [hi, ↓reduceIte]
            exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos 0 2))
          · simp only [hi, ↓reduceIte]
            exact le_of_lt (hpos i 0)
        fin_cases k
        · change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
          have hj : j ≠ 0 := by intro h; simp [x, h] at hxk
          rw [hx_val i j]
          simp only [hj, ↓reduceIte, sub_self]
          exact hnn
        · simp [x] at hxk
        · change typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i)
          have hj : j = 0 := by by_contra h; simp [x, h] at hxk
          rw [hx_val i j]
          simp only [hj, ↓reduceIte]
          by_cases hi : i = 0
          · rw [hx_val i i]; simp only [hi, ↓reduceIte]; linarith [hpos 0 2]
          · rw [hx_val i i]; simp only [hi, ↓reduceIte]; linarith [hhigh i, hpos i 2]
    · -- Low-Surplus `m = (3, 1, m 2)`
      by_cases hdirect : m 2 = 0 ∨ ∀ i ∈ A, w i 1 + ((m 2 - 1 : ℕ) : ℤ) * w i 2 ≤ w i 0
      · -- Direct: agent `0 ↦ (0, 1, m 2)`, others `↦ (1, 0, 0)`
        let x : Fin 4 → Fin 3 → ℕ := fun i k =>
          if k = 0 then (if i = 0 then 0 else 1)
          else if k = 1 then (if i = 0 then 1 else 0)
          else if i = 0 then m 2 else 0
        have hx_val : ∀ i j : Fin 4,
            typeVal (w i) (x j) = if j = 0 then w i 1 + (m 2 : ℤ) * w i 2 else w i 0 := by
          intro i j
          rw [typeVal_fin3]
          by_cases hj : j = 0 <;> simp [x, hj]
        refine ⟨x, ?_, ?_⟩
        · intro k
          fin_cases k
          · change (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℕ) else 1) = m 0
            rw [hm0]; decide
          · change (∑ i : Fin 4, if i = (0 : Fin 4) then (1 : ℕ) else 0) = m 1
            simp [hm1_1]
          · change (∑ i : Fin 4, if i = (0 : Fin 4) then m 2 else 0) = m 2
            simp
        · intro i j k hxk
          have hnn : 0 ≤ typeVal (w i) (x i) := by
            rw [hx_val i i]
            by_cases hi : i = 0
            · simp only [hi, ↓reduceIte]
              have h1 : 0 ≤ (m 2 : ℤ) * w 0 2 :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos 0 2))
              linarith [hpos 0 1]
            · simp only [hi, ↓reduceIte]
              exact le_of_lt (hpos i 0)
          fin_cases k
          · change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
            have hj : j ≠ 0 := by intro h; simp [x, h] at hxk
            rw [hx_val i j]; simp only [hj, ↓reduceIte, sub_self]; exact hnn
          · change typeVal (w i) (x j) - w i 1 ≤ typeVal (w i) (x i)
            have hj : j = 0 := by by_contra h; simp [x, h] at hxk
            rw [hx_val i j]; simp only [hj, ↓reduceIte]
            by_cases hi : i = 0
            · rw [hx_val i i]; simp only [hi, ↓reduceIte]; linarith [hpos 0 1]
            · rw [hx_val i i]; simp only [hi, ↓reduceIte]; linarith [hhigh i]
          · change typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i)
            have hj : j = 0 := by by_contra h; simp [x, h] at hxk
            have hm2_pos : 1 ≤ m 2 := by
              have : 1 ≤ x 0 2 := by simpa [hj] using hxk
              simpa [x] using this
            rw [hx_val i j]; simp only [hj, ↓reduceIte]
            by_cases hi : i = 0
            · rw [hx_val i i]; simp only [hi, ↓reduceIte]; linarith [hpos 0 2]
            · rw [hx_val i i]; simp only [hi, ↓reduceIte]
              rcases hdirect with hm2_0 | hdirA
              · omega
              · have hcast : (m 2 : ℤ) * w i 2 - w i 2 = ((m 2 - 1 : ℕ) : ℤ) * w i 2 := by
                  have : ((m 2 - 1 : ℕ) : ℤ) = (m 2 : ℤ) - 1 := by omega
                  rw [this, sub_mul, one_mul]
                by_cases hiA : i ∈ A
                · have := hdirA i hiA; linarith
                · have hle : w i 1 ≤ w i 2 := by
                    by_contra hlt; push Not at hlt
                    exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                  linarith [hhigh i]
      · -- Catch-up + Balanced Split: `a* ↦ (0, 1, k + q)`, others `↦ (1, 0, q + 1_{i ∈ T})`
        push Not at hdirect
        rcases hdirect with ⟨hm2_ne0, ⟨a₀, ha₀A, ha₀_gt⟩⟩
        have hEx : ∃ k : ℕ, ∃ i ∈ A, w i 0 ≤ w i 1 + (k : ℤ) * w i 2 :=
          ⟨m 2 - 1, a₀, ha₀A, le_of_lt ha₀_gt⟩
        let k : ℕ := Nat.find hEx
        have hk_spec : ∃ i ∈ A, w i 0 ≤ w i 1 + (k : ℤ) * w i 2 := Nat.find_spec hEx
        rcases hk_spec with ⟨astar, hastarA, hastar_catch⟩
        have hk_le : k ≤ m 2 - 1 := Nat.find_min' hEx ⟨a₀, ha₀A, le_of_lt ha₀_gt⟩
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0] at hastar_catch
          simp only [Nat.cast_zero, zero_mul, add_zero] at hastar_catch
          linarith [(hfav0 astar).1]
        have hk_min : ∀ i ∈ A, w i 1 + ((k - 1 : ℕ) : ℤ) * w i 2 < w i 0 := by
          intro i hiA
          have hlt : k - 1 < k := by omega
          have hnot := Nat.find_min hEx hlt
          push Not at hnot
          exact hnot i hiA
        let rem : ℕ := m 2 - k
        let q : ℕ := rem / 4
        let r : ℕ := rem % 4
        have hr_le3 : r ≤ 3 := by dsimp [r]; omega
        have herase_card : ((Finset.univ : Finset (Fin 4)).erase astar).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ astar)]; simp
        rcases Finset.exists_subset_card_eq (by omega : r ≤ ((Finset.univ : Finset (Fin 4)).erase astar).card) with
          ⟨T, hT_sub, hT_card⟩
        have hastar_not_T : astar ∉ T := fun h => (Finset.mem_erase.mp (hT_sub h)).1 rfl
        let x : Fin 4 → Fin 3 → ℕ := fun i g =>
          if g = 0 then (if i = astar then 0 else 1)
          else if g = 1 then (if i = astar then 1 else 0)
          else if i = astar then k + q else q + (if i ∈ T then 1 else 0)
        have hx_val : ∀ i j : Fin 4,
            typeVal (w i) (x j) =
              if j = astar then w i 1 + ((k + q : ℕ) : ℤ) * w i 2
              else w i 0 + ((q + (if j ∈ T then 1 else 0) : ℕ) : ℤ) * w i 2 := by
          intro i j
          rw [typeVal_fin3]
          by_cases hj : j = astar <;> simp [x, hj]
        have hkq_le : k + q ≤ m 2 := by dsimp [q, rem]; omega
        have hq1_le : q + 1 ≤ m 2 := by dsimp [q, rem]; omega
        refine ⟨x, ?_, ?_⟩
        · intro g
          fin_cases g
          · change (∑ i : Fin 4, if i = astar then (0 : ℕ) else 1) = m 0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ astar)]
            have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase astar,
                (if i = astar then (0 : ℕ) else 1) =
                ∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase astar, (1 : ℕ) :=
              Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
            simp only [↓reduceIte, zero_add, h1, Finset.sum_const, herase_card, smul_eq_mul,
              mul_one, hm0]
          · change (∑ i : Fin 4, if i = astar then (1 : ℕ) else 0) = m 1
            simp [hm1_1]
          · change (∑ i : Fin 4, if i = astar then k + q else q + if i ∈ T then 1 else 0) = m 2
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ astar)]
            have h1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase astar,
                (if i = astar then k + q else q + if i ∈ T then 1 else 0) =
                ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase astar, (q + if i ∈ T then 1 else 0) :=
              Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
            simp only [↓reduceIte, h1, Finset.sum_add_distrib, Finset.sum_const, herase_card,
              smul_eq_mul]
            have h2 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase astar,
                (if i ∈ T then (1 : ℕ) else 0) = T.card := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT_sub, Finset.sum_const,
                smul_eq_mul, mul_one]
            rw [h2, hT_card]
            dsimp [q, r, rem]; omega
        · intro i j g hxg
          fin_cases g
          · change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
            have hj : j ≠ astar := by intro h; simp [x, h] at hxg
            rw [hx_val i j]; simp only [hj, ↓reduceIte, add_sub_cancel_left]
            have hcj_le : ((q + if j ∈ T then 1 else 0 : ℕ) : ℤ) ≤ (m 2 : ℤ) := by
              have : q + (if j ∈ T then 1 else 0) ≤ m 2 := by split_ifs <;> omega
              exact_mod_cast this
            have hmul : ((q + if j ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 ≤ (m 2 : ℤ) * w i 2 :=
              mul_le_mul_of_nonneg_right hcj_le (le_of_lt (hpos i 2))
            by_cases hi : i = astar
            · rw [hx_val i i]; simp only [hi, ↓reduceIte]
              have hq_nn : (0 : ℤ) ≤ (q : ℤ) * w astar 2 :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos astar 2))
              have hcast : ((k + q : ℕ) : ℤ) * w astar 2 =
                  (k : ℤ) * w astar 2 + (q : ℤ) * w astar 2 := by push_cast; ring
              have hhigh' := hhigh astar
              rw [hi] at hmul
              linarith
            · rw [hx_val i i]; simp only [hi, ↓reduceIte]
              have hnn : (0 : ℤ) ≤ ((q + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
              linarith [hhigh i]
          · change typeVal (w i) (x j) - w i 1 ≤ typeVal (w i) (x i)
            have hj : j = astar := by by_contra h; simp [x, h] at hxg
            rw [hx_val i j]; simp only [hj, ↓reduceIte, add_sub_cancel_left]
            have hmul : ((k + q : ℕ) : ℤ) * w i 2 ≤ (m 2 : ℤ) * w i 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hkq_le) (le_of_lt (hpos i 2))
            by_cases hi : i = astar
            · rw [hx_val i i]; simp only [hi, ↓reduceIte]; linarith [hpos astar 1]
            · rw [hx_val i i]; simp only [hi, ↓reduceIte]
              have hnn : (0 : ℤ) ≤ ((q + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
              linarith [hhigh i]
          · change typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i)
            by_cases hj : j = astar
            · rw [hx_val i j]; simp only [hj, ↓reduceIte]
              by_cases hi : i = astar
              · rw [hx_val i i]; simp only [hi, ↓reduceIte]; linarith [hpos astar 2]
              · rw [hx_val i i]; simp only [hi, ↓reduceIte]
                have hcast : ((k + q : ℕ) : ℤ) * w i 2 - w i 2 =
                    ((k - 1 : ℕ) : ℤ) * w i 2 + (q : ℤ) * w i 2 := by
                  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
                  push_cast; rw [hk1]; ring
                have hq_le : (q : ℤ) * w i 2 ≤
                    ((q + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right q _)
                    (le_of_lt (hpos i 2))
                by_cases hiA : i ∈ A
                · linarith [hk_min i hiA]
                · have hle : w i 1 ≤ w i 2 := by
                    by_contra hlt; push Not at hlt
                    exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                  have hk_le_m2 : (k : ℤ) * w i 2 ≤ (m 2 : ℤ) * w i 2 :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ m 2))
                      (le_of_lt (hpos i 2))
                  have hkm1 : ((k - 1 : ℕ) : ℤ) * w i 2 + w i 2 = (k : ℤ) * w i 2 := by
                    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
                    rw [hk1]; ring
                  linarith [hhigh i]
            · rw [hx_val i j]; simp only [hj, ↓reduceIte]
              have hcj_le_q : ((q + if j ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 - w i 2 ≤
                  (q : ℤ) * w i 2 := by
                split_ifs
                · push_cast; linarith
                · push_cast; linarith [hpos i 2]
              by_cases hi : i = astar
              · rw [hx_val i i]; simp only [hi, ↓reduceIte]
                have hcast : ((k + q : ℕ) : ℤ) * w astar 2 =
                    (k : ℤ) * w astar 2 + (q : ℤ) * w astar 2 := by push_cast; ring
                rw [hi] at hcj_le_q
                linarith
              · rw [hx_val i i]; simp only [hi, ↓reduceIte]
                have hq_le : (q : ℤ) * w i 2 ≤
                    ((q + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right q _)
                    (le_of_lt (hpos i 2))
                linarith

/-- **Unconditional `m 0 = 3`, `min (m 1) (m 2) ≤ 1` Complete `EFX₀` Existence Theorem**:
For four agents with strict positive valuations, `max_worst ≤ 2`, `m 0 = 3 < |N₀|`, and
`m 1 ≤ 1 ∨ m 2 ≤ 1`, an unconditional complete `IsTypeCountEFX0 w` allocation of `m` exists. -/
theorem exists_typeCount_efx0_three_zeros_min_subfav_le_one
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 3)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card)
    (hmin : m 1 ≤ 1 ∨ m 2 ≤ 1) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  rcases hmin with hm1 | hm2
  · exact exists_typeCount_efx0_three_zeros_m1_le_one hpos hstrict hmw hm0 hm0_lt hm1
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
    have hm0_lt' : m' 0 <
        (Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0)).card := by
      have heq : Finset.univ.filter (fun i : Fin 4 => w' i 1 < w' i 0 ∧ w' i 2 < w' i 0) =
          Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0) := by
        ext i; simp [w', sw, and_comm]
      rw [heq]; exact hm0_lt
    have hm0' : m' 0 = 3 := hm0
    have hm1' : m' 1 ≤ 1 := hm2
    rcases exists_typeCount_efx0_three_zeros_m1_le_one hpos' hstrict' hmw' hm0' hm0_lt' hm1' with
      ⟨x', hx'_alloc, hx'_efx⟩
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

end ThreeZerosScarceSubfav

end TruthMines.AdditiveEFX
