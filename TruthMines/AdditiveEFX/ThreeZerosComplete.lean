/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.ThreeZerosScarceSubfav
public import TruthMines.AdditiveEFX.ThreeZerosTopRight

/-!
# Unconditional Complete `EFX₀` Existence for Four Agents and Three Types at `m₀ = 3`

Combining:
- `ThreeZerosScarceSubfav` (`min (m 1) (m 2) ≤ 1`),
- `ThreeZerosHighSurplus` (Dual Walrasian water-filling when the post-peeling surplus catches up),
- `ThreeZerosTopRight` (pure-axis corner and Right/Top-Edge cross-ratio dichotomy at the maximal
  catching-up sub-favorite peeling depth `q ≤ min (m 1 / 2) (m 2 / 2)`), and
- `SubFavoriteLifting` (`isTypeCountEFX0_add_subfavRound_mul`),

this module proves `exists_typeCount_efx0_three_zeros`: **unconditional complete `IsTypeCountEFX0`
existence for four agents (`Fin 4`) and three good types (`Fin 3`) across all multiplicity pairs
`(m 1, m 2) ∈ ℕ²` whenever `m 0 = 3 < |N₀|` and `max_worst ≤ 2`**.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section ThreeZerosComplete

/-- Low-surplus base solver at `q = p` (`M₁ ≤ 1`, `∀ i, (M₂ : ℤ) * w i 2 < w i 0`) when some agent
satisfies the sub-favorite catch-up bound `w i 0 ≤ M₁ * w i 1 + M₂ * w i 2 + max (w i 1) (w i 2)`,
returning an `IsTypeCountEFX0` allocation of `(3, M₁, M₂)` together with `hcatch`. -/
private theorem exists_three_zeros_m1_le_one_low_surplus_with_catch
    {w : Fin 4 → Fin 3 → ℤ}
    (hpos : IsPosTypeProfile w)
    (hfav0 : ∀ i : Fin 4, w i 1 < w i 0 ∧ w i 2 < w i 0)
    {M₁ M₂ : ℕ} (hM₁ : M₁ ≤ 1)
    (hlow : ∀ i : Fin 4, (M₂ : ℤ) * w i 2 < w i 0)
    (hcatch_ex : ∃ i : Fin 4,
      w i 0 ≤ (M₁ : ℤ) * w i 1 + (M₂ : ℤ) * w i 2 + max (w i 1) (w i 2)) :
    ∃ y : Fin 4 → Fin 3 → ℕ,
      IsTypeCountAlloc (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then M₁ else M₂) y ∧
      IsTypeCountEFX0 w y ∧
      (∀ i j : Fin 4, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) := by
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  have hm1_cases : M₁ = 0 ∨ M₁ = 1 := by omega
  rcases hm1_cases with h0 | h1
  · subst M₁
    rcases hcatch_ex with ⟨t, ht⟩
    simp only [Nat.cast_zero, zero_mul, zero_add] at ht
    let y : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k = 0 then (if i = t then 0 else 1)
      else if k = 1 then 0
      else if i = t then M₂ else 0
    have hy_val : ∀ i j : Fin 4,
        typeVal (w i) (y j) = if j = t then (M₂ : ℤ) * w i 2 else w i 0 := by
      intro i j; rw [typeVal_fin3]; by_cases hjt : j = t <;> simp [y, hjt]
    refine ⟨y, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · change (∑ i : Fin 4, if i = t then (0 : ℕ) else 1) = 3
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
        have hc : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, (if i = t then (0 : ℕ) else 1) =
            ∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase t, (1 : ℕ) :=
          Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
        simp only [↓reduceIte, zero_add, hc, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ t)]
        simp
      · change (∑ _i : Fin 4, (0 : ℕ)) = 0; simp
      · change (∑ i : Fin 4, if i = t then M₂ else 0) = M₂; simp
    · intro i j k hyk
      fin_cases k
      · change typeVal (w i) (y j) - w i 0 ≤ typeVal (w i) (y i)
        have hjt : j ≠ t := by intro h; simp [y, h] at hyk
        rw [hy_val i j]; simp only [hjt, ↓reduceIte, sub_self]
        rw [hy_val i i]; split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
        · exact le_of_lt (hpos i 0)
      · simp [y] at hyk
      · change typeVal (w i) (y j) - w i 2 ≤ typeVal (w i) (y i)
        have hjt : j = t := by by_contra h; simp [y, h] at hyk
        rw [hy_val i j]; simp only [hjt, ↓reduceIte]
        by_cases hit : i = t
        · subst i; rw [hy_val t t]; simp only [↓reduceIte]; linarith [hpos t 2]
        · rw [hy_val i i]; simp only [hit, ↓reduceIte]; linarith [hlow i, hpos i 2]
    · intro i j
      by_cases hjt : j = t
      · rw [hy_val i j]; simp only [hjt, ↓reduceIte]
        by_cases hit : i = t
        · subst i; rw [hy_val t t]; simp only [↓reduceIte]
          linarith [hpos t 2, le_max_right (w t 1) (w t 2)]
        · rw [hy_val i i]; simp only [hit, ↓reduceIte]
          linarith [hlow i, hpos i 2, le_max_right (w i 1) (w i 2)]
      · rw [hy_val i j]; simp only [hjt, ↓reduceIte]
        by_cases hit : i = t
        · subst i; rw [hy_val t t]; simp only [↓reduceIte]; exact ht
        · rw [hy_val i i]; simp only [hit, ↓reduceIte]
          linarith [hpos i 2, le_max_right (w i 1) (w i 2)]
  · subst M₁
    by_cases hdirect : M₂ = 0 ∨ ∀ a ∈ A, w a 1 + ((M₂ - 1 : ℕ) : ℤ) * w a 2 ≤ w a 0
    · rcases hcatch_ex with ⟨t, ht⟩
      simp only [Nat.cast_one, one_mul] at ht
      let y : Fin 4 → Fin 3 → ℕ := fun i k =>
        if k = 0 then (if i = t then 0 else 1)
        else if k = 1 then (if i = t then 1 else 0)
        else if i = t then M₂ else 0
      have hy_val : ∀ i j : Fin 4,
          typeVal (w i) (y j) = if j = t then w i 1 + (M₂ : ℤ) * w i 2 else w i 0 := by
        intro i j; rw [typeVal_fin3]; by_cases hjt : j = t <;> simp [y, hjt]
      have hy_efx : IsTypeCountEFX0 w y := by
        intro i j k hyk
        fin_cases k
        · change typeVal (w i) (y j) - w i 0 ≤ typeVal (w i) (y i)
          have hjt : j ≠ t := by intro h; simp [y, h] at hyk
          rw [hy_val i j]; simp only [hjt, ↓reduceIte, sub_self]
          rw [hy_val i i]; split_ifs
          · linarith [hpos i 1, mul_nonneg (Nat.cast_nonneg M₂) (le_of_lt (hpos i 2))]
          · exact le_of_lt (hpos i 0)
        · change typeVal (w i) (y j) - w i 1 ≤ typeVal (w i) (y i)
          have hjt : j = t := by by_contra h; simp [y, h] at hyk
          rw [hy_val i j]; simp only [hjt, ↓reduceIte]
          by_cases hit : i = t
          · subst i; rw [hy_val t t]; simp only [↓reduceIte]; linarith [hpos t 1]
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]; linarith [hlow i]
        · change typeVal (w i) (y j) - w i 2 ≤ typeVal (w i) (y i)
          have hjt : j = t := by by_contra h; simp [y, h] at hyk
          have hM₂_pos : 1 ≤ M₂ := by
            have : 1 ≤ y t 2 := by simpa [hjt] using hyk
            simpa [y] using this
          rw [hy_val i j]; simp only [hjt, ↓reduceIte]
          by_cases hit : i = t
          · subst i; rw [hy_val t t]; simp only [↓reduceIte]; linarith [hpos t 2]
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]
            rcases hdirect with hM0 | hdirA
            · omega
            · have hcast : (M₂ : ℤ) * w i 2 - w i 2 = ((M₂ - 1 : ℕ) : ℤ) * w i 2 := by
                have : ((M₂ - 1 : ℕ) : ℤ) = (M₂ : ℤ) - 1 := by omega
                rw [this, sub_mul, one_mul]
              by_cases hiA : i ∈ A
              · linarith [hdirA i hiA]
              · have hle : w i 1 ≤ w i 2 := by
                  by_contra hlt; push Not at hlt
                  exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                linarith [hlow i]
      refine ⟨y, ?_, hy_efx, ?_⟩
      · intro k
        fin_cases k
        · change (∑ i : Fin 4, if i = t then (0 : ℕ) else 1) = 3
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
          have hc : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, (if i = t then (0 : ℕ) else 1) =
              ∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase t, (1 : ℕ) :=
            Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
          simp only [↓reduceIte, zero_add, hc, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ t)]
          simp
        · change (∑ i : Fin 4, if i = t then (1 : ℕ) else 0) = 1; simp
        · change (∑ i : Fin 4, if i = t then M₂ else 0) = M₂; simp
      · intro i j
        by_cases hjt : j = t
        · subst j
          have h1 : 1 ≤ y t 1 := by simp [y]
          linarith [hy_efx i t 1 h1, le_max_left (w i 1) (w i 2)]
        · rw [hy_val i j]; simp only [hjt, ↓reduceIte]
          by_cases hit : i = t
          · subst i; rw [hy_val t t]; simp only [↓reduceIte]; exact ht
          · rw [hy_val i i]; simp only [hit, ↓reduceIte]
            linarith [hpos i 2, le_max_right (w i 1) (w i 2)]
    · push Not at hdirect
      rcases hdirect with ⟨hM₂_ne0, ⟨a₀, ha₀A, ha₀_gt⟩⟩
      have hEx : ∃ k : ℕ, ∃ i ∈ A, w i 0 ≤ w i 1 + (k : ℤ) * w i 2 :=
        ⟨M₂ - 1, a₀, ha₀A, le_of_lt ha₀_gt⟩
      let k : ℕ := Nat.find hEx
      have hk_spec : ∃ i ∈ A, w i 0 ≤ w i 1 + (k : ℤ) * w i 2 := Nat.find_spec hEx
      rcases hk_spec with ⟨astar, hastarA, hastar_catch⟩
      have hk_le : k ≤ M₂ - 1 := Nat.find_min' hEx ⟨a₀, ha₀A, le_of_lt ha₀_gt⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hastar_catch
        simp only [Nat.cast_zero, zero_mul, add_zero] at hastar_catch
        linarith [(hfav0 astar).1]
      have hk_min : ∀ i ∈ A, w i 1 + ((k - 1 : ℕ) : ℤ) * w i 2 < w i 0 := by
        intro i hiA
        have hnot := Nat.find_min hEx (by omega : k - 1 < k)
        push Not at hnot
        exact hnot i hiA
      let rem : ℕ := M₂ - k
      let qf : ℕ := rem / 4
      let rf : ℕ := rem % 4
      have herase_card : ((Finset.univ : Finset (Fin 4)).erase astar).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ astar)]; simp
      rcases Finset.exists_subset_card_eq
        (by dsimp [rf]; omega : rf ≤ ((Finset.univ : Finset (Fin 4)).erase astar).card) with
        ⟨T, hT_sub, hT_card⟩
      let y : Fin 4 → Fin 3 → ℕ := fun i g =>
        if g = 0 then (if i = astar then 0 else 1)
        else if g = 1 then (if i = astar then 1 else 0)
        else if i = astar then k + qf else qf + (if i ∈ T then 1 else 0)
      have hy_val : ∀ i j : Fin 4,
          typeVal (w i) (y j) =
            if j = astar then w i 1 + ((k + qf : ℕ) : ℤ) * w i 2
            else w i 0 + ((qf + (if j ∈ T then 1 else 0) : ℕ) : ℤ) * w i 2 := by
        intro i j; rw [typeVal_fin3]; by_cases hj : j = astar <;> simp [y, hj]
      have hkq_le : k + qf ≤ M₂ := by dsimp [qf, rem]; omega
      have hy_efx : IsTypeCountEFX0 w y := by
        intro i j g hyg
        fin_cases g
        · change typeVal (w i) (y j) - w i 0 ≤ typeVal (w i) (y i)
          have hj : j ≠ astar := by intro h; simp [y, h] at hyg
          rw [hy_val i j]; simp only [hj, ↓reduceIte, add_sub_cancel_left]
          have hcj_le : ((qf + if j ∈ T then 1 else 0 : ℕ) : ℤ) ≤ (M₂ : ℤ) := by
            have : qf + (if j ∈ T then 1 else 0) ≤ M₂ := by split_ifs <;> dsimp [qf, rem] <;> omega
            exact_mod_cast this
          have hmul := mul_le_mul_of_nonneg_right hcj_le (le_of_lt (hpos i 2))
          by_cases hi : i = astar
          · subst i; rw [hy_val astar astar]; simp only [↓reduceIte]
            have hq_nn : (0 : ℤ) ≤ (qf : ℤ) * w astar 2 :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos astar 2))
            have hcast : ((k + qf : ℕ) : ℤ) * w astar 2 =
                (k : ℤ) * w astar 2 + (qf : ℤ) * w astar 2 := by push_cast; ring
            linarith [hlow astar]
          · rw [hy_val i i]; simp only [hi, ↓reduceIte]
            have hnn : (0 : ℤ) ≤ ((qf + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
            linarith [hlow i]
        · change typeVal (w i) (y j) - w i 1 ≤ typeVal (w i) (y i)
          have hj : j = astar := by by_contra h; simp [y, h] at hyg
          rw [hy_val i j]; simp only [hj, ↓reduceIte, add_sub_cancel_left]
          have hmul : ((k + qf : ℕ) : ℤ) * w i 2 ≤ (M₂ : ℤ) * w i 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hkq_le) (le_of_lt (hpos i 2))
          by_cases hi : i = astar
          · subst i; rw [hy_val astar astar]; simp only [↓reduceIte]; linarith [hpos astar 1]
          · rw [hy_val i i]; simp only [hi, ↓reduceIte]
            have hnn : (0 : ℤ) ≤ ((qf + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
            linarith [hlow i]
        · change typeVal (w i) (y j) - w i 2 ≤ typeVal (w i) (y i)
          by_cases hj : j = astar
          · rw [hy_val i j]; simp only [hj, ↓reduceIte]
            by_cases hi : i = astar
            · subst i; rw [hy_val astar astar]; simp only [↓reduceIte]; linarith [hpos astar 2]
            · rw [hy_val i i]; simp only [hi, ↓reduceIte]
              have hcast : ((k + qf : ℕ) : ℤ) * w i 2 - w i 2 =
                  ((k - 1 : ℕ) : ℤ) * w i 2 + (qf : ℤ) * w i 2 := by
                have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
                push_cast; rw [hk1]; ring
              have hq_le : (qf : ℤ) * w i 2 ≤
                  ((qf + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right qf _)
                  (le_of_lt (hpos i 2))
              by_cases hiA : i ∈ A
              · linarith [hk_min i hiA]
              · have hle : w i 1 ≤ w i 2 := by
                  by_contra hlt; push Not at hlt
                  exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                have hk_le_m2 : (k : ℤ) * w i 2 ≤ (M₂ : ℤ) * w i 2 :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ M₂))
                    (le_of_lt (hpos i 2))
                have hkm1 : ((k - 1 : ℕ) : ℤ) * w i 2 + w i 2 = (k : ℤ) * w i 2 := by
                  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
                  rw [hk1]; ring
                linarith [hlow i]
          · rw [hy_val i j]; simp only [hj, ↓reduceIte]
            have hcj_le_q : ((qf + if j ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 - w i 2 ≤
                (qf : ℤ) * w i 2 := by
              split_ifs
              · push_cast; linarith
              · push_cast; linarith [hpos i 2]
            by_cases hi : i = astar
            · subst i; rw [hy_val astar astar]; simp only [↓reduceIte]
              have hcast : ((k + qf : ℕ) : ℤ) * w astar 2 =
                  (k : ℤ) * w astar 2 + (qf : ℤ) * w astar 2 := by push_cast; ring
              linarith
            · rw [hy_val i i]; simp only [hi, ↓reduceIte]
              have hq_le : (qf : ℤ) * w i 2 ≤
                  ((qf + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right qf _)
                  (le_of_lt (hpos i 2))
              linarith
      refine ⟨y, ?_, hy_efx, ?_⟩
      · intro g
        fin_cases g
        · change (∑ i : Fin 4, if i = astar then (0 : ℕ) else 1) = 3
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ astar)]
          have hc : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase astar,
              (if i = astar then (0 : ℕ) else 1) =
              ∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase astar, (1 : ℕ) :=
            Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
          simp only [↓reduceIte, zero_add, hc, Finset.sum_const, herase_card, smul_eq_mul, mul_one]
        · change (∑ i : Fin 4, if i = astar then (1 : ℕ) else 0) = 1; simp
        · change (∑ i : Fin 4, if i = astar then k + qf else qf + if i ∈ T then 1 else 0) = M₂
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ astar)]
          have hc : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase astar,
              (if i = astar then k + qf else qf + if i ∈ T then 1 else 0) =
              ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase astar, (qf + if i ∈ T then 1 else 0) :=
            Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
          simp only [↓reduceIte, hc, Finset.sum_add_distrib, Finset.sum_const, herase_card,
            smul_eq_mul]
          have h2 : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase astar,
              (if i ∈ T then (1 : ℕ) else 0) = T.card := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT_sub, Finset.sum_const,
              smul_eq_mul, mul_one]
          rw [h2, hT_card]
          dsimp [qf, rf, rem]; omega
      · intro i j
        by_cases hj : j = astar
        · subst j
          have h1 : 1 ≤ y astar 1 := by simp [y]
          linarith [hy_efx i astar 1 h1, le_max_left (w i 1) (w i 2)]
        · by_cases hdpos : 1 ≤ qf + (if j ∈ T then 1 else 0)
          · have h2 : 1 ≤ y j 2 := by simp [y, hj, hdpos]
            linarith [hy_efx i j 2 h2, le_max_right (w i 1) (w i 2)]
          · have hdj0 : qf + (if j ∈ T then 1 else 0) = 0 := by omega
            have hqf0 : qf = 0 := by omega
            rw [hy_val i j]; simp only [hj, ↓reduceIte, hdj0, Nat.cast_zero, zero_mul, add_zero]
            by_cases hi : i = astar
            · subst i; rw [hy_val astar astar]; simp only [↓reduceIte, hqf0, add_zero]
              linarith [hpos astar 2, le_max_right (w astar 1) (w astar 2)]
            · rw [hy_val i i]; simp only [hi, ↓reduceIte]
              have hnn : (0 : ℤ) ≤ ((qf + if i ∈ T then 1 else 0 : ℕ) : ℤ) * w i 2 :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
              linarith [hpos i 2, le_max_right (w i 1) (w i 2)]

/-- Lifting a residual `(3, m 1 - 2 * q, m 2 - 2 * q)` allocation `y` satisfying `IsTypeCountEFX0`
and `hcatch` by `q` sub-favorite rounds on four agents (`|A| = |B| = 2`). -/
private theorem lift_three_zeros_subfav
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hstrict : IsStrictTypeOrder w)
    (hm0 : m 0 = 3)
    (hcardA : (Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)).card = 2)
    (hcardB : (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)).card = 2)
    {q : ℕ} (hq1 : 2 * q ≤ m 1) (hq2 : 2 * q ≤ m 2)
    {y : Fin 4 → Fin 3 → ℕ}
    (hy_alloc : IsTypeCountAlloc
      (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then m 1 - 2 * q else m 2 - 2 * q) y)
    (hy_efx : IsTypeCountEFX0 w y)
    (hy_catch : ∀ i j : Fin 4, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2)) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let A : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 2 < w i 1)
  let B : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 2)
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
  let x : Fin 4 → Fin 3 → ℕ := fun i k => y i k + if k = f i then q else 0
  have hx_efx : IsTypeCountEFX0 w x :=
    isTypeCountEFX0_add_subfavRound_mul hfA hfavA hy_efx q (fun _ i j => by
      rw [hwf_eq i]; exact hy_catch i j)
  refine ⟨x, ?_, hx_efx⟩
  intro k
  dsimp [x]
  rw [Finset.sum_add_distrib, hy_alloc k]
  fin_cases k
  · have hzero : ∑ i : Fin 4, (if (0 : Fin 3) = f i then q else 0) = 0 :=
      Finset.sum_eq_zero (fun i _ => by
        have hne : (0 : Fin 3) ≠ f i := by dsimp [f]; split_ifs <;> decide
        simp [hne])
    change 3 + ∑ i : Fin 4, (if (0 : Fin 3) = f i then q else 0) = m 0
    rw [hzero, add_zero, hm0]
  · have hsum1 : ∑ i : Fin 4, (if (1 : Fin 3) = f i then q else 0) = A.card * q := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          (if (1 : Fin 3) = f i then q else 0) = (if i ∈ A then q else 0) := by
        intro i _
        by_cases h : w i 2 < w i 1
        · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          simp [f, h, hiA]
        · have hiA : i ∉ A := fun hm => h (Finset.mem_filter.mp hm).2
          simp [f, h, hiA]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul]
    change (m 1 - 2 * q) + ∑ i : Fin 4, (if (1 : Fin 3) = f i then q else 0) = m 1
    have hcardA' : A.card = 2 := hcardA
    rw [hsum1, hcardA']; omega
  · have hsum2 : ∑ i : Fin 4, (if (2 : Fin 3) = f i then q else 0) = B.card * q := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          (if (2 : Fin 3) = f i then q else 0) = (if i ∈ B then q else 0) := by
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
    change (m 2 - 2 * q) + ∑ i : Fin 4, (if (2 : Fin 3) = f i then q else 0) = m 2
    have hcardB' : B.card = 2 := hcardB
    rw [hsum2, hcardB']; omega

/-- **Unconditional `m₀ = 3` Complete `EFX₀` Existence Theorem (`exists_typeCount_efx0_three_zeros`)**:
For four agents (`Fin 4`) with strict positive valuations, `max_worst ≤ 2`, and `m 0 = 3 < |N₀|`,
a complete `IsTypeCountEFX0 w` allocation of `m` exists for all `(m 1, m 2) ∈ ℕ²`. -/
theorem exists_typeCount_efx0_three_zeros
    {w : Fin 4 → Fin 3 → ℤ} {m : Fin 3 → ℕ}
    (hpos : IsPosTypeProfile w)
    (hstrict : IsStrictTypeOrder w)
    (hmw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i : Fin 4 => ∀ k : Fin 3, w i c ≤ w i k)).card ≤ 2)
    (hm0 : m 0 = 3)
    (hm0_lt : m 0 < (Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)).card) :
    ∃ x : Fin 4 → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  by_cases hmin1 : m 1 ≤ 1 ∨ m 2 ≤ 1
  · exact exists_typeCount_efx0_three_zeros_min_subfav_le_one hpos hstrict hmw hm0 hm0_lt hmin1
  push Not at hmin1
  have hm1_ge2 : 2 ≤ m 1 := by omega
  have hm2_ge2 : 2 ≤ m 2 := by omega
  let p : ℕ := min (m 1 / 2) (m 2 / 2)
  by_cases hhigh :
      (m 1 ≤ m 2 ∧ ∃ i : Fin 4, w i 0 ≤ ((m 2 - 2 * p : ℕ) : ℤ) * w i 2) ∨
      (m 2 ≤ m 1 ∧ ∃ i : Fin 4, w i 0 ≤ ((m 1 - 2 * p : ℕ) : ℤ) * w i 1)
  · exact exists_typeCount_efx0_three_zeros_high_surplus hpos hstrict hmw hm0 hm0_lt hhigh
  let N₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => w i 1 < w i 0 ∧ w i 2 < w i 0)
  have hN₀_card : N₀.card = 4 := by
    have hle : N₀.card ≤ 4 := le_trans (Finset.card_le_univ _) (by simp)
    dsimp only [N₀] at *; omega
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
    have h1 : A.card ≤ 2 := le_trans (Finset.card_le_card hA_sub) (hmw 2)
    have h2 : B.card ≤ 2 := le_trans (Finset.card_le_card hB_sub) (hmw 1)
    have h3 : 4 ≤ (A ∪ B).card := by have := Finset.card_le_card hAB_cov; simpa using this
    have h4 : 4 ≤ A.card + B.card := le_trans h3 (Finset.card_union_le A B)
    omega
  have hcardB : B.card = 2 := by
    have h1 : A.card ≤ 2 := le_trans (Finset.card_le_card hA_sub) (hmw 2)
    have h2 : B.card ≤ 2 := le_trans (Finset.card_le_card hB_sub) (hmw 1)
    have h3 : 4 ≤ (A ∪ B).card := by have := Finset.card_le_card hAB_cov; simpa using this
    have h4 : 4 ≤ A.card + B.card := le_trans h3 (Finset.card_union_le A B)
    omega
  -- Step 0: Check 1-vs-3 at `q = 0` (`t ↦ (0, m 1, m 2)`, `o ≠ t ↦ (1, 0, 0)`):
  let env0 : Fin 4 → Prop := fun i =>
    w i 0 < ((m 1 - 1 : ℕ) : ℤ) * w i 1 + (m 2 : ℤ) * w i 2 ∨
    w i 0 < (m 1 : ℤ) * w i 1 + ((m 2 - 1 : ℕ) : ℤ) * w i 2
  by_cases h1vs3 : ∃ t : Fin 4, ∀ o : Fin 4, o ≠ t → ¬ env0 o
  · rcases h1vs3 with ⟨t, ht_noenv⟩
    let x : Fin 4 → Fin 3 → ℕ := fun i k =>
      if k = 0 then (if i = t then 0 else 1)
      else if k = 1 then (if i = t then m 1 else 0)
      else if i = t then m 2 else 0
    have hx_val : ∀ i j : Fin 4,
        typeVal (w i) (x j) = if j = t then (m 1 : ℤ) * w i 1 + (m 2 : ℤ) * w i 2 else w i 0 := by
      intro i j; rw [typeVal_fin3]; by_cases hjt : j = t <;> simp [x, hjt]
    refine ⟨x, ?_, ?_⟩
    · intro k
      fin_cases k
      · change (∑ i : Fin 4, if i = t then (0 : ℕ) else 1) = m 0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
        have hc : ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase t, (if i = t then (0 : ℕ) else 1) =
            ∑ _i ∈ (Finset.univ : Finset (Fin 4)).erase t, (1 : ℕ) :=
          Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
        simp only [↓reduceIte, zero_add, hc, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ t), hm0]
        simp
      · change (∑ i : Fin 4, if i = t then m 1 else 0) = m 1; simp
      · change (∑ i : Fin 4, if i = t then m 2 else 0) = m 2; simp
    · intro i j k hxk
      fin_cases k
      · change typeVal (w i) (x j) - w i 0 ≤ typeVal (w i) (x i)
        have hjt : j ≠ t := by intro h; simp [x, h] at hxk
        rw [hx_val i j]; simp only [hjt, ↓reduceIte, sub_self]
        rw [hx_val i i]; split_ifs
        · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 1)))
            (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2)))
        · exact le_of_lt (hpos i 0)
      · change typeVal (w i) (x j) - w i 1 ≤ typeVal (w i) (x i)
        have hjt : j = t := by by_contra h; simp [x, h] at hxk
        rw [hx_val i j]; simp only [hjt, ↓reduceIte]
        by_cases hit : i = t
        · subst i; rw [hx_val t t]; simp only [↓reduceIte]; linarith [hpos t 1]
        · rw [hx_val i i]; simp only [hit, ↓reduceIte]
          have hno := ht_noenv i hit
          dsimp [env0] at hno; push Not at hno
          have hcast : (m 1 : ℤ) * w i 1 - w i 1 = ((m 1 - 1 : ℕ) : ℤ) * w i 1 := by
            have : ((m 1 - 1 : ℕ) : ℤ) = (m 1 : ℤ) - 1 := by omega
            rw [this, sub_mul, one_mul]
          linarith [hno.1]
      · change typeVal (w i) (x j) - w i 2 ≤ typeVal (w i) (x i)
        have hjt : j = t := by by_contra h; simp [x, h] at hxk
        rw [hx_val i j]; simp only [hjt, ↓reduceIte]
        by_cases hit : i = t
        · subst i; rw [hx_val t t]; simp only [↓reduceIte]; linarith [hpos t 2]
        · rw [hx_val i i]; simp only [hit, ↓reduceIte]
          have hno := ht_noenv i hit
          dsimp [env0] at hno; push Not at hno
          have hcast : (m 2 : ℤ) * w i 2 - w i 2 = ((m 2 - 1 : ℕ) : ℤ) * w i 2 := by
            have : ((m 2 - 1 : ℕ) : ℤ) = (m 2 : ℤ) - 1 := by omega
            rw [this, sub_mul, one_mul]
          linarith [hno.2]
  -- Otherwise, at `q = 0`, at least one agent `i₀` strictly envies `(0, m 1, m 2)`:
  push Not at h1vs3
  rcases h1vs3 0 with ⟨i₀, _, hi₀_env⟩
  have hi₀_top0 : w i₀ 0 ≤ (m 1 : ℤ) * w i₀ 1 + (m 2 : ℤ) * w i₀ 2 := by
    have hc1 : ((m 1 - 1 : ℕ) : ℤ) * w i₀ 1 ≤ (m 1 : ℤ) * w i₀ 1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m 1) 1) (le_of_lt (hpos i₀ 1))
    have hc2 : ((m 2 - 1 : ℕ) : ℤ) * w i₀ 2 ≤ (m 2 : ℤ) * w i₀ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m 2) 1) (le_of_lt (hpos i₀ 2))
    rcases hi₀_env with h1 | h2 <;> linarith
  -- Choose maximal `q ≤ p` where some agent catches up with `+ max (w i 1) (w i 2)`:
  let Sq : Finset ℕ := (Finset.range (p + 1)).filter (fun q =>
    ∃ i : Fin 4, w i 0 ≤ ((m 1 - 2 * q : ℕ) : ℤ) * w i 1 + ((m 2 - 2 * q : ℕ) : ℤ) * w i 2 +
      max (w i 1) (w i 2))
  have h0_mem : 0 ∈ Sq := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i₀, ?_⟩
    simp only [mul_zero, Nat.sub_zero]
    linarith [hpos i₀ 2, le_max_right (w i₀ 1) (w i₀ 2)]
  have hSq_ne : Sq.Nonempty := ⟨0, h0_mem⟩
  let q : ℕ := Sq.max' hSq_ne
  have hq_mem : q ∈ Sq := Finset.max'_mem Sq hSq_ne
  have hq_le_p : q ≤ p := by
    have := (Finset.mem_filter.mp hq_mem).1
    rw [Finset.mem_range] at this; omega
  have hq_catch : ∃ i : Fin 4,
      w i 0 ≤ ((m 1 - 2 * q : ℕ) : ℤ) * w i 1 + ((m 2 - 2 * q : ℕ) : ℤ) * w i 2 +
        max (w i 1) (w i 2) := (Finset.mem_filter.mp hq_mem).2
  have h2q_le1 : 2 * q ≤ m 1 := by dsimp [p] at hq_le_p; omega
  have h2q_le2 : 2 * q ≤ m 2 := by dsimp [p] at hq_le_p; omega
  let M₁ : ℕ := m 1 - 2 * q
  let M₂ : ℕ := m 2 - 2 * q
  by_cases hqp : q = p
  · -- Step 2a: `q = p`, so `min M₁ M₂ ≤ 1` under Low-Surplus!
    by_cases hm12 : m 1 ≤ m 2
    · have hM₁_le1 : M₁ ≤ 1 := by dsimp [M₁, p] at *; omega
      have hlow2 : ∀ i : Fin 4, (M₂ : ℤ) * w i 2 < w i 0 := by
        intro i
        by_contra hge; push Not at hge
        exact hhigh (Or.inl ⟨hm12, i, by simpa [M₂, hqp] using hge⟩)
      rcases exists_three_zeros_m1_le_one_low_surplus_with_catch hpos hfav0 hM₁_le1 hlow2 hq_catch
        with ⟨y, hy_alloc, hy_efx, hy_catch⟩
      exact lift_three_zeros_subfav hstrict hm0 hcardA hcardB h2q_le1 h2q_le2
        hy_alloc hy_efx hy_catch
    · have hm21 : m 2 ≤ m 1 := by omega
      have hM₂_le1 : M₂ ≤ 1 := by dsimp [M₂, p] at *; omega
      have hlow1 : ∀ i : Fin 4, (M₁ : ℤ) * w i 1 < w i 0 := by
        intro i
        by_contra hge; push Not at hge
        exact hhigh (Or.inr ⟨hm21, i, by simpa [M₁, hqp] using hge⟩)
      -- Swap types `1 ↔ 2` for the base `(3, M₂, M₁)` allocation:
      let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
      have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
      let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
      have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
      have hfav0' : ∀ i : Fin 4, w' i 1 < w' i 0 ∧ w' i 2 < w' i 0 := fun i =>
        ⟨(hfav0 i).2, (hfav0 i).1⟩
      have hq_catch' : ∃ i : Fin 4,
          w' i 0 ≤ (M₂ : ℤ) * w' i 1 + (M₁ : ℤ) * w' i 2 + max (w' i 1) (w' i 2) := by
        rcases hq_catch with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        dsimp [w', sw]; rw [max_comm]; linarith
      rcases exists_three_zeros_m1_le_one_low_surplus_with_catch hpos' hfav0' hM₂_le1 hlow1
        hq_catch' with ⟨y', hy'_alloc, hy'_efx, hy'_catch⟩
      let y : Fin 4 → Fin 3 → ℕ := fun i k => y' i (sw k)
      have hy_val : ∀ i j : Fin 4, typeVal (w i) (y j) = typeVal (w' i) (y' j) := by
        intro i j; rw [typeVal_fin3, typeVal_fin3]; simp [w', y, sw]; ring
      have hy_alloc : IsTypeCountAlloc
          (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then M₁ else M₂) y := by
        intro k
        have h := hy'_alloc (sw k)
        fin_cases k <;> simpa [y, sw] using h
      have hy_efx : IsTypeCountEFX0 w y := by
        intro i j k hyk
        rw [hy_val i j, hy_val i i]
        have h := hy'_efx i j (sw k) hyk
        simpa [w', hsw_inv k] using h
      have hy_catch : ∀ i j : Fin 4,
          typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2) := by
        intro i j
        rw [hy_val i j, hy_val i i]
        have h := hy'_catch i j
        dsimp [w', sw] at h; rw [max_comm] at h; exact h
      exact lift_three_zeros_subfav hstrict hm0 hcardA hcardB h2q_le1 h2q_le2
        hy_alloc hy_efx hy_catch
  · -- Step 2b: `q < p`, so `2 ≤ M₁`, `2 ≤ M₂`, and `q + 1 ∉ Sq`!
    have hq_lt_p : q < p := by omega
    have hM₁_ge2 : 2 ≤ M₁ := by dsimp [M₁, p] at *; omega
    have hM₂_ge2 : 2 ≤ M₂ := by dsimp [M₂, p] at *; omega
    have hq1_not : q + 1 ∉ Sq := fun hmem =>
      not_lt_of_ge (Finset.le_max' Sq (q + 1) hmem) (Nat.lt_succ_self q)
    have hnext_lt : ∀ i : Fin 4,
        ((M₁ - 2 : ℕ) : ℤ) * w i 1 + ((M₂ - 2 : ℕ) : ℤ) * w i 2 + max (w i 1) (w i 2) <
          w i 0 := by
      intro i
      by_contra hge; push Not at hge
      apply hq1_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i, ?_⟩
      have hs1 : m 1 - 2 * (q + 1) = M₁ - 2 := by dsimp [M₁]; omega
      have hs2 : m 2 - 2 * (q + 1) = M₂ - 2 := by dsimp [M₂]; omega
      rw [hs1, hs2]; exact hge
    have hstep1 : ∀ i : Fin 4, ((M₁ - 1 : ℕ) : ℤ) * w i 1 < w i 0 := by
      intro i
      have hn := hnext_lt i
      have hcast : ((M₁ - 1 : ℕ) : ℤ) * w i 1 = ((M₁ - 2 : ℕ) : ℤ) * w i 1 + w i 1 := by
        have : ((M₁ - 1 : ℕ) : ℤ) = ((M₁ - 2 : ℕ) : ℤ) + 1 := by omega
        rw [this, add_mul, one_mul]
      have hnn2 : (0 : ℤ) ≤ ((M₂ - 2 : ℕ) : ℤ) * w i 2 :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 2))
      linarith [le_max_left (w i 1) (w i 2)]
    have hstep2 : ∀ i : Fin 4, ((M₂ - 1 : ℕ) : ℤ) * w i 2 < w i 0 := by
      intro i
      have hn := hnext_lt i
      have hcast : ((M₂ - 1 : ℕ) : ℤ) * w i 2 = ((M₂ - 2 : ℕ) : ℤ) * w i 2 + w i 2 := by
        have : ((M₂ - 1 : ℕ) : ℤ) = ((M₂ - 2 : ℕ) : ℤ) + 1 := by omega
        rw [this, add_mul, one_mul]
      have hnn1 : (0 : ℤ) ≤ ((M₁ - 2 : ℕ) : ℤ) * w i 1 :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 1))
      linarith [le_max_right (w i 1) (w i 2)]
    -- Check pure-axis corner `(M₁, 0)`:
    by_cases hcA : ∃ t : Fin 4,
        w t 0 + (((M₂ - 1) / 3 : ℕ) : ℤ) * w t 2 ≤ (M₁ : ℤ) * w t 1
    · rcases hcA with ⟨t, ht⟩
      rcases exists_three_zeros_pure_corner_left hpos hfav0 (by omega) (by omega) hstep1 ht
        with ⟨y, hy_alloc, hy_efx, hy_catch⟩
      exact lift_three_zeros_subfav hstrict hm0 hcardA hcardB h2q_le1 h2q_le2
        hy_alloc hy_efx hy_catch
    push Not at hcA
    -- Check pure-axis corner `(0, M₂)` via `1 ↔ 2` swap:
    by_cases hcB : ∃ t : Fin 4,
        w t 0 + (((M₁ - 1) / 3 : ℕ) : ℤ) * w t 1 ≤ (M₂ : ℤ) * w t 2
    · rcases hcB with ⟨t, ht⟩
      let sw : Fin 3 → Fin 3 := fun k => if k = 1 then 2 else if k = 2 then 1 else 0
      have hsw_inv : ∀ k : Fin 3, sw (sw k) = k := by intro k; fin_cases k <;> rfl
      let w' : Fin 4 → Fin 3 → ℤ := fun i k => w i (sw k)
      have hpos' : IsPosTypeProfile w' := fun i k => hpos i (sw k)
      have hfav0' : ∀ i : Fin 4, w' i 1 < w' i 0 ∧ w' i 2 < w' i 0 := fun i =>
        ⟨(hfav0 i).2, (hfav0 i).1⟩
      rcases exists_three_zeros_pure_corner_left hpos' hfav0'
        (M₁ := M₂) (M₂ := M₁) (by omega) (by omega) hstep2 ht
        with ⟨y', hy'_alloc, hy'_efx, hy'_catch⟩
      let y : Fin 4 → Fin 3 → ℕ := fun i k => y' i (sw k)
      have hy_val : ∀ i j : Fin 4, typeVal (w i) (y j) = typeVal (w' i) (y' j) := by
        intro i j; rw [typeVal_fin3, typeVal_fin3]; simp [w', y, sw]; ring
      have hy_alloc : IsTypeCountAlloc
          (fun k : Fin 3 => if k = 0 then 3 else if k = 1 then M₁ else M₂) y := by
        intro k; have h := hy'_alloc (sw k); fin_cases k <;> simpa [y, sw] using h
      have hy_efx : IsTypeCountEFX0 w y := by
        intro i j k hyk; rw [hy_val i j, hy_val i i]
        simpa [w', hsw_inv k] using hy'_efx i j (sw k) hyk
      have hy_catch : ∀ i j : Fin 4,
          typeVal (w i) (y j) ≤ typeVal (w i) (y i) + max (w i 1) (w i 2) := by
        intro i j; rw [hy_val i j, hy_val i i]
        have h := hy'_catch i j; dsimp [w', sw] at h; rw [max_comm] at h; exact h
      exact lift_three_zeros_subfav hstrict hm0 hcardA hcardB h2q_le1 h2q_le2
        hy_alloc hy_efx hy_catch
    push Not at hcB
    -- Neither pure-axis corner catches up: apply `exists_three_zeros_top_or_right_edge`!
    by_cases hq0 : q = 0
    · have hM1_eq : M₁ = m 1 := by dsimp [M₁]; omega
      have hM2_eq : M₂ = m 2 := by dsimp [M₂]; omega
      rcases exists_three_zeros_top_or_right_edge hpos hstrict hfav0 hcardA hM₁_ge2 hM₂_ge2
        false hcA hcB ⟨i₀, by simpa [hM1_eq, hM2_eq] using hi₀_top0⟩
        with ⟨y, hy_alloc, hy_efx, _⟩
      refine ⟨y, ?_, hy_efx⟩
      intro k
      have hk := hy_alloc k
      fin_cases k
      · simpa [hm0] using hk
      · simpa [hM1_eq] using hk
      · simpa [hM2_eq] using hk
    · rcases exists_three_zeros_top_or_right_edge hpos hstrict hfav0 hcardA hM₁_ge2 hM₂_ge2
        true hcA hcB (by simpa using hq_catch)
        with ⟨y, hy_alloc, hy_efx, hy_catch⟩
      exact lift_three_zeros_subfav hstrict hm0 hcardA hcardB h2q_le1 h2q_le2
        hy_alloc hy_efx (hy_catch rfl)

end ThreeZerosComplete

end TruthMines.AdditiveEFX
