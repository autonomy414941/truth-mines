/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.NonOverlappingCodes.Basic

/-!
# Closed-Form Alphabet Threshold Lower Bound, Small Lengths, and Skewed/Near-Skewed Regimes
-/

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-- Exact closed-form least alphabet threshold `q_0(n)` for Blackburn's conjecture:
`q_0(n) = 2` for `n ≤ 4`, and `q_0(n) = n * (⌊n/2⌋ - 2) + ⌈n/2⌉ + 1` for `n ≥ 5`. -/
def blackburnThreshold (n : ℕ) : ℕ :=
  if n ≤ 4 then 2 else n * (n / 2 - 2) + (n + 1) / 2 + 1

lemma blackburnThreshold_of_le_four {n : ℕ} (hn : n ≤ 4) : blackburnThreshold n = 2 := by
  simp [blackburnThreshold, hn]

lemma blackburnThreshold_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    blackburnThreshold n = n * (n / 2 - 2) + (n + 1) / 2 + 1 := by
  have hnot : ¬ n ≤ 4 := by omega
  simp [blackburnThreshold, hnot]

lemma blackburnThreshold_even {n : ℕ} (hn : 5 ≤ n) (hev : Even n) :
    blackburnThreshold n = n * (n - 3) / 2 + 1 := by
  rw [blackburnThreshold_of_ge_five hn]
  rcases hev with ⟨t, rfl⟩
  have h1 : (t + t) / 2 = t := by omega
  have h2 : (t + t + 1) / 2 = t := by omega
  rw [h1, h2]
  have h3 : (t + t) * (t + t - 3) = 2 * ((t + t) * (t - 2) + t) := by
    zify [(by omega : 2 ≤ t), (by omega : 3 ≤ t + t)]
    ring
  omega

lemma blackburnThreshold_odd {n : ℕ} (hn : 5 ≤ n) (hod : Odd n) :
    blackburnThreshold n = (n - 1) * (n - 3) / 2 := by
  rw [blackburnThreshold_of_ge_five hn]
  rcases hod with ⟨t, rfl⟩
  have h1 : (2 * t + 1) / 2 = t := by omega
  have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  rw [h1, h2]
  have hsub : (2 * t + 1 - 1) * (2 * t + 1 - 3) = 2 * t * (2 * t - 2) := by
    rw [show 2 * t + 1 - 1 = 2 * t by omega, show 2 * t + 1 - 3 = 2 * t - 2 by omega]
  rw [hsub]
  have h3 : 2 * t * (2 * t - 2) = 2 * ((2 * t + 1) * (t - 2) + (t + 1) + 1) := by
    zify [(by omega : 2 ≤ t), (by omega : 2 ≤ 2 * t)]
    ring
  omega

lemma sum_Icc_one_one {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 1, f i = f 1 := by
  have h : Finset.Icc 1 1 = {1} := by decide
  rw [h]; simp

lemma sum_Icc_one_two {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  have h : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h]; simp

lemma sum_Icc_one_three {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h]; simp [add_assoc]

lemma sum_Icc_one_four {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [h]; simp [add_assoc]

theorem maxNonOverlappingCard_two_eq_blackburnBound {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 2 = blackburnBound 2 q := by
  apply le_antisymm _ (blackburnBound_le_maxNonOverlappingCard (by omega))
  apply maxNonOverlappingCard_le_of_profile_bound hq (by omega)
  intro F _
  have hsz : F.size = F.l 1 * F.r 1 := by
    unfold FeasibleProfile.size
    simp
  have hsum := F.level1_sum
  have hl1 := F.l1_pos
  have hr1 := F.r1_pos
  have hqr : F.r 1 = q - F.l 1 := by omega
  rw [hsz, hqr]
  simpa using le_blackburnBound 2 q (F.l 1) hl1 (by omega)

theorem maxNonOverlappingCard_three_eq_blackburnBound {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 3 = blackburnBound 3 q := by
  apply le_antisymm _ (blackburnBound_le_maxNonOverlappingCard (by omega))
  apply maxNonOverlappingCard_le_of_profile_bound hq (by omega)
  intro F hle
  have h2 : F.l 2 + F.r 2 = F.l 1 * F.r 1 := by
    have := F.level_step 2 (by omega) (by omega)
    simpa [sum_Icc_one_one] using this
  have hsz : F.size = F.l 1 * F.r 2 + F.l 2 * F.r 1 := by
    unfold FeasibleProfile.size
    simpa using sum_Icc_one_two (fun j => F.l j * F.r (3 - j))
  have hbound : F.size ≤ (F.l 1) ^ 2 * F.r 1 := by
    zify at h2 hsz hle ⊢
    have hr2 : (F.r 2 : ℤ) = (F.l 1 : ℤ) * F.r 1 - F.l 2 := by linarith
    rw [hsz, hr2]
    have hid : (F.l 1 : ℤ) * ((F.l 1 : ℤ) * F.r 1 - F.l 2) + (F.l 2 : ℤ) * F.r 1 =
        (F.l 1 : ℤ) ^ 2 * F.r 1 - ((F.l 1 : ℤ) - F.r 1) * F.l 2 := by ring
    rw [hid]
    have hnonneg : 0 ≤ ((F.l 1 : ℤ) - F.r 1) * F.l 2 :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have hsum := F.level1_sum
  have hl1 := F.l1_pos
  have hr1 := F.r1_pos
  have hqr : F.r 1 = q - F.l 1 := by omega
  refine hbound.trans ?_
  rw [hqr]
  exact le_blackburnBound 3 q (F.l 1) hl1 (by omega)

theorem maxNonOverlappingCard_four_eq_blackburnBound {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 4 = blackburnBound 4 q := by
  apply le_antisymm _ (blackburnBound_le_maxNonOverlappingCard (by omega))
  apply maxNonOverlappingCard_le_of_profile_bound hq (by omega)
  intro F hle
  have h2 : F.l 2 + F.r 2 = F.l 1 * F.r 1 := by
    have := F.level_step 2 (by omega) (by omega)
    simpa [sum_Icc_one_one] using this
  have h3 : F.l 3 + F.r 3 = F.l 1 * F.r 2 + F.l 2 * F.r 1 := by
    have := F.level_step 3 (by omega) (by omega)
    simpa [sum_Icc_one_two] using this
  have hsz : F.size = F.l 1 * F.r 3 + F.l 2 * F.r 2 + F.l 3 * F.r 1 := by
    unfold FeasibleProfile.size
    simpa using sum_Icc_one_three (fun j => F.l j * F.r (4 - j))
  have hl1 := F.l1_pos
  have hr1 := F.r1_pos
  have hsum := F.level1_sum
  let a : ℤ := (F.l 1 : ℤ)
  let b : ℤ := (F.r 1 : ℤ)
  let l2 : ℤ := (F.l 2 : ℤ)
  let l3 : ℤ := (F.l 3 : ℤ)
  have hab : b ≤ a := by dsimp [a, b]; exact_mod_cast hle
  have hb_pos : 1 ≤ b := by dsimp [b]; exact_mod_cast hr1
  have hl2_nn : 0 ≤ l2 := Nat.cast_nonneg _
  have hl3_nn : 0 ≤ l3 := Nat.cast_nonneg _
  have hszZ : (F.size : ℤ) = a ^ 3 * b + (2 * b - a) * a * l2 - l2 ^ 2 - (a - b) * l3 := by
    have hr2 : (F.r 2 : ℤ) = a * b - l2 := by
      have : (F.l 2 : ℤ) + F.r 2 = a * b := by dsimp [a, b]; exact_mod_cast h2
      dsimp [l2]; linarith
    have hr3 : (F.r 3 : ℤ) = a * (a * b - l2) + l2 * b - l3 := by
      have : (F.l 3 : ℤ) + F.r 3 = a * F.r 2 + l2 * b := by dsimp [a, b, l2]; exact_mod_cast h3
      rw [hr2] at this; dsimp [l3]; linarith
    have hsz' : (F.size : ℤ) = a * F.r 3 + l2 * F.r 2 + l3 * b := by
      dsimp [a, b, l2, l3]; exact_mod_cast hsz
    rw [hsz', hr3, hr2]; ring
  have hdrop_l3 : (F.size : ℤ) ≤ a ^ 3 * b + (2 * b - a) * a * l2 - l2 ^ 2 := by
    have : 0 ≤ (a - b) * l3 := mul_nonneg (by linarith) hl3_nn
    linarith
  by_cases hskew : 2 * F.r 1 ≤ F.l 1
  · have hskewZ : 2 * b ≤ a := by dsimp [a, b]; exact_mod_cast hskew
    have ha_nn : 0 ≤ a := by linarith
    have hneg : (2 * b - a) * a * l2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha_nn) hl2_nn
    have hle_a3b : (F.size : ℤ) ≤ a ^ 3 * b := by nlinarith [sq_nonneg l2]
    have hle_nat : F.size ≤ (F.l 1) ^ 3 * F.r 1 := by dsimp [a, b] at hle_a3b; exact_mod_cast hle_a3b
    refine hle_nat.trans ?_
    have hqr : F.r 1 = q - F.l 1 := by omega
    rw [hqr]
    exact le_blackburnBound 4 q (F.l 1) hl1 (by omega)
  · by_cases ha1 : F.l 1 = 1
    · have hb1 : F.r 1 = 1 := by omega
      have hq2 : q = 2 := by omega
      have haZ : a = 1 := by dsimp [a]; exact_mod_cast ha1
      have hbZ : b = 1 := by dsimp [b]; exact_mod_cast hb1
      have hl2_le : l2 ≤ l2 ^ 2 := by
        rcases eq_or_lt_of_le hl2_nn with h0 | hpos
        · rw [← h0]; norm_num
        · have h1 : 1 ≤ l2 := by
            have : 1 ≤ F.l 2 := by
              have : (0 : ℤ) < F.l 2 := hpos
              omega
            dsimp [l2]; exact_mod_cast this
          nlinarith
      have hle1 : (F.size : ℤ) ≤ 1 := by rw [haZ, hbZ] at hdrop_l3; linarith
      have hnat1 : F.size ≤ 1 := by exact_mod_cast hle1
      subst hq2
      refine hnat1.trans ?_
      simpa using le_blackburnBound 4 2 1 (by omega) (by omega)
    · have ha2 : 2 ≤ F.l 1 := by omega
      have hquad : 4 * (F.size : ℤ) ≤ a ^ 2 * (a ^ 2 + 4 * b ^ 2) := by
        have hsq : 0 ≤ ((2 * b - a) * a - 2 * l2) ^ 2 := sq_nonneg _
        linarith
      let sNat : ℕ := (F.l 1 + 2 * F.r 1 + 1) / 2
      have hs1 : 1 ≤ sNat := by omega
      have hsq_lt : sNat < q := by omega
      suffices h4 : a ^ 2 * (a ^ 2 + 4 * b ^ 2) ≤
          4 * ((sNat : ℤ) ^ 3 * ((q : ℤ) - sNat)) by
        have hcomb' : (F.size : ℤ) ≤ (sNat : ℤ) ^ 3 * ((q : ℤ) - sNat) := by
          have := hquad.trans h4; linarith
        have hnat : F.size ≤ sNat ^ 3 * (q - sNat) := by
          have hsub : ((q - sNat : ℕ) : ℤ) = (q : ℤ) - sNat := Int.ofNat_sub (le_of_lt hsq_lt)
          rw [← hsub] at hcomb'; exact_mod_cast hcomb'
        exact hnat.trans (le_blackburnBound 4 q sNat hs1 hsq_lt)
      have hqZ : (q : ℤ) = a + b := by dsimp [a, b]; exact_mod_cast hsum.symm
      rw [hqZ]
      by_cases hev : F.l 1 % 2 = 0
      · let kNat : ℕ := F.l 1 / 2
        let d1 : ℤ := ((F.r 1 - (kNat + 1) : ℕ) : ℤ)
        let d2 : ℤ := ((2 * kNat - F.r 1 : ℕ) : ℤ)
        have hd1 : 0 ≤ d1 := Nat.cast_nonneg _
        have hd2 : 0 ≤ d2 := Nat.cast_nonneg _
        have ha_eq : a = 2 * (d1 + d2 + 1) := by dsimp [a, d1, d2, kNat]; omega
        have hb_eq : b = 2 * d1 + d2 + 2 := by dsimp [b, d1, d2, kNat]; omega
        have hs_eq : (sNat : ℤ) = (d1 + d2 + 1) + (2 * d1 + d2 + 2) := by
          dsimp [sNat, d1, d2, kNat]; omega
        suffices hdiff : 0 ≤ 4 * (sNat : ℤ) ^ 3 * (a + b - sNat) - a ^ 2 * (a ^ 2 + 4 * b ^ 2) by
          linarith
        rw [ha_eq, hb_eq, hs_eq]
        have hid : 4 * ((d1 + d2 + 1) + (2 * d1 + d2 + 2)) ^ 3 *
              (2 * (d1 + d2 + 1) + (2 * d1 + d2 + 2) - ((d1 + d2 + 1) + (2 * d1 + d2 + 2))) -
            (2 * (d1 + d2 + 1)) ^ 2 * ((2 * (d1 + d2 + 1)) ^ 2 + 4 * (2 * d1 + d2 + 2) ^ 2) =
            28 + d2 * (68 + d2 * (56 + d2 * (16))) + d1 * (112 + d2 * (204 + d2 * (112 + d2 * (16))) + d1 * (168 + d2 * (204 + d2 * (56)) + d1 * (112 + d2 * (68) + d1 * (28)))) := by ring
        rw [hid]; positivity
      · let kNat : ℕ := F.l 1 / 2
        let d1Nat : ℕ := F.r 1 - (kNat + 1)
        let d2Nat : ℕ := 2 * kNat + 1 - F.r 1
        suffices hdiff : 0 ≤ 4 * (sNat : ℤ) ^ 3 * (a + b - sNat) - a ^ 2 * (a ^ 2 + 4 * b ^ 2) by
          linarith
        by_cases hd1_pos : 1 ≤ d1Nat
        · let u0 : ℤ := ((d1Nat - 1 : ℕ) : ℤ)
          let d2 : ℤ := (d2Nat : ℤ)
          have hu0 : 0 ≤ u0 := Nat.cast_nonneg _
          have hd2 : 0 ≤ d2 := Nat.cast_nonneg _
          have ha_eq : a = 2 * ((u0 + 1) + d2) + 1 := by
            dsimp [a, u0, d2, d1Nat, d2Nat, kNat]; omega
          have hb_eq : b = 2 * (u0 + 1) + d2 + 1 := by
            dsimp [b, u0, d2, d1Nat, d2Nat, kNat]; omega
          have hs_eq : (sNat : ℤ) = ((u0 + 1) + d2) + 1 + (2 * (u0 + 1) + d2 + 1) := by
            dsimp [sNat, u0, d2, d1Nat, d2Nat, kNat]; omega
          rw [ha_eq, hb_eq, hs_eq]
          have hid : 4 * (((u0 + 1) + d2) + 1 + (2 * (u0 + 1) + d2 + 1)) ^ 3 *
                ((2 * ((u0 + 1) + d2) + 1) + (2 * (u0 + 1) + d2 + 1) -
                  (((u0 + 1) + d2) + 1 + (2 * (u0 + 1) + d2 + 1))) -
              (2 * ((u0 + 1) + d2) + 1) ^ 2 *
                ((2 * ((u0 + 1) + d2) + 1) ^ 2 + 4 * (2 * (u0 + 1) + d2 + 1) ^ 2) =
              95 + d2 * (236 + d2 * (156 + d2 * (32))) + u0 * (320 + d2 * (492 + d2 * (192 + d2 * (16))) + u0 * (360 + d2 * (324 + d2 * (56)) + u0 * (168 + d2 * (68) + u0 * (28)))) := by ring
          rw [hid]; positivity
        · have hd1_zero : d1Nat = 0 := by omega
          let u0 : ℤ := ((d2Nat - 1 : ℕ) : ℤ)
          have hu0 : 0 ≤ u0 := Nat.cast_nonneg _
          have ha_eq : a = 2 * (u0 + 1) + 1 := by
            dsimp [a, u0, d1Nat, d2Nat, kNat] at hd1_zero ⊢; omega
          have hb_eq : b = (u0 + 1) + 1 := by
            dsimp [b, u0, d1Nat, d2Nat, kNat] at hd1_zero ⊢; omega
          have hs_eq : (sNat : ℤ) = (u0 + 1) + 1 + ((u0 + 1) + 1) := by
            dsimp [sNat, u0, d1Nat, d2Nat, kNat] at hd1_zero ⊢; omega
          rw [ha_eq, hb_eq, hs_eq]
          have hid : 4 * ((u0 + 1) + 1 + ((u0 + 1) + 1)) ^ 3 *
                ((2 * (u0 + 1) + 1) + ((u0 + 1) + 1) - ((u0 + 1) + 1 + ((u0 + 1) + 1))) -
              (2 * (u0 + 1) + 1) ^ 2 *
                ((2 * (u0 + 1) + 1) ^ 2 + 4 * ((u0 + 1) + 1) ^ 2) =
              31 + u0 * (88 + u0 * (68 + u0 * (16))) := by ring
          rw [hid]; positivity

theorem maxNonOverlappingCard_eq_blackburnBound_of_le_four {q n : ℕ}
    (hq : 2 ≤ q) (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    maxNonOverlappingCard q n = blackburnBound n q := by
  have : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl
  · exact maxNonOverlappingCard_two_eq_blackburnBound hq
  · exact maxNonOverlappingCard_three_eq_blackburnBound hq
  · exact maxNonOverlappingCard_four_eq_blackburnBound hq

def singleWordShiftR (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => b
  | 2 => a * b - 1
  | k + 3 => a * singleWordShiftR a b (k + 2) + singleWordShiftR a b (k + 1)

def singleWordShiftL (a : ℕ) : ℕ → ℕ
  | 1 => a
  | 2 => 1
  | _ => 0

private lemma sum_singleWordShift {a b i : ℕ} (hi : 3 ≤ i) :
    ∑ j ∈ Finset.Icc 1 (i - 1), singleWordShiftL a j * singleWordShiftR a b (i - j) =
      singleWordShiftR a b i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
  have hsplit : Finset.Icc 1 (k + 3 - 1) = insert 1 (insert 2 (Finset.Icc 3 (k + 2))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hzero : ∑ x ∈ Finset.Icc 3 (k + 2),
      singleWordShiftL a x * singleWordShiftR a b (k + 3 - x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx3 : 3 ≤ x := (Finset.mem_Icc.mp hx).1
    obtain ⟨m, rfl⟩ : ∃ m, x = m + 3 := ⟨x - 3, by omega⟩
    simp [singleWordShiftL]
  rw [hzero, Nat.add_zero]
  simp [singleWordShiftL, singleWordShiftR]

def singleWordShiftProfile (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (_hn : 3 ≤ n) :
    FeasibleProfile (a + b) n where
  l := singleWordShiftL a
  r := singleWordShiftR a b
  l1_pos := by simpa [singleWordShiftL] using ha
  r1_pos := by simpa [singleWordShiftR] using hb
  level1_sum := by simp [singleWordShiftL, singleWordShiftR]
  level_step := by
    intro i hi2 _
    by_cases hi_eq2 : i = 2
    · subst hi_eq2
      rw [sum_Icc_one_one]
      change singleWordShiftL a 2 + singleWordShiftR a b 2 =
        singleWordShiftL a 1 * singleWordShiftR a b 1
      simp only [singleWordShiftL, singleWordShiftR]
      have hab : 1 ≤ a * b := by simpa using Nat.mul_le_mul ha hb
      omega
    · have hi3 : 3 ≤ i := by omega
      rw [sum_singleWordShift hi3]
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
      simp [singleWordShiftL]

lemma size_singleWordShiftProfile (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 3 ≤ n) :
    (singleWordShiftProfile a b n ha hb hn).size = singleWordShiftR a b n := by
  unfold FeasibleProfile.size singleWordShiftProfile
  exact sum_singleWordShift hn

private lemma pow_succ_ge_two_term (s m : ℕ) (hm : 1 ≤ m) :
    s ^ m + m * s ^ (m - 1) ≤ (s + 1) ^ m := by
  induction' m with k ih
  · omega
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      calc
        s ^ (k + 1) + (k + 1) * s ^ k
          = (s ^ k + k * s ^ (k - 1)) * s + s ^ k := by
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              simp only [Nat.add_sub_cancel, pow_succ]; ring
        _ ≤ (s ^ k + k * s ^ (k - 1)) * s + (s ^ k + k * s ^ (k - 1)) := by omega
        _ = (s ^ k + k * s ^ (k - 1)) * (s + 1) := by ring
        _ ≤ (s + 1) ^ k * (s + 1) := Nat.mul_le_mul_right (s + 1) (ih hk1)
        _ = (s + 1) ^ (k + 1) := by rw [pow_succ]

private lemma pow_succ_upper_ind (s N : ℤ) (hs : 1 ≤ s) (m : ℕ) (hm1 : 1 ≤ m)
    (hmN : (m : ℤ) ≤ N + 2) :
    (2 * s - N) * (s + 1) ^ m ≤
      s ^ (m - 1) * ((s + m) * (2 * s - N) + (m : ℤ) * ((m : ℤ) - 1)) := by
  induction' m with k ih
  · omega
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, sub_self,
        mul_zero, add_zero, one_mul]
      linarith
    · have hk1 : 1 ≤ k := by omega
      have hkN : (k : ℤ) ≤ N + 2 := by
        have : (k : ℤ) + 1 ≤ N + 2 := by exact_mod_cast hmN
        linarith
      have hstep := ih hk1 hkN
      have hmul : (2 * s - N) * (s + 1) ^ (k + 1) ≤
          (s + 1) * (s ^ (k - 1) * ((s + k) * (2 * s - N) + (k : ℤ) * ((k : ℤ) - 1))) := by
        calc
          (2 * s - N) * (s + 1) ^ (k + 1)
            = (s + 1) * ((2 * s - N) * (s + 1) ^ k) := by rw [pow_succ]; ring
          _ ≤ (s + 1) * (s ^ (k - 1) * ((s + k) * (2 * s - N) + (k : ℤ) * ((k : ℤ) - 1))) :=
              mul_le_mul_of_nonneg_left hstep (by linarith)
      refine hmul.trans ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      have hdiff : s ^ j * s *
            ((s + ((j : ℤ) + 1 + 1)) * (2 * s - N) + ((j : ℤ) + 1 + 1) * ((j : ℤ) + 1 + 1 - 1)) -
          (s + 1) * (s ^ j * ((s + ((j : ℤ) + 1)) * (2 * s - N) +
            ((j : ℤ) + 1) * ((j : ℤ) + 1 - 1))) =
          s ^ j * (((j : ℤ) + 1) * (N - (j : ℤ))) := by ring
      have hnn : 0 ≤ s ^ j * (((j : ℤ) + 1) * (N - (j : ℤ))) := by
        apply mul_nonneg (pow_nonneg (by linarith) _)
        apply mul_nonneg (by positivity)
        have : ((j + 1 + 1 : ℕ) : ℤ) ≤ N + 2 := hmN
        push_cast at this; linarith
      linarith

theorem blackburnBound_at_pred_threshold_eq {n : ℕ} (hn : 5 ≤ n) :
    let b := n / 2 - 1
    let a := (n - 2) * b - 1
    blackburnBound n (blackburnThreshold n - 1) = a ^ (n - 1) * b := by
  dsimp only
  set b : ℕ := n / 2 - 1
  set a : ℕ := (n - 2) * b - 1
  set qStar : ℕ := blackburnThreshold n - 1
  have hqStar_def : qStar = n * (n / 2 - 2) + (n + 1) / 2 := by
    dsimp [qStar]; rw [blackburnThreshold_of_ge_five hn]; omega
  have hb_pos : 1 ≤ b := by dsimp [b]; omega
  have ha_eq : a + 1 = (n - 2) * b := by
    have : 3 ≤ (n - 2) * b := by simpa using Nat.mul_le_mul (by omega : 3 ≤ n - 2) hb_pos
    dsimp [a]; omega
  have hq_eq : qStar = a + b := by
    have hnb : n * b = n * (n / 2 - 2) + n := by
      rcases eq_or_lt_of_le hn with rfl | hn6
      · decide
      · have h1 : n / 2 - 1 = (n / 2 - 2) + 1 := by omega
        dsimp [b]; rw [h1, Nat.mul_add, Nat.mul_one]
    have hqb : qStar + (b + 1) = n * b := by rw [hqStar_def, hnb]; dsimp [b]; omega
    have hsplit_nb : n * b = (n - 2) * b + 2 * b := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this, Nat.add_mul]
    omega
  have ha_pos : 2 ≤ a := by
    have : 3 ≤ (n - 2) * b := by simpa using Nat.mul_le_mul (by omega : 3 ≤ n - 2) hb_pos
    omega
  apply le_antisymm
  · rw [blackburnBound_le_iff]
    intro s hs1 hsq
    by_cases hsa : s ≤ a
    · have hup : ∀ d : ℕ, d ≤ a - 1 →
          (a - d) ^ (n - 1) * (qStar - (a - d)) ≤ a ^ (n - 1) * b := by
        intro d
        induction' d with d ih
        · intro _; simp [hq_eq]
        · intro hd
          have hsucc : a - (d + 1) + 1 = a - d := by omega
          refine le_trans ?_ (ih (by omega))
          rw [← hsucc]
          set u := a - (d + 1)
          have hu_le : u + 2 ≤ (n - 2) * b := by omega
          have hpow := pow_succ_ge_two_term u (n - 1) (by omega)
          calc
            u ^ (n - 1) * (qStar - u)
              = u ^ (n - 2) * (u * (qStar - u)) := by
                  have h1 : n - 1 = (n - 2) + 1 := by omega
                  rw [h1, pow_succ]; ring
            _ ≤ u ^ (n - 2) * ((u + (n - 1)) * (qStar - (u + 1))) := by
                  apply Nat.mul_le_mul_left
                  have hsub1 : qStar - u = (qStar - (u + 1)) + 1 := by omega
                  rw [hsub1]
                  have hlin : u ≤ (n - 1) * (qStar - (u + 1)) := by
                    have hq1 : qStar + 1 = (n - 1) * b := by
                      have : (n - 2) * b + b = (n - 1) * b := by
                        have hsub : n - 1 = (n - 2) + 1 := by omega
                        rw [hsub, Nat.add_mul, Nat.one_mul]
                      omega
                    zify [(by omega : u + 1 ≤ qStar), (by omega : 1 ≤ n)]
                    have hq1Z : (qStar : ℤ) + 1 = ((n : ℤ) - 1) * (b : ℤ) := by
                      zify [(by omega : 1 ≤ n)] at hq1; linarith
                    have huZ : (u : ℤ) + 2 ≤ ((n : ℤ) - 2) * (b : ℤ) := by
                      zify [(by omega : 2 ≤ n)] at hu_le; linarith
                    have hbZ1 : (1 : ℤ) ≤ b := by exact_mod_cast hb_pos
                    have hnZ5 : (5 : ℤ) ≤ n := by exact_mod_cast hn
                    nlinarith
                  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
                  omega
            _ = (u ^ (n - 1) + (n - 1) * u ^ (n - 2)) * (qStar - (u + 1)) := by
                  have h1 : n - 1 = (n - 2) + 1 := by omega
                  (conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega])
                  (conv_rhs => rw [h1, pow_succ])
                  ring
            _ ≤ (u + 1) ^ (n - 1) * (qStar - (u + 1)) := by
                  have h2 : n - 1 - 1 = n - 2 := by omega
                  rw [← h2]; exact Nat.mul_le_mul_right _ hpow
      have hsd : a - (a - s) = s := by omega
      simpa [hsd] using hup (a - s) (by omega)
    · have hb2 : 2 ≤ b := by omega
      have hdown : ∀ k : ℕ, a + k < qStar →
          (a + k) ^ (n - 1) * (qStar - (a + k)) ≤ a ^ (n - 1) * b := by
        intro k
        induction' k with k ih
        · intro _; simp [hq_eq]
        · intro hlt
          refine le_trans ?_ (ih (by omega))
          set u := a + k
          set r := qStar - u
          have hr2 : 2 ≤ r := by dsimp [r, u]; omega
          have hrb : r ≤ b := by dsimp [r, u]; omega
          have hrem_succ : qStar - (u + 1) = r - 1 := by dsimp [r, u]; omega
          rw [← Nat.add_assoc, hrem_succ]
          change (u + 1) ^ (n - 1) * (r - 1) ≤ u ^ (n - 1) * r
          zify [(by omega : 1 ≤ r)]
          have hu_pos : 1 ≤ (u : ℤ) := by
            have : 1 ≤ u := by dsimp [u]; omega
            exact_mod_cast this
          set NZ : ℤ := ((n - 3 : ℕ) : ℤ)
          have hD_pos : 0 < 2 * (u : ℤ) - NZ := by
            have : n - 3 < 2 * u := by
              have : (n - 2) * 2 ≤ (n - 2) * b := Nat.mul_le_mul_left _ hb2
              dsimp [u]; omega
            dsimp [NZ]; omega
          suffices hmulD : (2 * (u : ℤ) - NZ) * (((u : ℤ) + 1) ^ (n - 1) * ((r : ℤ) - 1)) ≤
              (2 * (u : ℤ) - NZ) * ((u : ℤ) ^ (n - 1) * (r : ℤ)) by
            exact le_of_mul_le_mul_left hmulD hD_pos
          have hind := pow_succ_upper_ind (u : ℤ) NZ hu_pos (n - 1) (by omega)
            (by dsimp [NZ]; omega)
          have hstep1 : (2 * (u : ℤ) - NZ) * (((u : ℤ) + 1) ^ (n - 1) * ((r : ℤ) - 1)) ≤
              (u : ℤ) ^ (n - 2) * (((u : ℤ) + ((n - 1 : ℕ) : ℤ)) * (2 * (u : ℤ) - NZ) +
                ((n - 1 : ℕ) : ℤ) * (((n - 1 : ℕ) : ℤ) - 1)) * ((r : ℤ) - 1) := by
            have hsub2 : n - 1 - 1 = n - 2 := by omega
            rw [hsub2] at hind
            calc
              (2 * (u : ℤ) - NZ) * (((u : ℤ) + 1) ^ (n - 1) * ((r : ℤ) - 1))
                = ((2 * (u : ℤ) - NZ) * ((u : ℤ) + 1) ^ (n - 1)) * ((r : ℤ) - 1) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hind (by omega)
          refine hstep1.trans ?_
          have hpow_split : (u : ℤ) ^ (n - 1) = (u : ℤ) ^ (n - 2) * (u : ℤ) := by
            have : n - 1 = (n - 2) + 1 := by omega
            rw [this, pow_succ]
          rw [hpow_split]
          have hgoal_rew : (2 * (u : ℤ) - NZ) * ((u : ℤ) ^ (n - 2) * (u : ℤ) * (r : ℤ)) =
              (u : ℤ) ^ (n - 2) * ((u : ℤ) * (2 * (u : ℤ) - NZ) * (r : ℤ)) := by ring
          rw [hgoal_rew, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
          let dr : ℤ := ((r - 2 : ℕ) : ℤ)
          let ur : ℤ := ((b - r : ℕ) : ℤ)
          have hdr : 0 ≤ dr := Nat.cast_nonneg _
          have hur : 0 ≤ ur := Nat.cast_nonneg _
          have hrZ : (r : ℤ) = 2 + dr := by dsimp [dr]; omega
          have hbZ : (b : ℤ) = 2 + dr + ur := by dsimp [dr, ur]; omega
          have huZ : (u : ℤ) = ((n - 1 : ℕ) : ℤ) * (b : ℤ) - 1 - (r : ℤ) := by
            have hq1 : qStar + 1 = (n - 1) * b := by
              have : (n - 2) * b + b = (n - 1) * b := by
                have hsub : n - 1 = (n - 2) + 1 := by omega
                rw [hsub, Nat.add_mul, Nat.one_mul]
              omega
            have hur_sum : u + r = qStar := by dsimp [r]; omega
            zify at hq1 hur_sum; linarith
          suffices hdiff : 0 ≤ (u : ℤ) * (2 * (u : ℤ) - NZ) * (r : ℤ) -
              (((u : ℤ) + ((n - 1 : ℕ) : ℤ)) * (2 * (u : ℤ) - NZ) +
                ((n - 1 : ℕ) : ℤ) * (((n - 1 : ℕ) : ℤ) - 1)) * ((r : ℤ) - 1) by
            linarith
          by_cases hpar : n % 2 = 0
          · have hn1Z : ((n - 1 : ℕ) : ℤ) = 2 * (3 + dr + ur) - 1 := by
              dsimp [dr, ur, b] at hbZ ⊢; omega
            have hNZ : NZ = 2 * (3 + dr + ur) - 3 := by
              dsimp [NZ, dr, ur, b] at hbZ ⊢; omega
            rw [huZ, hn1Z, hNZ, hbZ, hrZ]
            have hid : ((2 * (3 + dr + ur) - 1) * (2 + dr + ur) - 1 - (2 + dr)) *
                  (2 * ((2 * (3 + dr + ur) - 1) * (2 + dr + ur) - 1 - (2 + dr)) -
                    (2 * (3 + dr + ur) - 3)) * (2 + dr) -
                ((((2 * (3 + dr + ur) - 1) * (2 + dr + ur) - 1 - (2 + dr)) +
                    (2 * (3 + dr + ur) - 1)) *
                  (2 * ((2 * (3 + dr + ur) - 1) * (2 + dr + ur) - 1 - (2 + dr)) -
                    (2 * (3 + dr + ur) - 3)) +
                  (2 * (3 + dr + ur) - 1) * ((2 * (3 + dr + ur) - 1) - 1)) *
                  ((2 + dr) - 1) = 2 + ur * (91 + ur * (138 + ur * (60 + ur * (8)))) + dr * (1 + ur * (126 + ur * (116 + ur * (24))) + dr * (ur * (56 + ur * (24)) + dr * (ur * (8)))) := by ring
            rw [hid]; positivity
          · have hn1Z : ((n - 1 : ℕ) : ℤ) = 2 * (3 + dr + ur) := by
              dsimp [dr, ur, b] at hbZ ⊢; omega
            have hNZ : NZ = 2 * (3 + dr + ur) - 2 := by
              dsimp [NZ, dr, ur, b] at hbZ ⊢; omega
            rw [huZ, hn1Z, hNZ, hbZ, hrZ]
            have hid : (2 * (3 + dr + ur) * (2 + dr + ur) - 1 - (2 + dr)) *
                  (2 * (2 * (3 + dr + ur) * (2 + dr + ur) - 1 - (2 + dr)) -
                    (2 * (3 + dr + ur) - 2)) * (2 + dr) -
                (((2 * (3 + dr + ur) * (2 + dr + ur) - 1 - (2 + dr)) + 2 * (3 + dr + ur)) *
                  (2 * (2 * (3 + dr + ur) * (2 + dr + ur) - 1 - (2 + dr)) -
                    (2 * (3 + dr + ur) - 2)) +
                  2 * (3 + dr + ur) * (2 * (3 + dr + ur) - 1)) *
                  ((2 + dr) - 1) = 12 + ur * (144 + ur * (180 + ur * (68 + ur * (8)))) + dr * (10 + ur * (168 + ur * (132 + ur * (24))) + dr * (2 + ur * (64 + ur * (24)) + dr * (ur * (8)))) := by ring
            rw [hid]; positivity
      have hsk : a + (s - a) = s := by omega
      simpa [hsk] using hdown (s - a) (by omega)
  · have hsub : qStar - a = b := by omega
    rw [← hsub]
    exact le_blackburnBound n qStar a (by omega) (by omega)

theorem maxNonOverlappingCard_gt_blackburnBound_at_pred_threshold {n : ℕ} (hn : 5 ≤ n) :
    blackburnBound n (blackburnThreshold n - 1) <
      maxNonOverlappingCard (blackburnThreshold n - 1) n := by
  rw [blackburnBound_at_pred_threshold_eq hn]
  set b : ℕ := n / 2 - 1
  set a : ℕ := (n - 2) * b - 1
  set qStar : ℕ := blackburnThreshold n - 1
  have hb_pos : 1 ≤ b := by dsimp [b]; omega
  have ha_pos : 2 ≤ a := by
    have : 3 ≤ (n - 2) * b := by simpa using Nat.mul_le_mul (by omega : 3 ≤ n - 2) hb_pos
    dsimp [a]; omega
  have ha_one : 1 ≤ a := by omega
  have hq_eq : a + b = qStar := by
    have hqStar_def : qStar = n * (n / 2 - 2) + (n + 1) / 2 := by
      dsimp [qStar]; rw [blackburnThreshold_of_ge_five hn]; omega
    have hnb : n * b = n * (n / 2 - 2) + n := by
      rcases eq_or_lt_of_le hn with rfl | hn6
      · decide
      · have h1 : n / 2 - 1 = (n / 2 - 2) + 1 := by omega
        dsimp [b]; rw [h1, Nat.mul_add, Nat.mul_one]
    have hqb : qStar + (b + 1) = n * b := by rw [hqStar_def, hnb]; dsimp [b]; omega
    have ha1 : a + 1 = (n - 2) * b := by
      have : 3 ≤ (n - 2) * b := by simpa using Nat.mul_le_mul (by omega : 3 ≤ n - 2) hb_pos
      dsimp [a]; omega
    have hsplit_nb : n * b = (n - 2) * b + 2 * b := by
      have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this, Nat.add_mul]
    omega
  obtain ⟨C, hC, hcard⟩ := exists_code_of_feasibleProfile (by omega : 2 ≤ n)
    (hq_eq ▸ singleWordShiftProfile a b n ha_one hb_pos (by omega))
  refine lt_of_lt_of_le ?_ (card_le_maxNonOverlappingCard hC)
  have hcast_gen : ∀ (q' : ℕ) (h : a + b = q'),
      (h ▸ singleWordShiftProfile a b n ha_one hb_pos (by omega)).size =
      (singleWordShiftProfile a b n ha_one hb_pos (by omega)).size := by
    rintro _ rfl; rfl
  have hcard_eq : C.card = singleWordShiftR a b n := by
    rw [hcard, hcast_gen qStar hq_eq, size_singleWordShiftProfile]
  rw [hcard_eq]
  rcases eq_or_lt_of_le hn with rfl | hn6
  · decide
  · have hb2 : 2 ≤ b := by dsimp [b]; omega
    let d : ℕ → ℤ := fun s => (singleWordShiftR a b s : ℤ) - (a : ℤ) ^ (s - 1) * (b : ℤ)
    have hd_rec : ∀ s : ℕ, 3 ≤ s →
        d s = (a : ℤ) * d (s - 1) + (singleWordShiftR a b (s - 2) : ℤ) := by
      intro s hs3
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
      dsimp [d]
      simp only [singleWordShiftR]
      have hpow : (a : ℤ) ^ (k + 2) = (a : ℤ) * (a : ℤ) ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
      have hsub3 : k + 3 - 2 = k + 1 := by omega
      rw [hsub3, hpow]; push_cast; ring
    have hd_lb0 : ∀ s : ℕ, 2 ≤ s → -(a : ℤ) ^ (s - 2) ≤ d s := by
      intro s
      induction' s with s ih
      · intro h; omega
      · intro hs2
        by_cases hs_eq : s + 1 = 2
        · have hs1 : s = 1 := by omega
          subst hs1; dsimp [d, singleWordShiftR]
          simp only [pow_zero, pow_one]
          have hab1 : 1 ≤ a * b := by simpa using Nat.mul_le_mul ha_one hb_pos
          zify [hab1]; linarith
        · rw [hd_rec (s + 1) (by omega)]
          simp only [Nat.add_sub_cancel]
          have hprev := ih (by omega)
          have hmul : -(a : ℤ) ^ (s - 1) ≤ (a : ℤ) * d s := by
            have : (a : ℤ) ^ (s - 1) = (a : ℤ) * (a : ℤ) ^ (s - 2) := by
              have : s - 1 = (s - 2) + 1 := by omega
              rw [this, pow_succ]; ring
            rw [this]; nlinarith
          have hnn : (0 : ℤ) ≤ singleWordShiftR a b (s + 1 - 2) := Nat.cast_nonneg _
          have hsub : s + 1 - 2 = s - 1 := by omega
          rw [hsub]; linarith
    have hd_lb1 : ∀ s : ℕ, 4 ≤ s →
        (a : ℤ) ^ (s - 4) * ((a : ℤ) * (((s - 2 : ℕ) : ℤ) * b - a) - ((s - 3 : ℕ) : ℤ)) ≤ d s := by
      intro s
      induction' s with s ih
      · intro h; omega
      · intro hs4
        by_cases hs_eq : s + 1 = 4
        · have hs3 : s = 3 := by omega
          subst hs3; dsimp [d, singleWordShiftR]
          have hab1 : 1 ≤ a * b := by simpa using Nat.mul_le_mul ha_one hb_pos
          zify [hab1]; ring_nf; linarith
        · rw [hd_rec (s + 1) (by omega)]
          simp only [Nat.add_sub_cancel]
          have hr_decomp : (singleWordShiftR a b (s + 1 - 2) : ℤ) =
              (a : ℤ) ^ (s - 2) * (b : ℤ) + d (s - 1) := by
            have h1 : s + 1 - 2 = s - 1 := by omega
            have h2 : s - 1 - 1 = s - 2 := by omega
            dsimp [d]; rw [h1, h2]; ring
          rw [hr_decomp]
          have h1 := ih (by omega)
          have h2 := hd_lb0 (s - 1) (by omega)
          have hsub3 : s - 1 - 2 = s - 3 := by omega
          rw [hsub3] at h2
          have hmul1 : (a : ℤ) ^ (s - 3) *
              ((a : ℤ) * (((s - 2 : ℕ) : ℤ) * b - a) - ((s - 3 : ℕ) : ℤ)) ≤ (a : ℤ) * d s := by
            have hp : (a : ℤ) ^ (s - 3) = (a : ℤ) * (a : ℤ) ^ (s - 4) := by
              have : s - 3 = (s - 4) + 1 := by omega
              rw [this, pow_succ]; ring
            rw [hp, mul_assoc]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hpow2 : (a : ℤ) ^ (s - 2) = (a : ℤ) ^ (s - 3) * (a : ℤ) := by
            have : s - 2 = (s - 3) + 1 := by omega
            rw [this, pow_succ]
          have hsub_a : s + 1 - 4 = s - 3 := by omega
          have hsub_b : ((s + 1 - 2 : ℕ) : ℤ) = ((s - 2 : ℕ) : ℤ) + 1 := by omega
          have hsub_c : ((s + 1 - 3 : ℕ) : ℤ) = ((s - 3 : ℕ) : ℤ) + 1 := by omega
          rw [hsub_a, hsub_b, hsub_c]
          rw [hpow2] at *
          linarith
    have hdn := hd_lb1 n (by omega)
    have hgap1 : ((n - 2 : ℕ) : ℤ) * b - a = 1 := by
      have : a + 1 = (n - 2) * b := by
        have : 3 ≤ (n - 2) * b := by simpa using Nat.mul_le_mul (by omega : 3 ≤ n - 2) hb_pos
        dsimp [a]; omega
      zify at this; linarith
    have ha_gt : ((n - 3 : ℕ) : ℤ) < a := by
      have : n - 3 < a := by
        have : (n - 2) * 2 ≤ (n - 2) * b := Nat.mul_le_mul_left _ hb2
        dsimp [a]; omega
      exact_mod_cast this
    have hd_pos : 0 < d n := by
      rw [hgap1, mul_one] at hdn
      have hpow_pos : 0 < (a : ℤ) ^ (n - 4) := pow_pos (by omega) _
      nlinarith
    dsimp [d] at hd_pos
    have : ((a ^ (n - 1) * b : ℕ) : ℤ) < (singleWordShiftR a b n : ℤ) := by
      push_cast; linarith
    exact_mod_cast this

def cumS {q n : ℕ} (F : FeasibleProfile q n) : ℕ → ℤ
  | 0 => 0
  | 1 => (F.r 1 : ℤ) - (F.l 1 : ℤ)
  | u + 2 => (F.l 1 : ℤ) * cumS F (u + 1) + (F.r (u + 2) : ℤ)

def cumT {q n : ℕ} (F : FeasibleProfile q n) : ℕ → ℤ
  | 0 => -1
  | u + 1 => (F.l 1 : ℤ) * cumT F u + cumS F (u + 1)

private lemma sum_Icc_two_split_first {α : Type*} [AddCommMonoid α] (m : ℕ) (hm : 2 ≤ m)
    (g : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 m, g k = g 1 + ∑ k ∈ Finset.Icc 2 m, g k := by
  have h : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]

private lemma sum_Icc_two_split_last {α : Type*} [AddCommMonoid α] (m : ℕ) (hm : 2 ≤ m)
    (g : ℕ → α) :
    ∑ k ∈ Finset.Icc 2 m, g k = (∑ k ∈ Finset.Icc 2 (m - 1), g k) + g m := by
  have h : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp; omega), add_comm]

lemma r_sub_pow_eq_sum_cumS {q n : ℕ} (F : FeasibleProfile q n) :
    ∀ s : ℕ, 1 ≤ s → s ≤ n - 1 →
      (F.r s : ℤ) - (F.l 1 : ℤ) ^ (s - 1) * (F.r 1 : ℤ) =
        -(if 2 ≤ s then (F.l s : ℤ) else 0) +
          ∑ k ∈ Finset.Icc 2 (s - 1), (F.l k : ℤ) * cumS F (s - k) := by
  intro s
  induction' s with s ih
  · intro h; omega
  · intro hs1 hsn
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hs_ge1 : 1 ≤ s := by omega
      have hstep := F.level_step (s + 1) (by omega) hsn
      have hstepZ : (F.l (s + 1) : ℤ) + (F.r (s + 1) : ℤ) =
          ∑ k ∈ Finset.Icc 1 s, (F.l k : ℤ) * (F.r (s + 1 - k) : ℤ) := by
        simpa using congrArg (Nat.cast : ℕ → ℤ) hstep
      by_cases hs_eq1 : s = 1
      · subst hs_eq1
        rw [sum_Icc_one_one] at hstepZ
        have h21 : 1 + 1 - 1 = 1 := rfl
        have h22 : 2 ≤ 1 + 1 := by omega
        rw [h21] at hstepZ ⊢
        simp only [h22, ↓reduceIte, pow_one]
        have hempty : Finset.Icc 2 1 = ∅ := by decide
        rw [hempty, Finset.sum_empty]
        linarith
      · have hs2 : 2 ≤ s := by omega
        rw [sum_Icc_two_split_first s hs2] at hstepZ
        simp only [Nat.add_sub_cancel] at hstepZ
        have hprev := ih hs_ge1 (by omega)
        simp only [hs2, ↓reduceIte] at hprev
        have hr_s : (F.r s : ℤ) = (F.l 1 : ℤ) ^ (s - 1) * (F.r 1 : ℤ) - (F.l s : ℤ) +
            ∑ k ∈ Finset.Icc 2 (s - 1), (F.l k : ℤ) * cumS F (s - k) := by linarith
        rw [sum_Icc_two_split_last s hs2] at hstepZ
        have hpow : (F.l 1 : ℤ) * ((F.l 1 : ℤ) ^ (s - 1) * (F.r 1 : ℤ)) =
            (F.l 1 : ℤ) ^ s * (F.r 1 : ℤ) := by
          have : s = (s - 1) + 1 := by omega
          (conv_rhs => rw [this, pow_succ])
          ring
        have hcomb : (F.l 1 : ℤ) * (∑ k ∈ Finset.Icc 2 (s - 1), (F.l k : ℤ) * cumS F (s - k)) +
            ∑ k ∈ Finset.Icc 2 (s - 1), (F.l k : ℤ) * (F.r (s + 1 - k) : ℤ) =
            ∑ k ∈ Finset.Icc 2 (s - 1), (F.l k : ℤ) * cumS F (s + 1 - k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨_, hks⟩
          obtain ⟨u, hu⟩ : ∃ u, s - k = u + 1 := ⟨s - k - 1, by omega⟩
          have hu2 : s + 1 - k = u + 2 := by omega
          rw [hu, hu2, cumS]; ring
        have hlast : -(F.l 1 : ℤ) * (F.l s : ℤ) + (F.l s : ℤ) * (F.r (s + 1 - s) : ℤ) =
            (F.l s : ℤ) * cumS F (s + 1 - s) := by
          have h1 : s + 1 - s = 1 := by omega
          rw [h1, cumS]; ring
        have h2s1 : 2 ≤ s + 1 := by omega
        simp only [h2s1, ↓reduceIte, Nat.add_sub_cancel]
        rw [sum_Icc_two_split_last s hs2]
        rw [hr_s] at hstepZ
        linarith

lemma size_sub_pow_eq_sum_cumS {q n : ℕ} (hn : 3 ≤ n) (F : FeasibleProfile q n) :
    (F.size : ℤ) - (F.l 1 : ℤ) ^ (n - 1) * (F.r 1 : ℤ) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (F.l k : ℤ) * cumS F (n - k) := by
  have hszZ : (F.size : ℤ) = ∑ k ∈ Finset.Icc 1 (n - 1), (F.l k : ℤ) * (F.r (n - k) : ℤ) := by
    unfold FeasibleProfile.size; push_cast; rfl
  rw [sum_Icc_two_split_first (n - 1) (by omega)] at hszZ
  have hprev := r_sub_pow_eq_sum_cumS F (n - 1) (by omega) (le_refl _)
  have hn2 : 2 ≤ n - 1 := by omega
  simp only [hn2, ↓reduceIte] at hprev
  have hr_last : (F.r (n - 1) : ℤ) = (F.l 1 : ℤ) ^ (n - 2) * (F.r 1 : ℤ) - (F.l (n - 1) : ℤ) +
      ∑ k ∈ Finset.Icc 2 (n - 2), (F.l k : ℤ) * cumS F (n - 1 - k) := by
    have : n - 1 - 1 = n - 2 := by omega
    rw [this] at hprev; linarith
  have hfirst : (F.l 1 : ℤ) * (F.r (n - 1) : ℤ) =
      (F.l 1 : ℤ) ^ (n - 1) * (F.r 1 : ℤ) - (F.l 1 : ℤ) * (F.l (n - 1) : ℤ) +
      (F.l 1 : ℤ) * ∑ k ∈ Finset.Icc 2 (n - 2), (F.l k : ℤ) * cumS F (n - 1 - k) := by
    rw [hr_last]
    have hp : (F.l 1 : ℤ) * ((F.l 1 : ℤ) ^ (n - 2) * (F.r 1 : ℤ)) =
        (F.l 1 : ℤ) ^ (n - 1) * (F.r 1 : ℤ) := by
      have : n - 1 = (n - 2) + 1 := by omega
      (conv_rhs => rw [this, pow_succ])
      ring
    linarith
  rw [sum_Icc_two_split_last (n - 1) hn2] at hszZ ⊢
  have hsub_2 : n - 1 - 1 = n - 2 := by omega
  rw [hsub_2] at hszZ ⊢
  have hcomb : (F.l 1 : ℤ) * (∑ k ∈ Finset.Icc 2 (n - 2), (F.l k : ℤ) * cumS F (n - 1 - k)) +
      ∑ k ∈ Finset.Icc 2 (n - 2), (F.l k : ℤ) * (F.r (n - k) : ℤ) =
      ∑ k ∈ Finset.Icc 2 (n - 2), (F.l k : ℤ) * cumS F (n - k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨_, hkn⟩
    obtain ⟨u, hu⟩ : ∃ u, n - 1 - k = u + 1 := ⟨n - 1 - k - 1, by omega⟩
    have hu2 : n - k = u + 2 := by omega
    rw [hu, hu2, cumS]; ring
  have hlast : -(F.l 1 : ℤ) * (F.l (n - 1) : ℤ) + (F.l (n - 1) : ℤ) * (F.r (n - (n - 1)) : ℤ) =
      (F.l (n - 1) : ℤ) * cumS F (n - (n - 1)) := by
    have : n - (n - 1) = 1 := by omega
    rw [this, cumS]; ring
  linarith

lemma cumS_eq_linear_add_sum_cumT {q n : ℕ} (F : FeasibleProfile q n) :
    ∀ M : ℕ, 1 ≤ M → M ≤ n - 1 →
      cumS F M = (F.l 1 : ℤ) ^ (M - 1) * ((M : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ)) -
        (if 2 ≤ M then (F.l M : ℤ) else 0) +
        ∑ k ∈ Finset.Icc 2 (M - 1), (F.l k : ℤ) * cumT F (M - k) := by
  intro M
  induction' M with M ih
  · intro h; omega
  · intro hM1 hMn
    by_cases hM0 : M = 0
    · subst hM0; simp [cumS]
    · obtain ⟨u, rfl⟩ : ∃ u, M = u + 1 := ⟨M - 1, by omega⟩
      rw [cumS]
      have hprev := ih (by omega) (by omega)
      have hr := r_sub_pow_eq_sum_cumS F (u + 2) (by omega) hMn
      have hu2 : 2 ≤ u + 2 := by omega
      have hu21 : u + 2 - 1 = u + 1 := by omega
      rw [hu21] at hr
      simp only [hu2, ↓reduceIte, Nat.add_sub_cancel] at hr ⊢
      by_cases hu0 : u = 0
      · subst hu0
        simp only [Nat.zero_add, Nat.sub_self, pow_zero, pow_one, one_mul, Nat.cast_one] at hprev hr ⊢
        have hemp : Finset.Icc 2 0 = ∅ := by decide
        have hemp1 : Finset.Icc 2 1 = ∅ := by decide
        rw [hemp, Finset.sum_empty] at hprev
        rw [hemp1, Finset.sum_empty] at hr ⊢
        simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte] at hprev
        push_cast; nlinarith
      · have hu1_2 : 2 ≤ u + 1 := by omega
        simp only [hu1_2, ↓reduceIte, Nat.add_sub_cancel] at hprev
        rw [sum_Icc_two_split_last (u + 1) hu1_2] at hr ⊢
        simp only [Nat.add_sub_cancel] at hr ⊢
        have hcomb : (F.l 1 : ℤ) * (∑ k ∈ Finset.Icc 2 u, (F.l k : ℤ) * cumT F (u + 1 - k)) +
            ∑ k ∈ Finset.Icc 2 u, (F.l k : ℤ) * cumS F (u + 2 - k) =
            ∑ k ∈ Finset.Icc 2 u, (F.l k : ℤ) * cumT F (u + 2 - k) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨_, hku⟩
          have hsub : u + 2 - k = (u + 1 - k) + 1 := by omega
          rw [hsub, cumT]; ring
        have hlast : -(F.l 1 : ℤ) * (F.l (u + 1) : ℤ) +
            (F.l (u + 1) : ℤ) * cumS F (u + 2 - (u + 1)) =
            (F.l (u + 1) : ℤ) * cumT F (u + 2 - (u + 1)) := by
          have : u + 2 - (u + 1) = 1 := by omega
          rw [this, cumT, cumT]; ring
        have hpow : (F.l 1 : ℤ) * ((F.l 1 : ℤ) ^ u * (((u + 1 : ℕ) : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ))) +
            (F.l 1 : ℤ) ^ (u + 1) * (F.r 1 : ℤ) =
            (F.l 1 : ℤ) ^ (u + 1) * (((u + 2 : ℕ) : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ)) := by
          rw [pow_succ]; push_cast; ring
        change (F.l 1 : ℤ) * cumS F (u + 1) + (F.r (u + 2) : ℤ) =
          (F.l 1 : ℤ) ^ (u + 1) * (((u + 2 : ℕ) : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ)) -
            (F.l (u + 2) : ℤ) +
            ((∑ k ∈ Finset.Icc 2 u, (F.l k : ℤ) * cumT F (u + 2 - k)) +
              (F.l (u + 1) : ℤ) * cumT F (u + 2 - (u + 1)))
        rw [hprev]
        linarith

theorem profile_size_le_blackburnBound_of_skewed {q n : ℕ} (hn : 3 ≤ n)
    (F : FeasibleProfile q n) (hskew : (n - 2) * F.r 1 ≤ F.l 1) :
    F.size ≤ blackburnBound n q := by
  have hST : ∀ M : ℕ, M ≤ n - 2 → (1 ≤ M → cumS F M ≤ 0) ∧ cumT F M ≤ 0 := by
    intro M
    induction' M using Nat.strong_induction_on with M ih
    intro hMn
    by_cases hM0 : M = 0
    · subst hM0; exact ⟨fun h => by omega, by simp [cumT]⟩
    · have hM1 : 1 ≤ M := by omega
      have hS_nonpos : cumS F M ≤ 0 := by
        rw [cumS_eq_linear_add_sum_cumT F M hM1 (by omega)]
        have hlead : (F.l 1 : ℤ) ^ (M - 1) * ((M : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ)) ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Nat.cast_nonneg _) _)
          have : M * F.r 1 ≤ F.l 1 := le_trans (Nat.mul_le_mul_right _ hMn) hskew
          have hZ : (M : ℤ) * (F.r 1 : ℤ) ≤ (F.l 1 : ℤ) := by exact_mod_cast this
          linarith
        have hmid : (0 : ℤ) ≤ if 2 ≤ M then (F.l M : ℤ) else 0 := by
          split_ifs <;> positivity
        have hsum_le : ∑ k ∈ Finset.Icc 2 (M - 1), (F.l k : ℤ) * cumT F (M - k) ≤ 0 := by
          apply Finset.sum_nonpos
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
            ((ih (M - k) (by omega) (by omega)).2)
        linarith
      have hT_nonpos : cumT F M ≤ 0 := by
        obtain ⟨u, rfl⟩ : ∃ u, M = u + 1 := ⟨M - 1, by omega⟩
        rw [cumT]
        have hprevT := (ih u (by omega) (by omega)).2
        have h1 : (F.l 1 : ℤ) * cumT F u ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hprevT
        linarith
      exact ⟨fun _ => hS_nonpos, hT_nonpos⟩
  have hsz := size_sub_pow_eq_sum_cumS hn F
  have hsum_le : ∑ k ∈ Finset.Icc 2 (n - 1), (F.l k : ℤ) * cumS F (n - k) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      ((hST (n - k) (by omega)).1 (by omega))
  have hleZ : (F.size : ℤ) ≤ (F.l 1 : ℤ) ^ (n - 1) * (F.r 1 : ℤ) := by linarith
  have hleN : F.size ≤ (F.l 1) ^ (n - 1) * F.r 1 := by exact_mod_cast hleZ
  refine hleN.trans ?_
  have hsum := F.level1_sum
  have hl1 := F.l1_pos
  have hr1 := F.r1_pos
  have hqr : F.r 1 = q - F.l 1 := by omega
  rw [hqr]
  exact le_blackburnBound n q (F.l 1) hl1 (by omega)

private lemma pow_add_ge_three_term (a k m : ℕ) (hm : 2 ≤ m) :
    2 * a ^ m + 2 * m * a ^ (m - 1) * k + m * (m - 1) * a ^ (m - 2) * k ^ 2 ≤
      2 * (a + k) ^ m := by
  induction' m with m ih
  · omega
  · by_cases hm1 : m = 1
    · subst hm1; ring_nf; omega
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
      have hstep := Nat.mul_le_mul_right (a + k) (ih hm2)
      have hj3 : j + 2 + 1 = j + 3 := by omega
      have h1 : j + 2 - 1 = j + 1 := by omega
      have h2 : j + 3 - 1 = j + 2 := by omega
      have h3 : j + 3 - 2 = j + 1 := by omega
      have h4 : j + 2 - 2 = j := by omega
      rw [h1, h4] at hstep
      rw [hj3, h2, h3]
      have hrhs : 2 * (a + k) ^ (j + 2) * (a + k) = 2 * (a + k) ^ (j + 3) := by
        rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]; ring
      rw [hrhs] at hstep
      refine le_trans ?_ hstep
      zify
      have hdiff : (2 * (a : ℤ) ^ (j + 2) + 2 * ((j : ℤ) + 2) * (a : ℤ) ^ (j + 1) * (k : ℤ) +
            ((j : ℤ) + 2) * ((j : ℤ) + 1) * (a : ℤ) ^ j * (k : ℤ) ^ 2) * ((a : ℤ) + (k : ℤ)) -
          (2 * (a : ℤ) ^ (j + 3) + 2 * ((j : ℤ) + 3) * (a : ℤ) ^ (j + 2) * (k : ℤ) +
            ((j : ℤ) + 3) * ((j : ℤ) + 2) * (a : ℤ) ^ (j + 1) * (k : ℤ) ^ 2) =
          ((j : ℤ) + 2) * ((j : ℤ) + 1) * (a : ℤ) ^ j * (k : ℤ) ^ 3 := by
        rw [show j + 3 = (j + 2) + 1 by omega, show j + 2 = (j + 1) + 1 by omega]
        simp only [pow_succ]; ring
      have hnn : 0 ≤ ((j : ℤ) + 2) * ((j : ℤ) + 1) * (a : ℤ) ^ j * (k : ℤ) ^ 3 := by positivity
      linarith

lemma near_skewed_quadratic_bound {q n : ℕ} (hn : 5 ≤ n) (F : FeasibleProfile q n)
    (hlo : (n - 3) * F.r 1 ≤ F.l 1) :
    2 * ((F.size : ℤ) - (F.l 1 : ℤ) ^ (n - 1) * (F.r 1 : ℤ)) ≤
      2 * (((n - 2 : ℕ) : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ)) * (F.l 1 : ℤ) ^ (n - 3) * (F.l 2 : ℤ) -
        ((n - 3 : ℕ) : ℤ) * (F.l 1 : ℤ) ^ (n - 5) *
          (2 * (F.l 1 : ℤ) - ((n - 4 : ℕ) : ℤ) * (F.r 1 : ℤ)) * (F.l 2 : ℤ) ^ 2 := by
  have hST : ∀ M : ℕ, M ≤ n - 3 →
      (1 ≤ M → cumS F M ≤ (F.l 1 : ℤ) ^ (M - 1) * ((M : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ))) ∧
      cumT F M ≤ 0 := by
    intro M
    induction' M using Nat.strong_induction_on with M ih
    intro hMn
    by_cases hM0 : M = 0
    · subst hM0; exact ⟨fun h => by omega, by simp [cumT]⟩
    · have hM1 : 1 ≤ M := by omega
      have hS_ub : cumS F M ≤ (F.l 1 : ℤ) ^ (M - 1) * ((M : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ)) := by
        rw [cumS_eq_linear_add_sum_cumT F M hM1 (by omega)]
        have hmid : (0 : ℤ) ≤ if 2 ≤ M then (F.l M : ℤ) else 0 := by
          split_ifs <;> positivity
        have hsum_le : ∑ k ∈ Finset.Icc 2 (M - 1), (F.l k : ℤ) * cumT F (M - k) ≤ 0 := by
          apply Finset.sum_nonpos
          intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
            ((ih (M - k) (by omega) (by omega)).2)
        linarith
      have hS_nonpos : cumS F M ≤ 0 := by
        refine hS_ub.trans ?_
        apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Nat.cast_nonneg _) _)
        have : M * F.r 1 ≤ F.l 1 := le_trans (Nat.mul_le_mul_right _ hMn) hlo
        have hZ : (M : ℤ) * (F.r 1 : ℤ) ≤ (F.l 1 : ℤ) := by exact_mod_cast this
        linarith
      have hT_nonpos : cumT F M ≤ 0 := by
        obtain ⟨u, rfl⟩ : ∃ u, M = u + 1 := ⟨M - 1, by omega⟩
        rw [cumT]
        have h1 : (F.l 1 : ℤ) * cumT F u ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ((ih u (by omega) (by omega)).2)
        linarith
      exact ⟨fun _ => hS_ub, hT_nonpos⟩
  have hT_quad : ∀ v : ℕ, v ≤ n - 3 →
      2 * (F.l 1 : ℤ) * cumT F v ≤
        (F.l 1 : ℤ) ^ v * ((v : ℤ) * ((v : ℤ) + 1) * (F.r 1 : ℤ) - 2 * ((v : ℤ) + 1) * (F.l 1 : ℤ)) := by
    intro v
    induction' v with v ih
    · intro _; simp [cumT]
    · intro hvn
      rw [cumT]
      have h1 := ih (by omega)
      have h2 := (hST (v + 1) hvn).1 (by omega)
      simp only [Nat.add_sub_cancel] at h2
      have hmul1 : 2 * (F.l 1 : ℤ) * ((F.l 1 : ℤ) * cumT F v) ≤
          (F.l 1 : ℤ) ^ (v + 1) *
            ((v : ℤ) * ((v : ℤ) + 1) * (F.r 1 : ℤ) - 2 * ((v : ℤ) + 1) * (F.l 1 : ℤ)) := by
        have hp : (F.l 1 : ℤ) ^ (v + 1) = (F.l 1 : ℤ) * (F.l 1 : ℤ) ^ v := by
          rw [pow_succ]; ring
        rw [hp]
        calc
          2 * (F.l 1 : ℤ) * ((F.l 1 : ℤ) * cumT F v)
            = (F.l 1 : ℤ) * (2 * (F.l 1 : ℤ) * cumT F v) := by ring
          _ ≤ (F.l 1 : ℤ) * ((F.l 1 : ℤ) ^ v *
                ((v : ℤ) * ((v : ℤ) + 1) * (F.r 1 : ℤ) - 2 * ((v : ℤ) + 1) * (F.l 1 : ℤ))) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = _ := by ring
      have hmul2 : 2 * (F.l 1 : ℤ) * cumS F (v + 1) ≤
          2 * (F.l 1 : ℤ) ^ (v + 1) * (((v + 1 : ℕ) : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ)) := by
        have hp : (F.l 1 : ℤ) ^ (v + 1) = (F.l 1 : ℤ) * (F.l 1 : ℤ) ^ v := by
          rw [pow_succ]; ring
        rw [hp]
        calc
          2 * (F.l 1 : ℤ) * cumS F (v + 1)
            ≤ 2 * (F.l 1 : ℤ) * ((F.l 1 : ℤ) ^ v * (((v + 1 : ℕ) : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      push_cast at hmul2 ⊢
      linarith
  have hT_n4 : 2 * cumT F (n - 4) ≤
      -((n - 3 : ℕ) : ℤ) * (F.l 1 : ℤ) ^ (n - 5) *
        (2 * (F.l 1 : ℤ) - ((n - 4 : ℕ) : ℤ) * (F.r 1 : ℤ)) := by
    have hraw := hT_quad (n - 4) (by omega)
    have ha_pos : 0 < (F.l 1 : ℤ) := by exact_mod_cast F.l1_pos
    have hp : (F.l 1 : ℤ) ^ (n - 4) = (F.l 1 : ℤ) * (F.l 1 : ℤ) ^ (n - 5) := by
      have : n - 4 = (n - 5) + 1 := by omega
      rw [this, pow_succ]; ring
    have hn3 : ((n - 4 : ℕ) : ℤ) + 1 = ((n - 3 : ℕ) : ℤ) := by omega
    rw [hp, hn3] at hraw
    have hrhs : (F.l 1 : ℤ) * (F.l 1 : ℤ) ^ (n - 5) *
          (((n - 4 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * (F.r 1 : ℤ) -
            2 * ((n - 3 : ℕ) : ℤ) * (F.l 1 : ℤ)) =
        (F.l 1 : ℤ) * (-((n - 3 : ℕ) : ℤ) * (F.l 1 : ℤ) ^ (n - 5) *
          (2 * (F.l 1 : ℤ) - ((n - 4 : ℕ) : ℤ) * (F.r 1 : ℤ))) := by ring
    rw [hrhs] at hraw
    have hmul_l : (F.l 1 : ℤ) * (2 * cumT F (n - 4)) ≤
        (F.l 1 : ℤ) * (-((n - 3 : ℕ) : ℤ) * (F.l 1 : ℤ) ^ (n - 5) *
          (2 * (F.l 1 : ℤ) - ((n - 4 : ℕ) : ℤ) * (F.r 1 : ℤ))) := by linarith
    exact le_of_mul_le_mul_left hmul_l ha_pos
  have hS_n2 : 2 * cumS F (n - 2) ≤
      2 * (F.l 1 : ℤ) ^ (n - 3) * (((n - 2 : ℕ) : ℤ) * (F.r 1 : ℤ) - (F.l 1 : ℤ)) -
        ((n - 3 : ℕ) : ℤ) * (F.l 1 : ℤ) ^ (n - 5) *
          (2 * (F.l 1 : ℤ) - ((n - 4 : ℕ) : ℤ) * (F.r 1 : ℤ)) * (F.l 2 : ℤ) := by
    have heq := cumS_eq_linear_add_sum_cumT F (n - 2) (by omega) (by omega)
    have hn2_ge2 : 2 ≤ n - 2 := by omega
    have hsub1 : n - 2 - 1 = n - 3 := by omega
    simp only [hn2_ge2, ↓reduceIte, hsub1] at heq
    have hsplit : Finset.Icc 2 (n - 3) = insert 2 (Finset.Icc 3 (n - 3)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at heq
    have hsub2 : n - 2 - 2 = n - 4 := by omega
    rw [hsub2] at heq
    have hrest : ∑ x ∈ Finset.Icc 3 (n - 3), (F.l x : ℤ) * cumT F (n - 2 - x) ≤ 0 := by
      apply Finset.sum_nonpos
      intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨_, _⟩
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        ((hST (n - 2 - x) (by omega)).2)
    have hln2 : (0 : ℤ) ≤ F.l (n - 2) := Nat.cast_nonneg _
    have hmul_l2 := mul_le_mul_of_nonneg_left hT_n4 (Nat.cast_nonneg (F.l 2))
    linarith
  have hsz := size_sub_pow_eq_sum_cumS (by omega) F
  have hsplit_sz : Finset.Icc 2 (n - 1) = insert 2 (Finset.Icc 3 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_sz, Finset.sum_insert (by simp)] at hsz
  have hrest_sz : ∑ x ∈ Finset.Icc 3 (n - 1), (F.l x : ℤ) * cumS F (n - x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    rcases Finset.mem_Icc.mp hx with ⟨_, _⟩
    have hSu := (hST (n - x) (by omega)).1 (by omega)
    have hSu_np : cumS F (n - x) ≤ 0 := by
      refine hSu.trans ?_
      apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Nat.cast_nonneg _) _)
      have : (n - x) * F.r 1 ≤ F.l 1 :=
        le_trans (Nat.mul_le_mul_right _ (by omega : n - x ≤ n - 3)) hlo
      have hZ : ((n - x : ℕ) : ℤ) * (F.r 1 : ℤ) ≤ (F.l 1 : ℤ) := by exact_mod_cast this
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hSu_np
  have hmul_sz := mul_le_mul_of_nonneg_left hS_n2 (Nat.cast_nonneg (F.l 2))
  linarith

private lemma ns_ev_pos_cert {db dm r_rem : ℤ} (h1 : 0 ≤ db) (h2 : 0 ≤ dm) (h3 : 0 ≤ r_rem) :
    0 ≤ (2 * (2 + db + dm + r_rem) - 3) *
        (2 * ((2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm)) -
          (2 * (2 + db + dm + r_rem) - 4) * ((2 + db + dm + r_rem) + db)) *
        (2 * ((2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm)) * 1 *
            ((2 * (2 + db + dm + r_rem) - 1) * (((2 + db + dm + r_rem) + db) - 1) -
              ((2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm))) +
          (2 * (2 + db + dm + r_rem) - 1) * (2 * (2 + db + dm + r_rem) - 2) * 1 ^ 2 *
            (((2 + db + dm + r_rem) + db) - 1)) -
      (1 + dm) ^ 2 *
        ((2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm)) ^ 2 := by
  have hid : (2 * (2 + db + dm + r_rem) - 3) *
        (2 * ((2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm)) -
          (2 * (2 + db + dm + r_rem) - 4) * ((2 + db + dm + r_rem) + db)) *
        (2 * ((2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm)) * 1 *
            ((2 * (2 + db + dm + r_rem) - 1) * (((2 + db + dm + r_rem) + db) - 1) -
              ((2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm))) +
          (2 * (2 + db + dm + r_rem) - 1) * (2 * (2 + db + dm + r_rem) - 2) * 1 ^ 2 *
            (((2 + db + dm + r_rem) + db) - 1)) -
      (1 + dm) ^ 2 *
        ((2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm)) ^ 2 =
      27 + r_rem * (144 + r_rem * (272 + r_rem * (220 + r_rem * (72 + r_rem * (8))))) + dm * (156 + r_rem * (644 + r_rem * (936 + r_rem * (588 + r_rem * (160 + r_rem * (16))))) + dm * (350 + r_rem * (1108 + r_rem * (1192 + r_rem * (512 + r_rem * (76)))) + dm * (400 + r_rem * (928 + r_rem * (660 + r_rem * (144))) + dm * (251 + r_rem * (384 + r_rem * (136)) + dm * (84 + r_rem * (64) + dm * (12)))))) + db * (228 + r_rem * (956 + r_rem * (1360 + r_rem * (792 + r_rem * (192 + r_rem * (16))))) + dm * (1048 + r_rem * (3300 + r_rem * (3428 + r_rem * (1392 + r_rem * (192)))) + dm * (1820 + r_rem * (4136 + r_rem * (2824 + r_rem * (584))) + dm * (1524 + r_rem * (2252 + r_rem * (760)) + dm * (628 + r_rem * (456) + dm * (104))))) + db * (752 + r_rem * (2348 + r_rem * (2336 + r_rem * (888 + r_rem * (112)))) + dm * (2644 + r_rem * (5872 + r_rem * (3840 + r_rem * (752))) + dm * (3328 + r_rem * (4752 + r_rem * (1532)) + dm * (1808 + r_rem * (1256) + dm * (364)))) + db * (1224 + r_rem * (2640 + r_rem * (1648 + r_rem * (304))) + dm * (3088 + r_rem * (4256 + r_rem * (1312)) + dm * (2496 + r_rem * (1664) + dm * (656))) + db * (1024 + r_rem * (1360 + r_rem * (400)) + dm * (1648 + r_rem * (1056) + dm * (640)) + db * (416 + r_rem * (256) + dm * (320) + db * (64)))))) := by ring
  rw [hid]; positivity

private lemma ns_od_db_cert {u0 dm r_rem : ℤ} (h1 : 0 ≤ u0) (h2 : 0 ≤ dm) (h3 : 0 ≤ r_rem) :
    0 ≤ (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 3) *
        (2 * ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm)) -
          (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 4) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0))) *
        (2 * ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm)) * 1 *
            ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 1) *
                (((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - 1) -
              ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
                ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm))) +
          (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 1) *
            (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) * 1 ^ 2 *
            (((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - 1)) -
      (1 + dm) ^ 2 *
        ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm)) ^ 2 := by
  have hid : (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 3) *
        (2 * ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm)) -
          (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 4) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0))) *
        (2 * ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm)) * 1 *
            ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 1) *
                (((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - 1) -
              ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
                ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm))) +
          (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 1) *
            (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) * 1 ^ 2 *
            (((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - 1)) -
      (1 + dm) ^ 2 *
        ((2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm)) ^ 2 = 560 + r_rem * (1632 + r_rem * (1767 + r_rem * (876 + r_rem * (196 + r_rem * (16))))) + dm * (1840 + r_rem * (4360 + r_rem * (3774 + r_rem * (1472 + r_rem * (256 + r_rem * (16))))) + dm * (2444 + r_rem * (4572 + r_rem * (2987 + r_rem * (804 + r_rem * (76)))) + dm * (1696 + r_rem * (2368 + r_rem * (1040 + r_rem * (144))) + dm * (656 + r_rem * (612 + r_rem * (136)) + dm * (136 + r_rem * (64) + dm * (12)))))) + u0 * (2552 + r_rem * (6044 + r_rem * (5132 + r_rem * (1908 + r_rem * (304 + r_rem * (16))))) + dm * (6932 + r_rem * (12892 + r_rem * (8252 + r_rem * (2144 + r_rem * (192)))) + dm * (7340 + r_rem * (10136 + r_rem * (4356 + r_rem * (584))) + dm * (3824 + r_rem * (3508 + r_rem * (760)) + dm * (992 + r_rem * (456) + dm * (104))))) + u0 * (4704 + r_rem * (8668 + r_rem * (5408 + r_rem * (1344 + r_rem * (112)))) + dm * (10148 + r_rem * (13840 + r_rem * (5808 + r_rem * (752))) + dm * (8032 + r_rem * (7248 + r_rem * (1532)) + dm * (2792 + r_rem * (1256) + dm * (364)))) + u0 * (4472 + r_rem * (6000 + r_rem * (2448 + r_rem * (304))) + dm * (7184 + r_rem * (6368 + r_rem * (1312)) + dm * (3776 + r_rem * (1664) + dm * (656))) + u0 * (2304 + r_rem * (2000 + r_rem * (400)) + dm * (2448 + r_rem * (1056) + dm * (640)) + u0 * (608 + r_rem * (256) + dm * (320) + u0 * (64)))))) := by ring
  rw [hid]; positivity

private lemma ns2_core_cert {n kN rN : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ kN) (hr_lt : rN < n) :
    (n : ℤ) * ((n : ℤ) * (kN : ℤ) + (rN : ℤ)) ^ 2 ≤
      4 * ((n - 3 : ℕ) : ℤ) *
        (2 * (n : ℤ) * (kN : ℤ) * ((kN : ℤ) + (rN : ℤ)) +
          ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (kN : ℤ) ^ 2) := by
  let k : ℤ := (kN : ℤ)
  let r : ℤ := (rN : ℤ)
  let dk : ℤ := ((kN - 1 : ℕ) : ℤ)
  have hdk : 0 ≤ dk := Nat.cast_nonneg _
  have hkZ : k = 1 + dk := by dsimp [k, dk]; omega
  suffices hdiff : 0 ≤ 4 * ((n - 3 : ℕ) : ℤ) *
      (2 * (n : ℤ) * k * (k + r) + ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2) -
      (n : ℤ) * ((n : ℤ) * k + r) ^ 2 by linarith
  by_cases hr4 : rN ≤ 4
  · let u_n : ℤ := ((n - 5 : ℕ) : ℤ)
    have hun : 0 ≤ u_n := Nat.cast_nonneg _
    have hnZ : (n : ℤ) = 5 + u_n := by dsimp [u_n]; omega
    have hn1Z : ((n - 1 : ℕ) : ℤ) = 5 + u_n - 1 := by dsimp [u_n]; omega
    have hn2Z : ((n - 2 : ℕ) : ℤ) = 5 + u_n - 2 := by dsimp [u_n]; omega
    have hn3Z : ((n - 3 : ℕ) : ℤ) = 5 + u_n - 3 := by dsimp [u_n]; omega
    rw [hkZ, hnZ, hn1Z, hn2Z, hn3Z]
    have hr_cases : rN = 0 ∨ rN = 1 ∨ rN = 2 ∨ rN = 3 ∨ rN = 4 := by omega
    rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4'
    · have hrZ : r = 0 := by dsimp [r]; omega
      rw [hrZ]
      have hid : 4 * (5 + u_n - 3) *
            (2 * (5 + u_n) * (1 + dk) * ((1 + dk) + 0) +
              (5 + u_n - 1) * (5 + u_n - 2) * (1 + dk) ^ 2) -
          (5 + u_n) * ((5 + u_n) * (1 + dk) + 0) ^ 2 = 51 + dk * (102 + dk * (51)) + u_n * (85 + dk * (170 + dk * (85)) + u_n * (29 + dk * (58 + dk * (29)) + u_n * (3 + dk * (6 + dk * (3))))) := by ring
      rw [hid]; positivity
    · have hrZ : r = 1 := by dsimp [r]; omega
      rw [hrZ]
      have hid : 4 * (5 + u_n - 3) *
            (2 * (5 + u_n) * (1 + dk) * ((1 + dk) + 1) +
              (5 + u_n - 1) * (5 + u_n - 2) * (1 + dk) ^ 2) -
          (5 + u_n) * ((5 + u_n) * (1 + dk) + 1) ^ 2 = 76 + dk * (132 + dk * (51)) + u_n * (120 + dk * (206 + dk * (85)) + u_n * (35 + dk * (64 + dk * (29)) + u_n * (3 + dk * (6 + dk * (3))))) := by ring
      rw [hid]; positivity
    · have hrZ : r = 2 := by dsimp [r]; omega
      rw [hrZ]
      have hid : 4 * (5 + u_n - 3) *
            (2 * (5 + u_n) * (1 + dk) * ((1 + dk) + 2) +
              (5 + u_n - 1) * (5 + u_n - 2) * (1 + dk) ^ 2) -
          (5 + u_n) * ((5 + u_n) * (1 + dk) + 2) ^ 2 = 91 + dk * (162 + dk * (51)) + u_n * (153 + dk * (242 + dk * (85)) + u_n * (41 + dk * (70 + dk * (29)) + u_n * (3 + dk * (6 + dk * (3))))) := by ring
      rw [hid]; positivity
    · have hrZ : r = 3 := by dsimp [r]; omega
      rw [hrZ]
      have hid : 4 * (5 + u_n - 3) *
            (2 * (5 + u_n) * (1 + dk) * ((1 + dk) + 3) +
              (5 + u_n - 1) * (5 + u_n - 2) * (1 + dk) ^ 2) -
          (5 + u_n) * ((5 + u_n) * (1 + dk) + 3) ^ 2 = 96 + dk * (192 + dk * (51)) + u_n * (184 + dk * (278 + dk * (85)) + u_n * (47 + dk * (76 + dk * (29)) + u_n * (3 + dk * (6 + dk * (3))))) := by ring
      rw [hid]; positivity
    · have hrZ : r = 4 := by dsimp [r]; omega
      rw [hrZ]
      have hid : 4 * (5 + u_n - 3) *
            (2 * (5 + u_n) * (1 + dk) * ((1 + dk) + 4) +
              (5 + u_n - 1) * (5 + u_n - 2) * (1 + dk) ^ 2) -
          (5 + u_n) * ((5 + u_n) * (1 + dk) + 4) ^ 2 = 91 + dk * (222 + dk * (51)) + u_n * (213 + dk * (314 + dk * (85)) + u_n * (53 + dk * (82 + dk * (29)) + u_n * (3 + dk * (6 + dk * (3))))) := by ring
      rw [hid]; positivity
  · let u_r : ℤ := ((rN - 4 : ℕ) : ℤ)
    let s_hi : ℤ := ((n - 1 - rN : ℕ) : ℤ)
    have hur : 0 ≤ u_r := Nat.cast_nonneg _
    have hshi : 0 ≤ s_hi := Nat.cast_nonneg _
    have hrZ : r = 4 + u_r := by dsimp [r, u_r]; omega
    have hnZ : (n : ℤ) = 5 + u_r + s_hi := by dsimp [u_r, s_hi]; omega
    have hn1Z : ((n - 1 : ℕ) : ℤ) = 5 + u_r + s_hi - 1 := by dsimp [u_r, s_hi]; omega
    have hn2Z : ((n - 2 : ℕ) : ℤ) = 5 + u_r + s_hi - 2 := by dsimp [u_r, s_hi]; omega
    have hn3Z : ((n - 3 : ℕ) : ℤ) = 5 + u_r + s_hi - 3 := by dsimp [u_r, s_hi]; omega
    rw [hkZ, hrZ, hnZ, hn1Z, hn2Z, hn3Z]
    have hid : 4 * (5 + u_r + s_hi - 3) *
          (2 * (5 + u_r + s_hi) * (1 + dk) * ((1 + dk) + (4 + u_r)) +
            (5 + u_r + s_hi - 1) * (5 + u_r + s_hi - 2) * (1 + dk) ^ 2) -
        (5 + u_r + s_hi) * ((5 + u_r + s_hi) * (1 + dk) + (4 + u_r)) ^ 2 =
        91 + dk * (222 + dk * (51)) + s_hi * (213 + dk * (314 + dk * (85)) + s_hi * (53 + dk * (82 + dk * (29)) + s_hi * (3 + dk * (6 + dk * (3))))) + u_r * (203 + dk * (344 + dk * (85)) + s_hi * (134 + dk * (200 + dk * (58)) + s_hi * (15 + dk * (24 + dk * (9)))) + u_r * (76 + dk * (118 + dk * (29)) + s_hi * (20 + dk * (30 + dk * (9))) + u_r * (8 + dk * (12 + dk * (3))))) := by ring
    rw [hid]; positivity



private lemma ns_od_dm_cert {u0 r_rem : ℤ} (hu0 : 0 ≤ u0) (hrr : 0 ≤ r_rem) :
    0 ≤ (2 * (1 + (1 + u0) + r_rem) + 1 - 3) *
        (2 * ((2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
            (1 + (1 + u0))) -
          (2 * (1 + (1 + u0) + r_rem) + 1 - 4) * (1 + (1 + u0) + r_rem)) *
        (2 * ((2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
            (1 + (1 + u0))) * 1 *
            ((2 * (1 + (1 + u0) + r_rem) + 1 - 1) * ((1 + (1 + u0) + r_rem) - 1) -
              ((2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
                (1 + (1 + u0)))) +
          (2 * (1 + (1 + u0) + r_rem) + 1 - 1) *
            (2 * (1 + (1 + u0) + r_rem) + 1 - 2) * 1 ^ 2 *
            ((1 + (1 + u0) + r_rem) - 1)) -
      (1 + (1 + u0)) ^ 2 *
        ((2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
          (1 + (1 + u0))) ^ 2 := by
  have hid : (2 * (1 + (1 + u0) + r_rem) + 1 - 3) *
        (2 * ((2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
            (1 + (1 + u0))) -
          (2 * (1 + (1 + u0) + r_rem) + 1 - 4) * (1 + (1 + u0) + r_rem)) *
        (2 * ((2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
            (1 + (1 + u0))) * 1 *
            ((2 * (1 + (1 + u0) + r_rem) + 1 - 1) * ((1 + (1 + u0) + r_rem) - 1) -
              ((2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
                (1 + (1 + u0)))) +
          (2 * (1 + (1 + u0) + r_rem) + 1 - 1) *
            (2 * (1 + (1 + u0) + r_rem) + 1 - 2) * 1 ^ 2 *
            ((1 + (1 + u0) + r_rem) - 1)) -
      (1 + (1 + u0)) ^ 2 *
        ((2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
          (1 + (1 + u0))) ^ 2 = 80 + r_rem * (352 + r_rem * (592 + r_rem * (452 + r_rem * (144 + r_rem * (16))))) + u0 * (368 + r_rem * (1328 + r_rem * (1728 + r_rem * (952 + r_rem * (216 + r_rem * (16))))) + u0 * (692 + r_rem * (1944 + r_rem * (1819 + r_rem * (652 + r_rem * (76)))) + u0 * (680 + r_rem * (1380 + r_rem * (824 + r_rem * (144))) + u0 * (368 + r_rem * (476 + r_rem * (136)) + u0 * (104 + r_rem * (64) + u0 * (12)))))) := by ring
  rw [hid]; positivity

private lemma near_skewed_G3_high {n aN bN mN : ℕ} (hn : 5 ≤ n) (hmb : mN ≤ bN)
    (hlo : (n - 3) * bN ≤ aN) (ha_def : aN + mN = (n - 2) * bN)
    (hk_lt_b : max 1 ((bN + mN) / n) < bN)
    (hC_pos : 0 < ((n - 3 : ℕ) : ℤ) * (2 * (aN : ℤ) - ((n - 4 : ℕ) : ℤ) * (bN : ℤ)))
    (hge : n ≤ bN + mN) :
    let kN := max 1 ((bN + mN) / n)
    let a : ℤ := (aN : ℤ)
    let b : ℤ := (bN : ℤ)
    let m : ℤ := (mN : ℤ)
    let k : ℤ := (kN : ℤ)
    let CZ : ℤ := ((n - 3 : ℕ) : ℤ) * (2 * a - ((n - 4 : ℕ) : ℤ) * b)
    let G3 : ℤ := 2 * a * k * (((n - 1 : ℕ) : ℤ) * (b - k) - a) +
      ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * (b - k)
    m ^ 2 * a ^ 2 ≤ CZ * G3 := by
  dsimp only
  set kN : ℕ := max 1 ((bN + mN) / n)
  have hk1 : 1 ≤ kN := le_max_left _ _
  set a : ℤ := (aN : ℤ)
  set b : ℤ := (bN : ℤ)
  set m : ℤ := (mN : ℤ)
  set k : ℤ := (kN : ℤ)
  set CZ : ℤ := ((n - 3 : ℕ) : ℤ) * (2 * a - ((n - 4 : ℕ) : ℤ) * b)
  set G3 : ℤ := 2 * a * k * (((n - 1 : ℕ) : ℤ) * (b - k) - a) +
    ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * (b - k)
  have hge_n : n ≤ bN + mN := hge
  have hk_div : kN = (bN + mN) / n := by
    have : 1 ≤ (bN + mN) / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [kN]; exact max_eq_right this
  set rN : ℕ := (bN + mN) % n
  have hr_lt : rN < n := Nat.mod_lt _ (by omega)
  have hdiv_eq : bN + mN = n * kN + rN := by
    rw [hk_div]; dsimp [rN]; exact (Nat.div_add_mod (bN + mN) n).symm
  set r : ℤ := (rN : ℤ)
  have hC_ge : ((n - 3 : ℕ) : ℤ) * a ≤ CZ := by
    dsimp [CZ]
    apply mul_le_mul_of_nonneg_left _ (by omega)
    have : (n - 4) * bN ≤ aN :=
      le_trans (Nat.mul_le_mul_right _ (by omega : n - 4 ≤ n - 3)) hlo
    have : aN ≤ 2 * aN - (n - 4) * bN := by omega
    dsimp [a, b]; omega
  have hlin_kr : ((n - 1 : ℕ) : ℤ) * (b - k) - a = k + r := by
    dsimp [a, b, k, r]
    zify [(by omega : 1 ≤ n), (by omega : 2 ≤ n)] at ha_def hdiv_eq ⊢
    linarith
  have hnbk_ge_a : a ≤ (n : ℤ) * (b - k) := by
    have h1 : n * kN ≤ 2 * bN := by omega
    have h2 : (n - 2) * bN + 2 * bN = n * bN := by
      have : n = (n - 2) + 2 := by omega
      conv_rhs => rw [this, Nat.add_mul]
    have h3 : aN ≤ n * (bN - kN) := by rw [Nat.mul_sub_left_distrib]; omega
    dsimp [a, b, k]; zify [(le_of_lt hk_lt_b)] at h3; exact h3
  have hG3_ge : (n : ℤ) * G3 ≥
      a * (2 * (n : ℤ) * k * (k + r) + ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2) := by
    dsimp [G3]
    rw [hlin_kr]
    have hterm : ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * a ≤
        (n : ℤ) * (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * (b - k)) := by
      calc
        ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * a
          ≤ ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * ((n : ℤ) * (b - k)) :=
            mul_le_mul_of_nonneg_left hnbk_ge_a (by positivity)
        _ = _ := by ring
    linarith
  have h2m_le : 2 * m ≤ (n : ℤ) * k + r := by
    have : 2 * mN ≤ n * kN + rN := by omega
    dsimp [m, k, r]; exact_mod_cast this
  have h4m_sq : 4 * m ^ 2 ≤ ((n : ℤ) * k + r) ^ 2 := by
    have hm_nn : 0 ≤ 2 * m := by dsimp [m]; positivity
    nlinarith
  suffices hcore : (n : ℤ) * ((n : ℤ) * k + r) ^ 2 ≤
      4 * ((n - 3 : ℕ) : ℤ) *
        (2 * (n : ℤ) * k * (k + r) + ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2) by
    have ha_nn : 0 ≤ a := Nat.cast_nonneg _
    have h1 : 4 * (n : ℤ) * (m ^ 2 * a ^ 2) ≤ (n : ℤ) * ((n : ℤ) * k + r) ^ 2 * a ^ 2 := by
      calc
        4 * (n : ℤ) * (m ^ 2 * a ^ 2) = (n : ℤ) * (4 * m ^ 2) * a ^ 2 := by ring
        _ ≤ (n : ℤ) * ((n : ℤ) * k + r) ^ 2 * a ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
            exact mul_le_mul_of_nonneg_left h4m_sq (by positivity)
    have h2 : (n : ℤ) * ((n : ℤ) * k + r) ^ 2 * a ^ 2 ≤ 4 * (n : ℤ) * (CZ * G3) := by
      calc
        (n : ℤ) * ((n : ℤ) * k + r) ^ 2 * a ^ 2
          ≤ 4 * ((n - 3 : ℕ) : ℤ) *
              (2 * (n : ℤ) * k * (k + r) + ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2) * a ^ 2 :=
            mul_le_mul_of_nonneg_right hcore (sq_nonneg a)
        _ = 4 * (((n - 3 : ℕ) : ℤ) * a) *
              (a * (2 * (n : ℤ) * k * (k + r) +
                ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2)) := by ring
        _ ≤ 4 * CZ * ((n : ℤ) * G3) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hC_ge (by norm_num)
            · exact hG3_ge
            · apply mul_nonneg ha_nn
              apply add_nonneg
              · exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg kN))
                  (add_nonneg (Nat.cast_nonneg kN) (Nat.cast_nonneg rN))
              · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                  (sq_nonneg k)
            · linarith
        _ = 4 * (n : ℤ) * (CZ * G3) := by ring
    have hn_pos4 : (0 : ℤ) < 4 * (n : ℤ) := by omega
    exact le_of_mul_le_mul_left (h1.trans h2) hn_pos4
  exact ns2_core_cert hn hk1 hr_lt

private lemma near_skewed_G3_dom {n aN bN mN : ℕ} (hn : 5 ≤ n) (hm1 : 1 ≤ mN) (hmb : mN ≤ bN)
    (hlo : (n - 3) * bN ≤ aN) (ha_def : aN + mN = (n - 2) * bN) (hb_ge_half : n / 2 ≤ bN)
    (hk_lt_b : max 1 ((bN + mN) / n) < bN)
    (hC_pos : 0 < ((n - 3 : ℕ) : ℤ) * (2 * (aN : ℤ) - ((n - 4 : ℕ) : ℤ) * (bN : ℤ))) :
    let kN := max 1 ((bN + mN) / n)
    let a : ℤ := (aN : ℤ)
    let b : ℤ := (bN : ℤ)
    let m : ℤ := (mN : ℤ)
    let k : ℤ := (kN : ℤ)
    let CZ : ℤ := ((n - 3 : ℕ) : ℤ) * (2 * a - ((n - 4 : ℕ) : ℤ) * b)
    let G3 : ℤ := 2 * a * k * (((n - 1 : ℕ) : ℤ) * (b - k) - a) +
      ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * (b - k)
    m ^ 2 * a ^ 2 ≤ CZ * G3 := by
  dsimp only
  set kN : ℕ := max 1 ((bN + mN) / n)
  set a : ℤ := (aN : ℤ)
  set b : ℤ := (bN : ℤ)
  set m : ℤ := (mN : ℤ)
  set k : ℤ := (kN : ℤ)
  set CZ : ℤ := ((n - 3 : ℕ) : ℤ) * (2 * a - ((n - 4 : ℕ) : ℤ) * b)
  set G3 : ℤ := 2 * a * k * (((n - 1 : ℕ) : ℤ) * (b - k) - a) +
    ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * (b - k)
  have ha_defZ : a + m = ((n - 2 : ℕ) : ℤ) * b := by
    have : (aN : ℤ) + (mN : ℤ) = ((n - 2 : ℕ) : ℤ) * (bN : ℤ) := by exact_mod_cast ha_def
    exact this
  by_cases hlow : bN + mN < n
  · have hk_eq1 : k = 1 := by
      have : (bN + mN) / n = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hlow)
      dsimp [k, kN]; rw [this]; decide
    suffices hdiff : 0 ≤ CZ * G3 - m ^ 2 * a ^ 2 by linarith
    by_cases hpar : n % 2 = 0
    · let tN : ℕ := n / 2
      have ht3 : 3 ≤ tN := by dsimp [tN]; omega
      let dbN : ℕ := bN - tN
      let dmN : ℕ := mN - 1
      have hrem_ge : dbN + dmN ≤ tN - 2 := by dsimp [dbN, dmN, tN]; omega
      by_cases hzero : dbN + dmN = 0
      · let u0 : ℤ := ((tN - 3 : ℕ) : ℤ)
        have hu0 : 0 ≤ u0 := Nat.cast_nonneg _
        have hn3Z : ((n - 3 : ℕ) : ℤ) = 2 * (3 + u0) - 3 := by dsimp [u0, tN]; omega
        have hn4Z : ((n - 4 : ℕ) : ℤ) = 2 * (3 + u0) - 4 := by dsimp [u0, tN]; omega
        have hn1Z : ((n - 1 : ℕ) : ℤ) = 2 * (3 + u0) - 1 := by dsimp [u0, tN]; omega
        have hn2Z : ((n - 2 : ℕ) : ℤ) = 2 * (3 + u0) - 2 := by dsimp [u0, tN]; omega
        have hbZ : b = 3 + u0 := by dsimp [b, u0, dbN, dmN, tN] at hzero ⊢; omega
        have hmZ : m = 1 := by dsimp [m, dbN, dmN] at hzero ⊢; omega
        have haZ : a = (2 * (3 + u0) - 2) * (3 + u0) - 1 := by
          have htmp := ha_defZ; rw [hn2Z, hbZ, hmZ] at htmp; linarith
        dsimp [CZ, G3]
        rw [hk_eq1, hn3Z, hn4Z, hn1Z, hn2Z, haZ, hbZ, hmZ]
        have hid : (2 * (3 + u0) - 3) *
              (2 * ((2 * (3 + u0) - 2) * (3 + u0) - 1) - (2 * (3 + u0) - 4) * (3 + u0)) *
              (2 * ((2 * (3 + u0) - 2) * (3 + u0) - 1) * 1 *
                  ((2 * (3 + u0) - 1) * ((3 + u0) - 1) - ((2 * (3 + u0) - 2) * (3 + u0) - 1)) +
                (2 * (3 + u0) - 1) * (2 * (3 + u0) - 2) * 1 ^ 2 * ((3 + u0) - 1)) -
            1 ^ 2 * ((2 * (3 + u0) - 2) * (3 + u0) - 1) ^ 2 = 743 + u0 * (1676 + u0 * (1444 + u0 * (588 + u0 * (112 + u0 * (8))))) := by ring
        rw [hid]; positivity
      · let db : ℤ := (dbN : ℤ)
        let dm : ℤ := (dmN : ℤ)
        let r_rem : ℤ := ((tN - 2 - (dbN + dmN) : ℕ) : ℤ)
        have hdb : 0 ≤ db := Nat.cast_nonneg _
        have hdm : 0 ≤ dm := Nat.cast_nonneg _
        have hrr : 0 ≤ r_rem := Nat.cast_nonneg _
        have hn3Z : ((n - 3 : ℕ) : ℤ) = 2 * (2 + db + dm + r_rem) - 3 := by
          dsimp [db, dm, r_rem, dbN, dmN, tN]; omega
        have hn4Z : ((n - 4 : ℕ) : ℤ) = 2 * (2 + db + dm + r_rem) - 4 := by
          dsimp [db, dm, r_rem, dbN, dmN, tN]; omega
        have hn1Z : ((n - 1 : ℕ) : ℤ) = 2 * (2 + db + dm + r_rem) - 1 := by
          dsimp [db, dm, r_rem, dbN, dmN, tN]; omega
        have hn2Z : ((n - 2 : ℕ) : ℤ) = 2 * (2 + db + dm + r_rem) - 2 := by
          dsimp [db, dm, r_rem, dbN, dmN, tN]; omega
        have hbZ : b = (2 + db + dm + r_rem) + db := by
          dsimp [b, db, dm, r_rem, dbN, dmN, tN]; omega
        have hmZ : m = 1 + dm := by dsimp [m, dm, dmN]; omega
        have haZ : a = (2 * (2 + db + dm + r_rem) - 2) * ((2 + db + dm + r_rem) + db) - (1 + dm) := by
          have htmp := ha_defZ; rw [hn2Z, hbZ, hmZ] at htmp; linarith
        dsimp [CZ, G3]
        rw [hk_eq1, hn3Z, hn4Z, hn1Z, hn2Z, haZ, hbZ, hmZ]
        exact ns_ev_pos_cert hdb hdm hrr
    · let tN : ℕ := n / 2
      have ht2 : 2 ≤ tN := by dsimp [tN]; omega
      let dbN : ℕ := bN - tN
      let dmN : ℕ := mN - 1
      have hrem_ge : dbN + dmN ≤ tN - 1 := by dsimp [dbN, dmN, tN]; omega
      by_cases hdb_pos : 1 ≤ dbN
      · let u0 : ℤ := ((dbN - 1 : ℕ) : ℤ)
        let dm : ℤ := (dmN : ℤ)
        let r_rem : ℤ := ((tN - 1 - (dbN + dmN) : ℕ) : ℤ)
        have hu0 : 0 ≤ u0 := Nat.cast_nonneg _
        have hdm : 0 ≤ dm := Nat.cast_nonneg _
        have hrr : 0 ≤ r_rem := Nat.cast_nonneg _
        have hn3Z : ((n - 3 : ℕ) : ℤ) = 2 * (1 + (1 + u0) + dm + r_rem) + 1 - 3 := by
          dsimp [u0, dm, r_rem, dbN, dmN, tN]; omega
        have hn4Z : ((n - 4 : ℕ) : ℤ) = 2 * (1 + (1 + u0) + dm + r_rem) + 1 - 4 := by
          dsimp [u0, dm, r_rem, dbN, dmN, tN]; omega
        have hn1Z : ((n - 1 : ℕ) : ℤ) = 2 * (1 + (1 + u0) + dm + r_rem) + 1 - 1 := by
          dsimp [u0, dm, r_rem, dbN, dmN, tN]; omega
        have hn2Z : ((n - 2 : ℕ) : ℤ) = 2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2 := by
          dsimp [u0, dm, r_rem, dbN, dmN, tN]; omega
        have hbZ : b = (1 + (1 + u0) + dm + r_rem) + (1 + u0) := by
          dsimp [b, u0, dm, r_rem, dbN, dmN, tN]; omega
        have hmZ : m = 1 + dm := by dsimp [m, dm, dmN]; omega
        have haZ : a = (2 * (1 + (1 + u0) + dm + r_rem) + 1 - 2) *
            ((1 + (1 + u0) + dm + r_rem) + (1 + u0)) - (1 + dm) := by
          have htmp := ha_defZ; rw [hn2Z, hbZ, hmZ] at htmp; linarith
        dsimp [CZ, G3]
        rw [hk_eq1, hn3Z, hn4Z, hn1Z, hn2Z, haZ, hbZ, hmZ]
        exact ns_od_db_cert hu0 hdm hrr
      · have hdb0 : dbN = 0 := by omega
        by_cases hdm_pos : 1 ≤ dmN
        · let u0 : ℤ := ((dmN - 1 : ℕ) : ℤ)
          let r_rem : ℤ := ((tN - 1 - dmN : ℕ) : ℤ)
          have hu0 : 0 ≤ u0 := Nat.cast_nonneg _
          have hrr : 0 ≤ r_rem := Nat.cast_nonneg _
          have hn3Z : ((n - 3 : ℕ) : ℤ) = 2 * (1 + (1 + u0) + r_rem) + 1 - 3 := by
            dsimp [u0, r_rem, dbN, dmN, tN] at hdb0 ⊢; omega
          have hn4Z : ((n - 4 : ℕ) : ℤ) = 2 * (1 + (1 + u0) + r_rem) + 1 - 4 := by
            dsimp [u0, r_rem, dbN, dmN, tN] at hdb0 ⊢; omega
          have hn1Z : ((n - 1 : ℕ) : ℤ) = 2 * (1 + (1 + u0) + r_rem) + 1 - 1 := by
            dsimp [u0, r_rem, dbN, dmN, tN] at hdb0 ⊢; omega
          have hn2Z : ((n - 2 : ℕ) : ℤ) = 2 * (1 + (1 + u0) + r_rem) + 1 - 2 := by
            dsimp [u0, r_rem, dbN, dmN, tN] at hdb0 ⊢; omega
          have hbZ : b = 1 + (1 + u0) + r_rem := by
            dsimp [b, u0, r_rem, dbN, dmN, tN] at hdb0 ⊢; omega
          have hmZ : m = 1 + (1 + u0) := by dsimp [m, u0, dmN]; omega
          have haZ : a = (2 * (1 + (1 + u0) + r_rem) + 1 - 2) * (1 + (1 + u0) + r_rem) -
              (1 + (1 + u0)) := by
            have htmp := ha_defZ; rw [hn2Z, hbZ, hmZ] at htmp; linarith
          dsimp [CZ, G3]
          rw [hk_eq1, hn3Z, hn4Z, hn1Z, hn2Z, haZ, hbZ, hmZ]
          exact ns_od_dm_cert hu0 hrr
        · have hdm0 : dmN = 0 := by omega
          let u0 : ℤ := ((tN - 2 : ℕ) : ℤ)
          have hu0 : 0 ≤ u0 := Nat.cast_nonneg _
          have hn3Z : ((n - 3 : ℕ) : ℤ) = 2 * (2 + u0) + 1 - 3 := by dsimp [u0, tN]; omega
          have hn4Z : ((n - 4 : ℕ) : ℤ) = 2 * (2 + u0) + 1 - 4 := by dsimp [u0, tN]; omega
          have hn1Z : ((n - 1 : ℕ) : ℤ) = 2 * (2 + u0) + 1 - 1 := by dsimp [u0, tN]; omega
          have hn2Z : ((n - 2 : ℕ) : ℤ) = 2 * (2 + u0) + 1 - 2 := by dsimp [u0, tN]; omega
          have hbZ : b = 2 + u0 := by dsimp [b, u0, dbN, tN] at hdb0 ⊢; omega
          have hmZ : m = 1 := by dsimp [m, dmN] at hdm0 ⊢; omega
          have haZ : a = (2 * (2 + u0) + 1 - 2) * (2 + u0) - 1 := by
            have htmp := ha_defZ; rw [hn2Z, hbZ, hmZ] at htmp; linarith
          dsimp [CZ, G3]
          rw [hk_eq1, hn3Z, hn4Z, hn1Z, hn2Z, haZ, hbZ, hmZ]
          have hid : (2 * (2 + u0) + 1 - 3) *
                (2 * ((2 * (2 + u0) + 1 - 2) * (2 + u0) - 1) -
                  (2 * (2 + u0) + 1 - 4) * (2 + u0)) *
                (2 * ((2 * (2 + u0) + 1 - 2) * (2 + u0) - 1) * 1 *
                    ((2 * (2 + u0) + 1 - 1) * ((2 + u0) - 1) -
                      ((2 * (2 + u0) + 1 - 2) * (2 + u0) - 1)) +
                  (2 * (2 + u0) + 1 - 1) * (2 * (2 + u0) + 1 - 2) * 1 ^ 2 * ((2 + u0) - 1)) -
              1 ^ 2 * ((2 * (2 + u0) + 1 - 2) * (2 + u0) - 1) ^ 2 = 7 + u0 * (30 + u0 * (43 + u0 * (24 + u0 * (4)))) := by ring
          rw [hid]; positivity
  · exact near_skewed_G3_high hn hmb hlo ha_def hk_lt_b hC_pos (by omega)

theorem profile_size_le_blackburnBound_of_near_skewed {q n : ℕ} (hn : 5 ≤ n)
    (hq : blackburnThreshold n ≤ q) (F : FeasibleProfile q n) (_hle : F.r 1 ≤ F.l 1)
    (hlo : (n - 3) * F.r 1 ≤ F.l 1) (hhi : F.l 1 + 1 ≤ (n - 2) * F.r 1) :
    F.size ≤ blackburnBound n q := by
  have hsum := F.level1_sum
  have hl1 := F.l1_pos
  have hr1 := F.r1_pos
  set aN : ℕ := F.l 1
  set bN : ℕ := F.r 1
  set mN : ℕ := (n - 2) * bN - aN
  have hm1 : 1 ≤ mN := by dsimp [mN]; omega
  have hmb : mN ≤ bN := by
    have : (n - 2) * bN = (n - 3) * bN + bN := by
      have : n - 2 = (n - 3) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    dsimp [mN]; omega
  have ha_def : aN + mN = (n - 2) * bN := by dsimp [mN]; omega
  have hb_ge_half : n / 2 ≤ bN := by
    by_contra hlt
    have hb_max : bN ≤ n / 2 - 1 := by omega
    have hq_ub : q + 1 ≤ (n - 1) * (n / 2 - 1) := by
      have h1 : (n - 2) * bN + bN = (n - 1) * bN := by
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have h2 : (n - 1) * bN ≤ (n - 1) * (n / 2 - 1) := Nat.mul_le_mul_left _ hb_max
      omega
    have hq0_def := blackburnThreshold_of_ge_five hn
    have hcmp : (n - 1) * (n / 2 - 1) ≤ blackburnThreshold n := by
      rw [hq0_def]
      rcases eq_or_lt_of_le hn with rfl | hn6
      · decide
      · set t : ℕ := n / 2
        have ht3 : 3 ≤ t := by dsimp [t]; omega
        have hpar : n = 2 * t ∨ n = 2 * t + 1 := by dsimp [t]; omega
        rcases hpar with hev | hod
        · have h1 : (2 * t + 1) / 2 = t := by omega
          rw [hev, h1]
          zify [(by omega : 1 ≤ 2 * t), (by omega : 1 ≤ t), (by omega : 2 ≤ t)]
          nlinarith
        · have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
          rw [hod, h1]
          zify [(by omega : 1 ≤ 2 * t + 1), (by omega : 1 ≤ t), (by omega : 2 ≤ t)]
          nlinarith
    omega
  set kN : ℕ := max 1 ((bN + mN) / n)
  have hk1 : 1 ≤ kN := le_max_left _ _
  have hk_lt_b : kN < bN := by
    dsimp [kN]
    apply max_lt
    · omega
    · have h2b : bN + mN ≤ 2 * bN := by omega
      have hdiv : (bN + mN) / n ≤ (2 * bN) / n := Nat.div_le_div_right h2b
      have hlt : (2 * bN) / n < bN := by
        apply Nat.div_lt_of_lt_mul
        have : 2 * bN < 5 * bN := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hn)
      exact lt_of_le_of_lt hdiv hlt
  set sN : ℕ := aN + kN
  have hs1 : 1 ≤ sN := by dsimp [sN]; omega
  have hsq : sN < q := by dsimp [sN]; omega
  have hqs_eq : q - sN = bN - kN := by dsimp [sN]; omega
  suffices hmain : F.size ≤ sN ^ (n - 1) * (bN - kN) by
    rw [← hqs_eq] at hmain
    exact hmain.trans (le_blackburnBound n q sN hs1 hsq)
  have hquad := near_skewed_quadratic_bound hn F hlo
  set a : ℤ := (aN : ℤ)
  set b : ℤ := (bN : ℤ)
  set m : ℤ := (mN : ℤ)
  set k : ℤ := (kN : ℤ)
  set l2 : ℤ := (F.l 2 : ℤ)
  set CZ : ℤ := ((n - 3 : ℕ) : ℤ) * (2 * a - ((n - 4 : ℕ) : ℤ) * b)
  have hC_pos : 0 < CZ := by
    dsimp [CZ]
    apply mul_pos (by omega)
    have : (n - 4) * bN < 2 * aN := by
      have : (n - 4) * bN ≤ (n - 3) * bN := Nat.mul_le_mul_right _ (by omega)
      omega
    dsimp [a, b]; omega
  have hpeak : 2 * CZ * ((F.size : ℤ) - a ^ (n - 1) * b) ≤ m ^ 2 * a ^ (n - 1) := by
    have hmulC := mul_le_mul_of_nonneg_left hquad (le_of_lt hC_pos)
    have hm_eq : ((n - 2 : ℕ) : ℤ) * b - a = m := by
      dsimp [a, b, m]; zify at ha_def; linarith
    have hp3 : a ^ (n - 3) = a ^ (n - 5) * a ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hp4 : a ^ (n - 5) * a ^ 4 = a ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hsq : 0 ≤ (m * a ^ 2 - CZ * l2) ^ 2 := sq_nonneg _
    have hid : CZ * (2 * (((n - 2 : ℕ) : ℤ) * b - a) * a ^ (n - 3) * l2 -
        ((n - 3 : ℕ) : ℤ) * a ^ (n - 5) * (2 * a - ((n - 4 : ℕ) : ℤ) * b) * l2 ^ 2) =
        a ^ (n - 5) * (m ^ 2 * a ^ 4 - (m * a ^ 2 - CZ * l2) ^ 2) := by
      rw [hm_eq, hp3]; dsimp [CZ]; ring
    have ha5_nn : 0 ≤ a ^ (n - 5) := pow_nonneg (Nat.cast_nonneg _) _
    have hsub_le : a ^ (n - 5) * (m ^ 2 * a ^ 4 - (m * a ^ 2 - CZ * l2) ^ 2) ≤
        a ^ (n - 5) * (m ^ 2 * a ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith) ha5_nn
    have hrhs_eq : a ^ (n - 5) * (m ^ 2 * a ^ 4) = m ^ 2 * a ^ (n - 1) := by
      rw [← hp4]; ring
    linarith
  have hbin := pow_add_ge_three_term aN kN (n - 1) (by omega)
  have hbinZ : a ^ (n - 3) *
      (2 * a * k * (((n - 1 : ℕ) : ℤ) * (b - k) - a) +
        ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * (b - k)) ≤
      2 * ((sN : ℤ) ^ (n - 1) * (b - k) - a ^ (n - 1) * b) := by
    have hmul := Nat.mul_le_mul_right (bN - kN) hbin
    have hsub1 : n - 1 - 1 = n - 2 := by omega
    have hsub2 : n - 1 - 2 = n - 3 := by omega
    rw [hsub1, hsub2] at hmul
    have hmulZ : (((2 * aN ^ (n - 1) + 2 * (n - 1) * aN ^ (n - 2) * kN +
          (n - 1) * (n - 2) * aN ^ (n - 3) * kN ^ 2) * (bN - kN) : ℕ) : ℤ) ≤
        (((2 * (aN + kN) ^ (n - 1) * (bN - kN)) : ℕ) : ℤ) := Nat.cast_le.mpr hmul
    have hbkZ : ((bN - kN : ℕ) : ℤ) = b - k := Int.ofNat_sub (le_of_lt hk_lt_b)
    have hsZ : (aN + kN : ℕ) = sN := rfl
    rw [hsZ] at hmulZ
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hbkZ] at hmulZ
    change (2 * a ^ (n - 1) + 2 * ((n - 1 : ℕ) : ℤ) * a ^ (n - 2) * k +
        ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * a ^ (n - 3) * k ^ 2) * (b - k) ≤
      2 * (sN : ℤ) ^ (n - 1) * (b - k) at hmulZ
    have hp1 : a ^ (n - 1) = a ^ (n - 3) * a ^ 2 := by rw [← pow_add]; congr 1; omega
    have hp2 : a ^ (n - 2) = a ^ (n - 3) * a := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
    rw [hp1, hp2] at hmulZ
    rw [hp1]
    linarith
  set G3 : ℤ := 2 * a * k * (((n - 1 : ℕ) : ℤ) * (b - k) - a) +
    ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * k ^ 2 * (b - k)
  suffices hG3_dom : m ^ 2 * a ^ 2 ≤ CZ * G3 by
    have ha3_nn : 0 ≤ a ^ (n - 3) := pow_nonneg (Nat.cast_nonneg _) _
    have hdom_pow : m ^ 2 * a ^ (n - 1) ≤ CZ * (a ^ (n - 3) * G3) := by
      have hp1 : a ^ (n - 1) = a ^ (n - 3) * a ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [hp1]
      calc
        m ^ 2 * (a ^ (n - 3) * a ^ 2) = a ^ (n - 3) * (m ^ 2 * a ^ 2) := by ring
        _ ≤ a ^ (n - 3) * (CZ * G3) := mul_le_mul_of_nonneg_left hG3_dom ha3_nn
        _ = CZ * (a ^ (n - 3) * G3) := by ring
    have hchain : 2 * CZ * ((F.size : ℤ) - a ^ (n - 1) * b) ≤
        2 * CZ * ((sN : ℤ) ^ (n - 1) * (b - k) - a ^ (n - 1) * b) := by
      have hmul2 := mul_le_mul_of_nonneg_left hbinZ (le_of_lt hC_pos)
      linarith
    have hleZ' : (F.size : ℤ) - a ^ (n - 1) * b ≤
        (sN : ℤ) ^ (n - 1) * (b - k) - a ^ (n - 1) * b :=
      le_of_mul_le_mul_left hchain (by positivity)
    have hleZ : (F.size : ℤ) ≤ (sN : ℤ) ^ (n - 1) * (b - k) := by linarith
    have hbk : ((bN - kN : ℕ) : ℤ) = b - k := Int.ofNat_sub (le_of_lt hk_lt_b)
    rw [← hbk] at hleZ
    exact_mod_cast hleZ
  exact near_skewed_G3_dom hn hm1 hmb hlo ha_def hb_ge_half hk_lt_b hC_pos

private lemma five_mod5_cert {q : ℕ} (hq : 4 ≤ q) (hq7 : q ≠ 7) :
    let sN : ℕ := min (q - 1) ((4 * q + 2) / 5)
    81 * (q : ℤ) ^ 5 ≤ 1024 * ((sN : ℤ) ^ 4 * ((q : ℤ) - sN)) := by
  dsimp only
  let sN : ℕ := min (q - 1) ((4 * q + 2) / 5)
  by_cases hq6 : q = 6
  · subst hq6; dsimp [sN]; norm_num
  · have hs_eq : sN = (4 * q + 2) / 5 := by dsimp [sN]; omega
    have hmod : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
    suffices hdiff : 0 ≤ 1024 * (sN : ℤ) ^ 4 * ((q : ℤ) - sN) - 81 * (q : ℤ) ^ 5 by
      linarith
    rcases hmod with hm0 | hm1 | hm2 | hm3 | hm4
    · let u : ℤ := ((q / 5 - 1 : ℕ) : ℤ)
      have hu : 0 ≤ u := Nat.cast_nonneg _
      have hq_u : (q : ℤ) = 5 * (1 + u) + 0 := by dsimp [u]; omega
      have hs_u : (sN : ℤ) = 4 * (1 + u) + 0 := by rw [hs_eq]; dsimp [u]; omega
      rw [hq_u, hs_u]
      have hid : 1024 * (4 * (1 + u) + 0) ^ 4 * ((5 * (1 + u) + 0) - (4 * (1 + u) + 0)) -
          81 * (5 * (1 + u) + 0) ^ 5 = 9019 + u * (45095 + u * (90190 + u * (90190 + u * (45095 + u * (9019))))) := by ring
      rw [hid]; positivity
    · let u : ℤ := ((q / 5 - 1 : ℕ) : ℤ)
      have hu : 0 ≤ u := Nat.cast_nonneg _
      have hq_u : (q : ℤ) = 5 * (1 + u) + 1 := by dsimp [u]; omega
      have hs_u : (sN : ℤ) = 4 * (1 + u) + 1 := by rw [hs_eq]; dsimp [u]; omega
      rw [hq_u, hs_u]
      have hid : 1024 * (4 * (1 + u) + 1) ^ 4 * ((5 * (1 + u) + 1) - (4 * (1 + u) + 1)) -
          81 * (5 * (1 + u) + 1) ^ 5 = 10144 + u * (63600 + u * (131600 + u * (123320 + u * (54114 + u * (9019))))) := by ring
      rw [hid]; positivity
    · let u : ℤ := ((q / 5 - 2 : ℕ) : ℤ)
      have hu : 0 ≤ u := Nat.cast_nonneg _
      have hq_u : (q : ℤ) = 5 * (2 + u) + 2 := by dsimp [u]; omega
      have hs_u : (sN : ℤ) = 4 * (2 + u) + 2 := by rw [hs_eq]; dsimp [u]; omega
      rw [hq_u, hs_u]
      have hid : 1024 * (4 * (2 + u) + 2) ^ 4 * ((5 * (2 + u) + 2) - (4 * (2 + u) + 2)) -
          81 * (5 * (2 + u) + 2) ^ 5 = 324608 + u * (1017600 + u * (1052800 + u * (493280 + u * (108228 + u * (9019))))) := by ring
      rw [hid]; positivity
    · let u : ℤ := ((q / 5 - 1 : ℕ) : ℤ)
      have hu : 0 ≤ u := Nat.cast_nonneg _
      have hq_u : (q : ℤ) = 5 * (1 + u) + 3 := by dsimp [u]; omega
      have hs_u : (sN : ℤ) = 4 * (1 + u) + 2 := by rw [hs_eq]; dsimp [u]; omega
      rw [hq_u, hs_u]
      have hid : 1024 * (4 * (1 + u) + 2) ^ 4 * ((5 * (1 + u) + 3) - (4 * (1 + u) + 2)) -
          81 * (5 * (1 + u) + 3) ^ 5 = u * (110592 + u * (248832 + u * (204672 + u * (72152 + u * (9019))))) := by ring
      rw [hid]; positivity
    · let u : ℤ := (q / 5 : ℤ)
      have hu : 0 ≤ u := Nat.cast_nonneg _
      have hq_u : (q : ℤ) = 5 * (0 + u) + 4 := by dsimp [u]; omega
      have hs_u : (sN : ℤ) = 4 * (0 + u) + 3 := by rw [hs_eq]; dsimp [u]; omega
      rw [hq_u, hs_u]
      have hid : 1024 * (4 * (0 + u) + 3) ^ 4 * ((5 * (0 + u) + 4) - (4 * (0 + u) + 3)) -
          81 * (5 * (0 + u) + 4) ^ 5 = u * (6912 + u * (31104 + u * (51168 + u * (36076 + u * (9019))))) := by ring
      rw [hid]; positivity

private lemma five_f0_cert {uZ vZ : ℤ} (huZ : 0 ≤ uZ) (hvZ : 0 ≤ vZ) :
    0 ≤ 81 * (2 * (2 * uZ + vZ + 1) - (uZ + vZ + 1)) *
        ((2 * uZ + vZ + 1) + (uZ + vZ + 1)) ^ 5 -
      256 * (2 * uZ + vZ + 1) ^ 4 *
        (((2 * uZ + vZ + 1) + (uZ + vZ + 1)) ^ 2 + 4 * (uZ + vZ + 1) ^ 2) := by
  have hid : 81 * (2 * (2 * uZ + vZ + 1) - (uZ + vZ + 1)) *
        ((2 * uZ + vZ + 1) + (uZ + vZ + 1)) ^ 5 -
      256 * (2 * uZ + vZ + 1) ^ 4 *
        (((2 * uZ + vZ + 1) + (uZ + vZ + 1)) ^ 2 + 4 * (uZ + vZ + 1) ^ 2) = 544 + vZ * (3264 + vZ * (8160 + vZ * (10880 + vZ * (8160 + vZ * (3264 + vZ * (544)))))) + uZ * (5712 + vZ * (28560 + vZ * (57120 + vZ * (57120 + vZ * (28560 + vZ * (5712))))) + uZ * (23200 + vZ * (92800 + vZ * (139200 + vZ * (92800 + vZ * (23200)))) + uZ * (47400 + vZ * (142200 + vZ * (142200 + vZ * (47400))) + uZ * (51570 + vZ * (103140 + vZ * (51570)) + uZ * (28097 + vZ * (28097) + uZ * (5801)))))) := by ring
  rw [hid]; positivity

private lemma five_f1_cert {uZ vZ : ℤ} (huZ : 0 ≤ uZ) (hvZ : 0 ≤ vZ) :
    0 ≤ 81 * ((2 * uZ + vZ + 1) + (uZ + vZ + 1)) ^ 5 -
      2048 * (2 * uZ + vZ + 1) ^ 3 * (uZ + vZ + 1) ^ 2 := by
  have hid : 81 * ((2 * uZ + vZ + 1) + (uZ + vZ + 1)) ^ 5 -
      2048 * (2 * uZ + vZ + 1) ^ 3 * (uZ + vZ + 1) ^ 2 = 544 + vZ * (2720 + vZ * (5440 + vZ * (5440 + vZ * (2720 + vZ * (544))))) + uZ * (3056 + vZ * (12224 + vZ * (18336 + vZ * (12224 + vZ * (3056)))) + uZ * (7120 + vZ * (21360 + vZ * (21360 + vZ * (7120))) + uZ * (9656 + vZ * (19312 + vZ * (9656)) + uZ * (8266 + vZ * (8266) + uZ * (3299))))) := by ring
  rw [hid]; positivity

theorem maxNonOverlappingCard_five_eq_blackburnBound {q : ℕ} (hq : 4 ≤ q) :
    maxNonOverlappingCard q 5 = blackburnBound 5 q := by
  apply le_antisymm _ (blackburnBound_le_maxNonOverlappingCard (by omega))
  apply maxNonOverlappingCard_le_of_profile_bound (by omega) (by omega)
  intro F hle
  by_cases hskew : 3 * F.r 1 ≤ F.l 1
  · exact profile_size_le_blackburnBound_of_skewed (by omega) F hskew
  · by_cases hnear : 2 * F.r 1 ≤ F.l 1
    · exact profile_size_le_blackburnBound_of_near_skewed (by omega)
        (by simpa [blackburnThreshold] using hq) F hle hnear (by omega)
    · have h2 := F.level_step 2 (by omega) (by omega)
      have h3 := F.level_step 3 (by omega) (by omega)
      have h4 := F.level_step 4 (by omega) (by omega)
      rw [show (2 - 1 : ℕ) = 1 from rfl, sum_Icc_one_one] at h2
      rw [show (3 - 1 : ℕ) = 2 from rfl, sum_Icc_one_two] at h3
      rw [show (4 - 1 : ℕ) = 3 from rfl, sum_Icc_one_three] at h4
      have hsz : F.size = F.l 1 * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * F.r 1 := by
        unfold FeasibleProfile.size
        exact sum_Icc_one_four (fun j => F.l j * F.r (5 - j))
      have hsum := F.level1_sum
      have hl1 := F.l1_pos
      have hr1 := F.r1_pos
      let a : ℤ := (F.l 1 : ℤ)
      let b : ℤ := (F.r 1 : ℤ)
      let x : ℤ := (F.l 2 : ℤ)
      let u3 : ℤ := (F.l 3 : ℤ)
      let s4 : ℤ := (F.l 4 : ℤ)
      have hab : b ≤ a := by dsimp [a, b]; exact_mod_cast hle
      have ha_lt : a ≤ 2 * b - 1 := by
        have : F.l 1 + 1 ≤ 2 * F.r 1 := by omega
        dsimp [a, b]; omega
      have hb2 : 2 ≤ F.r 1 := by omega
      have hr2Z : (F.r 2 : ℤ) = a * b - x := by
        have : (F.l 2 : ℤ) + F.r 2 = a * b := by dsimp [a, b]; exact_mod_cast h2
        dsimp [x]; linarith
      set TZ : ℤ := a * (a * b - x) + x * b
      have hTZ_eq : (F.l 3 : ℤ) + F.r 3 = TZ := by
        have : (F.l 3 : ℤ) + F.r 3 = a * F.r 2 + x * b := by
          dsimp [a, b, x]; exact_mod_cast h3
        rw [hr2Z] at this; exact this
      have hr3Z : (F.r 3 : ℤ) = TZ - u3 := by dsimp [u3]; linarith
      have hr4Z : (F.r 4 : ℤ) = a * (TZ - u3) + x * (a * b - x) + u3 * b - s4 := by
        have : (F.l 4 : ℤ) + F.r 4 = a * F.r 3 + x * F.r 2 + u3 * b := by
          dsimp [a, b, x, u3]; exact_mod_cast h4
        rw [hr3Z, hr2Z] at this; dsimp [s4]; linarith
      have hu3_nn : 0 ≤ u3 := Nat.cast_nonneg _
      have hu3_le : u3 ≤ TZ := by
        have : (0 : ℤ) ≤ F.r 3 := Nat.cast_nonneg _
        linarith
      have hs4_nn : 0 ≤ s4 := Nat.cast_nonneg _
      set F0 : ℤ := a ^ 4 * b + a ^ 2 * (3 * b - a) * x - (2 * a - b) * x ^ 2
      set F1 : ℤ := 2 * a ^ 3 * b ^ 2 - 2 * a * b * (a - b) * x - b * x ^ 2
      have hsz_lin : TZ * (F.size : ℤ) ≤ (TZ - u3) * F0 + u3 * F1 := by
        have hsz' : (F.size : ℤ) = a * F.r 4 + x * F.r 3 + u3 * F.r 2 + s4 * b := by
          dsimp [a, b, x, u3, s4]; exact_mod_cast hsz
        rw [hsz', hr4Z, hr3Z, hr2Z]
        have hid : TZ * (a * (a * (TZ - u3) + x * (a * b - x) + u3 * b - s4) +
              x * (TZ - u3) + u3 * (a * b - x) + s4 * b) =
            (TZ - u3) * F0 + u3 * F1 - TZ * (a - b) * s4 := by
          dsimp [TZ, F0, F1]; ring
        have hdrop : 0 ≤ TZ * (a - b) * s4 :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs4_nn
        linarith
      have hTZ_pos : 0 < TZ := by
        have hx_le : x ≤ a * b := by
          have : (0 : ℤ) ≤ F.r 2 := Nat.cast_nonneg _
          linarith
        have hx_nn : 0 ≤ x := Nat.cast_nonneg _
        have hb_pos : 1 ≤ b := by dsimp [b]; omega
        have ha_pos : 2 ≤ a := by dsimp [a]; omega
        dsimp [TZ]
        by_cases hx0 : x = 0
        · rw [hx0]
          have : 0 < a * b := mul_pos (by linarith) (by linarith)
          nlinarith
        · have hx1 : 1 ≤ x := by dsimp [x] at hx0 ⊢; omega
          have h1 : 0 ≤ a * (a * b - x) := mul_nonneg (by linarith) (by linarith)
          have h2 : 0 < x * b := mul_pos (by linarith) (by linarith)
          linarith
      have hF1_le : F1 ≤ 2 * a ^ 3 * b ^ 2 := by
        dsimp [F1]
        have hx_nn : 0 ≤ x := Nat.cast_nonneg _
        have h1 : 0 ≤ 2 * a * b * (a - b) * x :=
          mul_nonneg (mul_nonneg (by dsimp [a, b]; positivity) (by linarith)) hx_nn
        have h2 : 0 ≤ b * x ^ 2 := mul_nonneg (by dsimp [b]; positivity) (sq_nonneg x)
        linarith
      have hF0_quad : 4 * (2 * a - b) * F0 ≤ a ^ 4 * ((a + b) ^ 2 + 4 * b ^ 2) := by
        dsimp [F0]
        have hsq : 0 ≤ (a ^ 2 * (3 * b - a) - 2 * (2 * a - b) * x) ^ 2 := sq_nonneg _
        linarith
      by_cases hq7 : q = 7
      · have ha4 : F.l 1 = 4 := by omega
        have hb3 : F.r 1 = 3 := by omega
        have haZ : a = 4 := by dsimp [a]; exact_mod_cast ha4
        have hbZ : b = 3 := by dsimp [b]; exact_mod_cast hb3
        have hF1_7 : F1 ≤ 5 ^ 4 * 2 := by rw [haZ, hbZ] at hF1_le; linarith
        have hF0_7 : F0 ≤ 5 ^ 4 * 2 := by rw [haZ, hbZ] at hF0_quad; linarith
        have hcomb : TZ * (F.size : ℤ) ≤ TZ * (5 ^ 4 * 2) := by
          calc
            TZ * (F.size : ℤ) ≤ (TZ - u3) * F0 + u3 * F1 := hsz_lin
            _ ≤ (TZ - u3) * (5 ^ 4 * 2) + u3 * (5 ^ 4 * 2) :=
                add_le_add (mul_le_mul_of_nonneg_left hF0_7 (by linarith))
                  (mul_le_mul_of_nonneg_left hF1_7 hu3_nn)
            _ = TZ * (5 ^ 4 * 2) := by ring
        have hsz7 : F.size ≤ 5 ^ 4 * (7 - 5) := by
          have := le_of_mul_le_mul_left hcomb hTZ_pos
          exact_mod_cast this
        subst hq7
        exact hsz7.trans (le_blackburnBound 5 7 5 (by omega) (by omega))
      · let uZ : ℤ := ((F.l 1 - F.r 1 : ℕ) : ℤ)
        let vZ : ℤ := ((2 * F.r 1 - 1 - F.l 1 : ℕ) : ℤ)
        have huZ : 0 ≤ uZ := Nat.cast_nonneg _
        have hvZ : 0 ≤ vZ := Nat.cast_nonneg _
        have hb_uv : b = uZ + vZ + 1 := by dsimp [b, uZ, vZ]; omega
        have ha_uv : a = 2 * uZ + vZ + 1 := by dsimp [a, uZ, vZ]; omega
        have hqZ : (q : ℤ) = a + b := by dsimp [a, b]; exact_mod_cast hsum.symm
        have hF0_81 : 1024 * F0 ≤ 81 * (q : ℤ) ^ 5 := by
          have h2ab_pos : 0 < 2 * a - b := by linarith
          suffices hmul : 4 * (2 * a - b) * (1024 * F0) ≤ 4 * (2 * a - b) * (81 * (q : ℤ) ^ 5) by
            exact le_of_mul_le_mul_left hmul (by positivity)
          have h1 : 4 * (2 * a - b) * (1024 * F0) ≤ 1024 * (a ^ 4 * ((a + b) ^ 2 + 4 * b ^ 2)) := by
            linarith
          refine h1.trans ?_
          suffices hdiff : 0 ≤ 81 * (2 * a - b) * (a + b) ^ 5 -
              256 * a ^ 4 * ((a + b) ^ 2 + 4 * b ^ 2) by
            rw [hqZ]; linarith
          rw [ha_uv, hb_uv]
          exact five_f0_cert huZ hvZ
        have hF1_81 : 1024 * F1 ≤ 81 * (q : ℤ) ^ 5 := by
          have h1 : 1024 * F1 ≤ 2048 * a ^ 3 * b ^ 2 := by linarith
          refine h1.trans ?_
          suffices hdiff : 0 ≤ 81 * (a + b) ^ 5 - 2048 * a ^ 3 * b ^ 2 by
            rw [hqZ]; linarith
          rw [ha_uv, hb_uv]
          exact five_f1_cert huZ hvZ
        have hsz_81 : 1024 * (F.size : ℤ) ≤ 81 * (q : ℤ) ^ 5 := by
          have hcomb : TZ * (1024 * (F.size : ℤ)) ≤ TZ * (81 * (q : ℤ) ^ 5) := by
            calc
              TZ * (1024 * (F.size : ℤ))
                = 1024 * (TZ * (F.size : ℤ)) := by ring
              _ ≤ 1024 * ((TZ - u3) * F0 + u3 * F1) := by linarith
              _ = (TZ - u3) * (1024 * F0) + u3 * (1024 * F1) := by ring
              _ ≤ (TZ - u3) * (81 * (q : ℤ) ^ 5) + u3 * (81 * (q : ℤ) ^ 5) :=
                  add_le_add (mul_le_mul_of_nonneg_left hF0_81 (by linarith))
                    (mul_le_mul_of_nonneg_left hF1_81 hu3_nn)
              _ = TZ * (81 * (q : ℤ) ^ 5) := by ring
          exact le_of_mul_le_mul_left hcomb hTZ_pos
        have h81_le := five_mod5_cert hq hq7
        dsimp only at h81_le
        generalize hsN_def : min (q - 1) ((4 * q + 2) / 5) = sN at h81_le
        have hs1 : 1 ≤ sN := by rw [← hsN_def]; omega
        have hsq_lt : sN < q := by rw [← hsN_def]; omega
        have h1024 : 1024 * (F.size : ℤ) ≤ 1024 * ((sN : ℤ) ^ 4 * ((q : ℤ) - sN)) :=
          hsz_81.trans h81_le
        have hleZ : (F.size : ℤ) ≤ (sN : ℤ) ^ 4 * ((q : ℤ) - sN) :=
          le_of_mul_le_mul_left h1024 (by norm_num)
        have hsub : ((q - sN : ℕ) : ℤ) = (q : ℤ) - sN := Int.ofNat_sub (le_of_lt hsq_lt)
        rw [← hsub] at hleZ
        have hleN : F.size ≤ sN ^ 4 * (q - sN) := by exact_mod_cast hleZ
        exact hleN.trans (le_blackburnBound 5 q sN hs1 hsq_lt)

end TruthMines.NonOverlappingCodes
