/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.NonOverlappingCodes.ExactAlphabetThreshold

/-!
# Exact All-Alphabet Classifications of `S_7(q)` and `S_8(q)`

This module determines the exact maximum non-overlapping code size `S_n(q) = maxNonOverlappingCard q n`
for **every** alphabet size `q ≥ 2` at block lengths `n = 7` and `n = 8`, advancing Open Problem 2
of Chee (`arXiv:2611.28776`, Section IV).
-/

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-- Exact maximum non-overlapping code size `S_7(q)` for every alphabet size `q ≥ 2`. -/
def exactMaxCard7 (q : ℕ) : ℕ :=
  match q with
  | 2 => 5
  | 3 => 99
  | 4 => 829
  | 5 => 4181
  | 10 => 536750
  | 11 => 1068028
  | _ => blackburnBound 7 q

/-- Exact maximum non-overlapping code size `S_8(q)` for every alphabet size `q ≥ 2`. -/
def exactMaxCard8 (q : ℕ) : ℕ :=
  match q with
  | 2 => 8
  | 3 => 247
  | 4 => 2753
  | 5 => 17711
  | 6 => 79244
  | 12 => 20315879
  | 13 => 39104984
  | 20 => 1232802264
  | _ => blackburnBound 8 q

private lemma exactMaxCard7_of_ge_12 {q : ℕ} (hq : 12 ≤ q) :
    exactMaxCard7 q = blackburnBound 7 q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm]
  rfl

private lemma exactMaxCard8_of_ge_21 {q : ℕ} (hq : 21 ≤ q) :
    exactMaxCard8 q = blackburnBound 8 q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm]
  rfl

/-! ### Explicit profile witnesses for exceptional alphabet sizes -/

private def listAt1 (xs : List ℕ) (i : ℕ) : ℕ :=
  xs.getD (i - 1) 0

private abbrev ValidProfileLists (q n : ℕ) (ls rs : List ℕ) : Prop :=
  listAt1 ls 1 + listAt1 rs 1 = q ∧
  0 < listAt1 ls 1 ∧
  0 < listAt1 rs 1 ∧
  ∀ m ∈ Finset.Icc 2 (n - 1),
    listAt1 ls m + listAt1 rs m = ∑ i ∈ Finset.Icc 1 (m - 1), listAt1 ls i * listAt1 rs (m - i)

private def profileOfLists {q n : ℕ} {ls rs : List ℕ}
    (h : ValidProfileLists q n ls rs) : FeasibleProfile q n where
  l := listAt1 ls
  r := listAt1 rs
  level1_sum := h.1
  l1_pos := h.2.1
  r1_pos := h.2.2.1
  level_step m hm2 hmn := h.2.2.2 m (Finset.mem_Icc.mpr ⟨hm2, hmn⟩)

private lemma le_maxNonOverlappingCard_of_validLists {q n M : ℕ} (hn : 2 ≤ n)
    (ls rs : List ℕ) (h : ValidProfileLists q n ls rs)
    (hM : M ≤ (profileOfLists h).size) :
    M ≤ maxNonOverlappingCard q n := by
  obtain ⟨C, hC, hcard⟩ := exists_code_of_feasibleProfile hn (profileOfLists h)
  exact hM.trans (hcard ▸ card_le_maxNonOverlappingCard hC)

private lemma exactMaxCard7_le_maxNonOverlappingCard {q : ℕ} (_hq : 2 ≤ q) :
    exactMaxCard7 q ≤ maxNonOverlappingCard q 7 := by
  match q with
  | 2 => exact le_maxNonOverlappingCard_of_validLists (q := 2) (n := 7) (M := 5) (by norm_num) [1, 0, 1, 0, 2, 0] [1, 1, 0, 1, 0, 2] (by decide) (by decide)
  | 3 => exact le_maxNonOverlappingCard_of_validLists (q := 3) (n := 7) (M := 99) (by norm_num) [2, 1, 0, 0, 0, 0] [1, 1, 3, 7, 17, 41] (by decide) (by decide)
  | 4 => exact le_maxNonOverlappingCard_of_validLists (q := 4) (n := 7) (M := 829) (by norm_num) [3, 1, 0, 0, 0, 0] [1, 2, 7, 23, 76, 251] (by decide) (by decide)
  | 5 => exact le_maxNonOverlappingCard_of_validLists (q := 5) (n := 7) (M := 4181) (by norm_num) [4, 1, 0, 0, 0, 0] [1, 3, 13, 55, 233, 987] (by decide) (by decide)
  | 10 => exact le_maxNonOverlappingCard_of_validLists (q := 10) (n := 7) (M := 536750) (by norm_num) [8, 3, 0, 0, 0, 0] [2, 13, 110, 919, 7682, 64213] (by decide) (by decide)
  | 11 => exact le_maxNonOverlappingCard_of_validLists (q := 11) (n := 7) (M := 1068028) (by norm_num) [9, 2, 0, 0, 0, 0] [2, 16, 148, 1364, 12572, 115876] (by decide) (by decide)
  | 0 | 1 | 6 | 7 | 8 | 9 | _ + 12 =>
    dsimp [exactMaxCard7]
    exact blackburnBound_le_maxNonOverlappingCard (by norm_num)

private lemma exactMaxCard8_le_maxNonOverlappingCard {q : ℕ} (_hq : 2 ≤ q) :
    exactMaxCard8 q ≤ maxNonOverlappingCard q 8 := by
  match q with
  | 2 => exact le_maxNonOverlappingCard_of_validLists (q := 2) (n := 8) (M := 8) (by norm_num) [1, 0, 1, 1, 0, 3, 0] [1, 1, 0, 0, 2, 0, 3] (by decide) (by decide)
  | 3 => exact le_maxNonOverlappingCard_of_validLists (q := 3) (n := 8) (M := 247) (by norm_num) [2, 1, 1, 0, 0, 0, 0] [1, 1, 2, 6, 15, 38, 97] (by decide) (by decide)
  | 4 => exact le_maxNonOverlappingCard_of_validLists (q := 4) (n := 8) (M := 2753) (by norm_num) [3, 2, 0, 0, 0, 0, 0] [1, 1, 5, 17, 61, 217, 773] (by decide) (by decide)
  | 5 => exact le_maxNonOverlappingCard_of_validLists (q := 5) (n := 8) (M := 17711) (by norm_num) [4, 1, 0, 0, 0, 0, 0] [1, 3, 13, 55, 233, 987, 4181] (by decide) (by decide)
  | 6 => exact le_maxNonOverlappingCard_of_validLists (q := 6) (n := 8) (M := 79244) (by norm_num) [5, 1, 0, 0, 0, 0, 0] [1, 4, 21, 109, 566, 2939, 15261] (by decide) (by decide)
  | 12 => exact le_maxNonOverlappingCard_of_validLists (q := 12) (n := 8) (M := 20315879) (by norm_num) [10, 3, 0, 0, 0, 0, 0] [2, 17, 176, 1811, 18638, 191813, 1974044] (by decide) (by decide)
  | 13 => exact le_maxNonOverlappingCard_of_validLists (q := 13) (n := 8) (M := 39104984) (by norm_num) [11, 2, 0, 0, 0, 0, 0] [2, 20, 224, 2504, 27992, 312920, 3498104] (by decide) (by decide)
  | 20 => exact le_maxNonOverlappingCard_of_validLists (q := 20) (n := 8) (M := 1232802264) (by norm_num) [17, 3, 0, 0, 0, 0, 0] [3, 48, 825, 14169, 243348, 4179423, 71780235] (by decide) (by decide)
  | 0 | 1 | 7 | 8 | 9 | 10 | 11 | 14 | 15 | 16 | 17 | 18 | 19 | _ + 21 =>
    dsimp [exactMaxCard8]
    exact blackburnBound_le_maxNonOverlappingCard (by norm_num)

/-! ### Exact integer 1D quadratic maximizer on bounded intervals -/

private def evalQuadInt (A B C x : ℤ) : ℤ :=
  A * x ^ 2 + B * x + C

private def clampInt (L R x : ℤ) : ℤ :=
  min R (max L x)

private def maxQuadInt (A B C L R : ℤ) : ℤ :=
  if 0 ≤ A then
    max (evalQuadInt A B C L) (evalQuadInt A B C R)
  else
    let x0 := B / (-2 * A)
    max (evalQuadInt A B C (clampInt L R x0)) (evalQuadInt A B C (clampInt L R (x0 + 1)))

private lemma le_ediv_iff_mul_le {a b x : ℤ} (hb : 0 < b) :
    x ≤ a / b ↔ b * x ≤ a := by
  have hdiv := Int.mul_ediv_add_emod a b
  have hmod0 := Int.emod_nonneg a (ne_of_gt hb)
  have hmod1 := Int.emod_lt_of_pos a hb
  constructor
  · intro hx
    have hmul : b * x ≤ b * (a / b) := Int.mul_le_mul_of_nonneg_left hx (le_of_lt hb)
    linarith
  · intro hbx
    by_contra hlt
    have hx1 : a / b + 1 ≤ x := by omega
    have hmul : b * (a / b + 1) ≤ b * x := Int.mul_le_mul_of_nonneg_left hx1 (le_of_lt hb)
    linarith

private lemma evalQuadInt_le_maxQuadInt (A B C L R x : ℤ) (hL : L ≤ x) (hR : x ≤ R) :
    evalQuadInt A B C x ≤ maxQuadInt A B C L R := by
  unfold maxQuadInt
  split_ifs with hA
  · by_cases hLR : L = R
    · have hx : x = L := by omega
      subst hx
      exact le_max_left _ _
    · have hLR_lt : L < R := by omega
      set M := max (evalQuadInt A B C L) (evalQuadInt A B C R)
      have hML : evalQuadInt A B C L ≤ M := le_max_left _ _
      have hMR : evalQuadInt A B C R ≤ M := le_max_right _ _
      have hid : (x - L) * evalQuadInt A B C R + (R - x) * evalQuadInt A B C L -
          (R - L) * evalQuadInt A B C x = A * (R - L) * (x - L) * (R - x) := by
        unfold evalQuadInt; ring
      have hnn : 0 ≤ A * (R - L) * (x - L) * (R - x) :=
        mul_nonneg (mul_nonneg (mul_nonneg hA (by omega)) (by omega)) (by omega)
      have h1 : (x - L) * evalQuadInt A B C R ≤ (x - L) * M :=
        mul_le_mul_of_nonneg_left hMR (by omega)
      have h2 : (R - x) * evalQuadInt A B C L ≤ (R - x) * M :=
        mul_le_mul_of_nonneg_left hML (by omega)
      have h3 : (R - L) * evalQuadInt A B C x ≤ (R - L) * M := by linarith
      exact le_of_mul_le_mul_left h3 (by omega)
  · set D : ℤ := -2 * A
    have hD_pos : 0 < D := by dsimp [D]; omega
    set x0 : ℤ := B / D
    have hx0_lo : D * x0 ≤ B := (le_ediv_iff_mul_le hD_pos).mp (le_refl x0)
    have hx0_hi : B < D * (x0 + 1) := by
      by_contra hge
      have hle : x0 + 1 ≤ x0 := (le_ediv_iff_mul_le hD_pos).mpr (by omega)
      omega
    by_cases hx_cut : x ≤ x0
    · refine le_trans ?_ (le_max_left _ _)
      set u0 : ℤ := clampInt L R x0
      have hu0_bounds : x ≤ u0 ∧ u0 ≤ x0 := by
        dsimp [u0, clampInt]; omega
      have hdiff : evalQuadInt A B C u0 - evalQuadInt A B C x =
          (u0 - x) * (B + A * (u0 + x)) := by
        unfold evalQuadInt; ring
      have hslope : 0 ≤ B + A * (u0 + x) := by
        have hsum : u0 + x ≤ 2 * x0 := by omega
        have hmul : D * (u0 + x) ≤ D * (2 * x0) :=
          Int.mul_le_mul_of_nonneg_left hsum (le_of_lt hD_pos)
        have hD_eq : D * (u0 + x) = -2 * (A * (u0 + x)) := by dsimp [D]; ring
        have hD_x0 : D * (2 * x0) = 2 * (D * x0) := by ring
        linarith
      have hnn : 0 ≤ (u0 - x) * (B + A * (u0 + x)) := mul_nonneg (by omega) hslope
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      have hx_ge : x0 + 1 ≤ x := by omega
      set u1 : ℤ := clampInt L R (x0 + 1)
      have hu1_bounds : x0 + 1 ≤ u1 ∧ u1 ≤ x := by
        dsimp [u1, clampInt]; omega
      have hdiff : evalQuadInt A B C u1 - evalQuadInt A B C x =
          (x - u1) * (-A * (x + u1) - B) := by
        unfold evalQuadInt; ring
      have hslope : 0 ≤ -A * (x + u1) - B := by
        have hsum : 2 * (x0 + 1) ≤ x + u1 := by omega
        have hmul : D * (2 * (x0 + 1)) ≤ D * (x + u1) :=
          Int.mul_le_mul_of_nonneg_left hsum (le_of_lt hD_pos)
        have hD_eq : D * (x + u1) = 2 * (-A * (x + u1)) := by dsimp [D]; ring
        have hD_x0 : D * (2 * (x0 + 1)) = 2 * (D * (x0 + 1)) := by ring
        linarith
      have hnn : 0 ≤ (x - u1) * (-A * (x + u1) - B) := mul_nonneg (by omega) hslope
      linarith

private lemma sum_Icc_1_5 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 5, f i = f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [h]
  simp [add_assoc]

private lemma sum_Icc_1_6 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 6, f i = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have h : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [h]
  simp [add_assoc]

private lemma sum_Icc_1_7 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 7, f i = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have h : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [h]
  simp [add_assoc]

/-! ### Closed-form `O(1)` profile upper bound for `n = 7` -/

private def boundTriple7 (q b l2 : ℤ) : ℤ :=
  let a := q - b
  let r2 := a * b - l2
  let w3 := a * r2 + l2 * b
  let c5 := -a ^ 2 + 2 * a * b - 2 * l2
  let m5 := max 0 c5
  let c4_0 := -a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - m5 * (a - b)
  let w4_0 := a * w3 + l2 * r2
  let w4_1 := -(a - b)
  let w5_00 := a * w4_0 + l2 * w3
  let w5_01 := a * w4_1 - l2 + r2
  let w6_00 := a * w5_00 + l2 * w4_0
  let w6_01 := a * w5_01 + l2 * w4_1 + w3
  let w6_02 := (-1 : ℤ)
  let b0 := a * w6_00 + l2 * w5_00 + m5 * w5_00
  let b1 := a * w6_01 + l2 * w5_01 + w4_0 + m5 * w5_01
  let b2 := a * w6_02 + w4_1
  let cut := if 0 ≤ c4_0 then c4_0 / 2 else -1
  let L1 : ℤ := 0
  let R1 : ℤ := min w3 cut
  let v1 : ℤ := if L1 ≤ R1 then
      maxQuadInt (b2 - 2 * w4_1) (b1 + c4_0 * w4_1 - 2 * w4_0) (b0 + c4_0 * w4_0) L1 R1
    else 0
  let L2 : ℤ := max 0 (cut + 1)
  let R2 : ℤ := w3
  let v2 : ℤ := if L2 ≤ R2 then maxQuadInt b2 b1 b0 L2 R2 else 0
  max v1 v2

private def checkBound7Bool (q : ℕ) (M : ℤ) : Bool :=
  (List.range' 1 (q / 2)).all fun b =>
    (List.range ((q - b) * b + 1)).all fun l2 =>
      decide (boundTriple7 (q : ℤ) (b : ℤ) (l2 : ℤ) ≤ M)

private lemma checkBound7Bool_sound {q b l2 : ℕ} {M : ℤ}
    (hchk : checkBound7Bool q M = true)
    (hb1 : 1 ≤ b) (hb2 : b ≤ q / 2) (hl2 : l2 ≤ (q - b) * b) :
    boundTriple7 (q : ℤ) (b : ℤ) (l2 : ℤ) ≤ M := by
  unfold checkBound7Bool at hchk
  rw [List.all_eq_true] at hchk
  have hb_mem : b ∈ List.range' 1 (q / 2) := List.mem_range'.mpr ⟨b - 1, by omega, by omega⟩
  have h1 := hchk b hb_mem
  rw [List.all_eq_true] at h1
  have hl2_mem : l2 ∈ List.range ((q - b) * b + 1) := List.mem_range.mpr (by omega)
  exact of_decide_eq_true (h1 l2 hl2_mem)

private lemma poly7_identity (a b l2 l3 l4 l5 l6 : ℤ) :
    let r2 := a * b - l2
    let w3 := a * r2 + l2 * b
    let r3 := w3 - l3
    let w4 := a * r3 + l2 * r2 + l3 * b
    let r4 := w4 - l4
    let w5 := a * r4 + l2 * r3 + l3 * r2 + l4 * b
    let r5 := w5 - l5
    let w6 := a * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * b
    let r6 := w6 - l6
    let w4_0 := a * w3 + l2 * r2
    let w4_1 := -(a - b)
    let w5_00 := a * w4_0 + l2 * w3
    let w5_01 := a * w4_1 - l2 + r2
    let w6_00 := a * w5_00 + l2 * w4_0
    let w6_01 := a * w5_01 + l2 * w4_1 + w3
    let w6_02 := (-1 : ℤ)
    a * r6 + l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2 + l6 * b =
      ((a * w6_02 + w4_1) * l3 ^ 2 + (a * w6_01 + l2 * w5_01 + w4_0) * l3 + (a * w6_00 + l2 * w5_00)) +
        (-a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - 2 * l3) * l4 +
        (-a ^ 2 + 2 * a * b - 2 * l2) * l5 - (a - b) * l6 ∧
    w5 = (w5_00 + w5_01 * l3) - (a - b) * l4 ∧
    w4 = w4_0 + w4_1 * l3 := by
  refine ⟨by ring, by ring, by ring⟩

private lemma size_le_boundTriple7 {q : ℕ} (F : FeasibleProfile q 7) (hrl : F.r 1 ≤ F.l 1) :
    (F.size : ℤ) ≤ boundTriple7 (q : ℤ) (F.r 1 : ℤ) (F.l 2 : ℤ) := by
  have hs1 := F.level1_sum
  have hs2 := F.level_step 2 (by norm_num) (by norm_num)
  have hs3 := F.level_step 3 (by norm_num) (by norm_num)
  have hs4 := F.level_step 4 (by norm_num) (by norm_num)
  have hs5 := F.level_step 5 (by norm_num) (by norm_num)
  have hs6 := F.level_step 6 (by norm_num) (by norm_num)
  rw [sum_Icc_one_one] at hs2
  rw [sum_Icc_one_two] at hs3
  rw [sum_Icc_one_three] at hs4
  rw [sum_Icc_one_four] at hs5
  rw [sum_Icc_1_5] at hs6
  norm_num at hs2 hs3 hs4 hs5 hs6
  have hsize : F.size = F.l 1 * F.r 6 + F.l 2 * F.r 5 + F.l 3 * F.r 4 +
      F.l 4 * F.r 3 + F.l 5 * F.r 2 + F.l 6 * F.r 1 := by
    unfold FeasibleProfile.size
    simpa [add_assoc] using sum_Icc_1_6 (fun i => F.l i * F.r (7 - i))
  generalize hb_def : (F.r 1 : ℤ) = b
  generalize ha_def : (q : ℤ) - b = a
  have ha_eq : (F.l 1 : ℤ) = a := by rw [← ha_def, ← hb_def]; omega
  have hab : b ≤ a := by rw [← ha_eq, ← hb_def]; exact_mod_cast hrl
  generalize hl2_def : (F.l 2 : ℤ) = l2
  generalize hl3_def : (F.l 3 : ℤ) = l3
  generalize hl4_def : (F.l 4 : ℤ) = l4
  generalize hl5_def : (F.l 5 : ℤ) = l5
  generalize hl6_def : (F.l 6 : ℤ) = l6
  have hr2 : (F.r 2 : ℤ) = a * b - l2 := by
    have : (F.l 2 : ℤ) + (F.r 2 : ℤ) = (F.l 1 : ℤ) * (F.r 1 : ℤ) := by exact_mod_cast hs2
    rw [ha_eq, hb_def, hl2_def] at this; linarith
  have hr3 : (F.r 3 : ℤ) = (a * (a * b - l2) + l2 * b) - l3 := by
    have : (F.l 3 : ℤ) + (F.r 3 : ℤ) = (F.l 1 : ℤ) * (F.r 2 : ℤ) + (F.l 2 : ℤ) * (F.r 1 : ℤ) := by
      exact_mod_cast hs3
    rw [ha_eq, hb_def, hl2_def, hl3_def, hr2] at this; linarith
  have hr4 : (F.r 4 : ℤ) = (a * ((a * (a * b - l2) + l2 * b) - l3) + l2 * (a * b - l2) + l3 * b) - l4 := by
    have : (F.l 4 : ℤ) + (F.r 4 : ℤ) =
        (F.l 1 : ℤ) * (F.r 3 : ℤ) + (F.l 2 : ℤ) * (F.r 2 : ℤ) + (F.l 3 : ℤ) * (F.r 1 : ℤ) := by
      exact_mod_cast hs4
    rw [ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hr2, hr3] at this; linarith
  have hr5 : (F.r 5 : ℤ) = (a * ((a * ((a * (a * b - l2) + l2 * b) - l3) + l2 * (a * b - l2) + l3 * b) - l4) +
      l2 * ((a * (a * b - l2) + l2 * b) - l3) + l3 * (a * b - l2) + l4 * b) - l5 := by
    have : (F.l 5 : ℤ) + (F.r 5 : ℤ) = (F.l 1 : ℤ) * (F.r 4 : ℤ) + (F.l 2 : ℤ) * (F.r 3 : ℤ) +
        (F.l 3 : ℤ) * (F.r 2 : ℤ) + (F.l 4 : ℤ) * (F.r 1 : ℤ) := by exact_mod_cast hs5
    rw [ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hl5_def, hr2, hr3, hr4] at this; linarith
  have hr6 : (F.r 6 : ℤ) = (a * ((a * ((a * ((a * (a * b - l2) + l2 * b) - l3) + l2 * (a * b - l2) + l3 * b) - l4) +
      l2 * ((a * (a * b - l2) + l2 * b) - l3) + l3 * (a * b - l2) + l4 * b) - l5) +
      l2 * ((a * ((a * (a * b - l2) + l2 * b) - l3) + l2 * (a * b - l2) + l3 * b) - l4) +
      l3 * ((a * (a * b - l2) + l2 * b) - l3) + l4 * (a * b - l2) + l5 * b) - l6 := by
    have : (F.l 6 : ℤ) + (F.r 6 : ℤ) = (F.l 1 : ℤ) * (F.r 5 : ℤ) + (F.l 2 : ℤ) * (F.r 4 : ℤ) +
        (F.l 3 : ℤ) * (F.r 3 : ℤ) + (F.l 4 : ℤ) * (F.r 2 : ℤ) + (F.l 5 : ℤ) * (F.r 1 : ℤ) := by
      exact_mod_cast hs6
    rw [ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hl5_def, hl6_def, hr2, hr3, hr4, hr5] at this; linarith
  rcases poly7_identity a b l2 l3 l4 l5 l6 with ⟨hpoly, hw5_id, hw4_id⟩
  generalize hw3_g : a * (a * b - l2) + l2 * b = w3 at hr3 hr4 hr5 hr6 hpoly hw5_id hw4_id
  generalize hw4_0_g : a * w3 + l2 * (a * b - l2) = w4_0 at hpoly hw5_id hw4_id
  generalize hw4_1_g : -(a - b) = w4_1 at hpoly hw5_id hw4_id
  generalize hw5_00_g : a * w4_0 + l2 * w3 = w5_00 at hpoly hw5_id
  generalize hw5_01_g : a * w4_1 - l2 + (a * b - l2) = w5_01 at hpoly hw5_id
  generalize hw6_00_g : a * w5_00 + l2 * w4_0 = w6_00 at hpoly
  generalize hw6_01_g : a * w5_01 + l2 * w4_1 + w3 = w6_01 at hpoly
  have hl3_0 : 0 ≤ l3 := by rw [← hl3_def]; exact Nat.cast_nonneg _
  have hl3_w3 : l3 ≤ w3 := by have : 0 ≤ (F.r 3 : ℤ) := Nat.cast_nonneg _; linarith [hr3]
  have hl4_0 : 0 ≤ l4 := by rw [← hl4_def]; exact Nat.cast_nonneg _
  have hl4_w4 : l4 ≤ w4_0 + w4_1 * l3 := by
    have : 0 ≤ (F.r 4 : ℤ) := Nat.cast_nonneg _; linarith [hr4, hw4_id]
  have hl5_0 : 0 ≤ l5 := by rw [← hl5_def]; exact Nat.cast_nonneg _
  have hl5_w5 : l5 ≤ (w5_00 + w5_01 * l3) - (a - b) * l4 := by
    have : 0 ≤ (F.r 5 : ℤ) := Nat.cast_nonneg _; linarith [hr5, hw5_id]
  have hl6_0 : 0 ≤ l6 := by rw [← hl6_def]; exact Nat.cast_nonneg _
  have hsizeZ : (F.size : ℤ) =
      ((a * (-1) + w4_1) * l3 ^ 2 + (a * w6_01 + l2 * w5_01 + w4_0) * l3 + (a * w6_00 + l2 * w5_00)) +
        (-a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - 2 * l3) * l4 +
        (-a ^ 2 + 2 * a * b - 2 * l2) * l5 - (a - b) * l6 := by
    have hcast : (F.size : ℤ) = (F.l 1 : ℤ) * (F.r 6 : ℤ) + (F.l 2 : ℤ) * (F.r 5 : ℤ) +
        (F.l 3 : ℤ) * (F.r 4 : ℤ) + (F.l 4 : ℤ) * (F.r 3 : ℤ) +
        (F.l 5 : ℤ) * (F.r 2 : ℤ) + (F.l 6 : ℤ) * (F.r 1 : ℤ) := by exact_mod_cast hsize
    rw [hcast, ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hl5_def, hl6_def, hr2, hr3, hr4, hr5, hr6]
    exact hpoly
  unfold boundTriple7
  simp only [ha_def, hw3_g, hw4_0_g, hw4_1_g, hw5_00_g, hw5_01_g, hw6_00_g, hw6_01_g]
  generalize hm5_g : max 0 (-a ^ 2 + 2 * a * b - 2 * l2) = m5
  generalize hc4_g : -a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - m5 * (a - b) = c4_0
  generalize hb0_g : a * w6_00 + l2 * w5_00 + m5 * w5_00 = b0
  generalize hb1_g : a * w6_01 + l2 * w5_01 + w4_0 + m5 * w5_01 = b1
  generalize hb2_g : a * (-1) + w4_1 = b2
  have hstep56 : (F.size : ℤ) ≤ (b2 * l3 ^ 2 + b1 * l3 + b0) + (c4_0 - 2 * l3) * l4 := by
    have h6 : 0 ≤ (a - b) * l6 := mul_nonneg (by omega) hl6_0
    have hm5_0 : 0 ≤ m5 := by rw [← hm5_g]; exact le_max_left _ _
    have hm5_c : -a ^ 2 + 2 * a * b - 2 * l2 ≤ m5 := by rw [← hm5_g]; exact le_max_right _ _
    have h5 : (-a ^ 2 + 2 * a * b - 2 * l2) * l5 ≤ m5 * ((w5_00 + w5_01 * l3) - (a - b) * l4) :=
      (mul_le_mul_of_nonneg_right hm5_c hl5_0).trans (mul_le_mul_of_nonneg_left hl5_w5 hm5_0)
    have hlin : ((a * (-1) + w4_1) * l3 ^ 2 + (a * w6_01 + l2 * w5_01 + w4_0) * l3 + (a * w6_00 + l2 * w5_00)) +
        (-a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - 2 * l3) * l4 +
        m5 * ((w5_00 + w5_01 * l3) - (a - b) * l4) =
        (b2 * l3 ^ 2 + b1 * l3 + b0) + (c4_0 - 2 * l3) * l4 := by
      rw [← hb2_g, ← hb1_g, ← hb0_g, ← hc4_g]; ring
    linarith
  set cut : ℤ := if 0 ≤ c4_0 then c4_0 / 2 else -1
  by_cases hcut : l3 ≤ cut
  · have hc4_pos : 0 ≤ c4_0 - 2 * l3 := by
      dsimp [cut] at hcut
      split_ifs at hcut with hc0
      · have := (le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)).mp hcut; omega
      · omega
    have h4 : (c4_0 - 2 * l3) * l4 ≤ (c4_0 - 2 * l3) * (w4_0 + w4_1 * l3) :=
      mul_le_mul_of_nonneg_left hl4_w4 hc4_pos
    have hstep4 : (F.size : ℤ) ≤
        evalQuadInt (b2 - 2 * w4_1) (b1 + c4_0 * w4_1 - 2 * w4_0) (b0 + c4_0 * w4_0) l3 := by
      have hquad : (b2 * l3 ^ 2 + b1 * l3 + b0) + (c4_0 - 2 * l3) * (w4_0 + w4_1 * l3) =
          evalQuadInt (b2 - 2 * w4_1) (b1 + c4_0 * w4_1 - 2 * w4_0) (b0 + c4_0 * w4_0) l3 := by
        unfold evalQuadInt; ring
      linarith
    have hLR : 0 ≤ min w3 cut := le_min (hl3_0.trans hl3_w3) (hl3_0.trans hcut)
    refine hstep4.trans (le_trans ?_ (le_max_left _ _))
    simp only [cut, hLR, ↓reduceIte]
    exact evalQuadInt_le_maxQuadInt _ _ _ 0 (min w3 cut) l3 hl3_0 (le_min hl3_w3 hcut)
  · have hc4_neg : c4_0 - 2 * l3 ≤ 0 := by
      dsimp [cut] at hcut
      split_ifs at hcut with hc0
      · have : ¬(2 * l3 ≤ c4_0) := fun h => hcut ((le_ediv_iff_mul_le (by norm_num)).mpr h)
        omega
      · omega
    have h4 : (c4_0 - 2 * l3) * l4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc4_neg hl4_0
    have hstep4 : (F.size : ℤ) ≤ evalQuadInt b2 b1 b0 l3 := by
      unfold evalQuadInt; linarith
    have hL2 : max 0 (cut + 1) ≤ l3 := max_le hl3_0 (by omega)
    have hLR : max 0 (cut + 1) ≤ w3 := hL2.trans hl3_w3
    refine hstep4.trans (le_trans ?_ (le_max_right _ _))
    simp only [cut, hLR, ↓reduceIte]
    exact evalQuadInt_le_maxQuadInt b2 b1 b0 _ w3 l3 hL2 hl3_w3

/-! ### Closed-form `O(1)` profile upper bound for `n = 8` -/

private def boundRegion8 (w4_0 w4_1 w5_00 w5_01 w6_00 w6_01 w6_02 s0_0 s0_1 s0_2
    a b l2 c6 m6 L R m5_c0 m5_c1 : ℤ) : ℤ :=
  if L ≤ R then
    let C0 := s0_0 + m6 * w6_00 + m5_c0 * w5_00
    let C1 := s0_1 + m6 * w6_01 + m5_c0 * w5_01 + m5_c1 * w5_00
    let C2 := s0_2 + m6 * w6_02 + m5_c1 * w5_01
    let B0 := (-a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2) +
      m6 * c6 - m5_c0 * (a - b)
    let B1 := (-4 * a + 2 * b) - m5_c1 * (a - b)
    let s2 := -(B1 - 2 * w4_1)
    let s1 := -B1
    let cut_hi := if 0 ≤ B0 - 2 * w4_0 then (B0 - 2 * w4_0) / s2 else -1
    let cut_lo := if 0 ≤ B0 then B0 / s1 else -1
    let LA := L
    let RA := min R cut_hi
    let vA := if LA ≤ RA then
        maxQuadInt (C2 - w4_1 ^ 2 + B1 * w4_1)
          (C1 - 2 * w4_0 * w4_1 + B0 * w4_1 + B1 * w4_0)
          (C0 - w4_0 ^ 2 + B0 * w4_0) LA RA
      else 0
    let LB := max L (cut_hi + 1)
    let RB := min R cut_lo
    let vB := if LB ≤ RB then
        (maxQuadInt (4 * C2 + B1 ^ 2) (4 * C1 + 2 * B0 * B1) (4 * C0 + B0 ^ 2) LB RB) / 4
      else 0
    let LC := max L (cut_lo + 1)
    let RC := R
    let vC := if LC ≤ RC then maxQuadInt C2 C1 C0 LC RC else 0
    max vA (max vB vC)
  else 0

private def boundTriple8 (q b l2 : ℤ) : ℤ :=
  let a := q - b
  let r2 := a * b - l2
  let w3 := a * r2 + l2 * b
  let c6 := -a ^ 2 + 2 * a * b - 2 * l2
  let m6 := max 0 c6
  let c5_0 := -a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - m6 * (a - b)
  let w4_0 := a * w3 + l2 * r2
  let w4_1 := -(a - b)
  let w5_00 := a * w4_0 + l2 * w3
  let w5_01 := a * w4_1 - l2 + r2
  let w6_00 := a * w5_00 + l2 * w4_0
  let w6_01 := a * w5_01 + l2 * w4_1 + w3
  let w6_02 := (-1 : ℤ)
  let w7_00 := a * w6_00 + l2 * w5_00
  let w7_01 := a * w6_01 + l2 * w5_01 + w4_0
  let w7_02 := a * w6_02 + w4_1
  let s0_0 := a * w7_00 + l2 * w6_00
  let s0_1 := a * w7_01 + l2 * w6_01 + w5_00
  let s0_2 := a * w7_02 + l2 * w6_02 + w5_01
  let cut5 := if 0 ≤ c5_0 then c5_0 / 2 else -1
  let reg1 := boundRegion8 w4_0 w4_1 w5_00 w5_01 w6_00 w6_01 w6_02 s0_0 s0_1 s0_2
    a b l2 c6 m6 0 (min w3 cut5) c5_0 (-2)
  let reg2 := boundRegion8 w4_0 w4_1 w5_00 w5_01 w6_00 w6_01 w6_02 s0_0 s0_1 s0_2
    a b l2 c6 m6 (max 0 (cut5 + 1)) w3 0 0
  max reg1 reg2

private def checkBound8SliceBool (q bStart bCount : ℕ) (M : ℤ) : Bool :=
  (List.range' bStart bCount).all fun b =>
    (List.range ((q - b) * b + 1)).all fun l2 =>
      decide (boundTriple8 (q : ℤ) (b : ℤ) (l2 : ℤ) ≤ M)

private lemma checkBound8SliceBool_sound {q bStart bCount b l2 : ℕ} {M : ℤ}
    (hchk : checkBound8SliceBool q bStart bCount M = true)
    (hb1 : bStart ≤ b) (hb2 : b < bStart + bCount) (hl2 : l2 ≤ (q - b) * b) :
    boundTriple8 (q : ℤ) (b : ℤ) (l2 : ℤ) ≤ M := by
  unfold checkBound8SliceBool at hchk
  rw [List.all_eq_true] at hchk
  have hb_mem : b ∈ List.range' bStart bCount :=
    List.mem_range'.mpr ⟨b - bStart, by omega, by omega⟩
  have h1 := hchk b hb_mem
  rw [List.all_eq_true] at h1
  have hl2_mem : l2 ∈ List.range ((q - b) * b + 1) := List.mem_range.mpr (by omega)
  exact of_decide_eq_true (h1 l2 hl2_mem)

private lemma boundRegion8_sound
    (w4_0 w4_1 w5_00 w5_01 w6_00 w6_01 w6_02 s0_0 s0_1 s0_2
      a b l2 c6 m6 L R m5_c0 m5_c1 x l4 : ℤ)
    (hb : 1 ≤ b) (hab : b ≤ a) (hw4_1 : w4_1 = -(a - b))
    (hm5_slope : m5_c1 = 0 ∨ m5_c1 = -2)
    (hL0 : 0 ≤ L) (hxL : L ≤ x) (hxR : x ≤ R)
    (hl4_0 : 0 ≤ l4) (hl4_w4 : l4 ≤ w4_0 + w4_1 * x) :
    let C0 := s0_0 + m6 * w6_00 + m5_c0 * w5_00
    let C1 := s0_1 + m6 * w6_01 + m5_c0 * w5_01 + m5_c1 * w5_00
    let C2 := s0_2 + m6 * w6_02 + m5_c1 * w5_01
    let B0 := (-a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2) +
      m6 * c6 - m5_c0 * (a - b)
    let B1 := (-4 * a + 2 * b) - m5_c1 * (a - b)
    (C2 * x ^ 2 + C1 * x + C0) - l4 ^ 2 + (B0 + B1 * x) * l4 ≤
      boundRegion8 w4_0 w4_1 w5_00 w5_01 w6_00 w6_01 w6_02 s0_0 s0_1 s0_2
        a b l2 c6 m6 L R m5_c0 m5_c1 := by
  intro C0 C1 C2 B0 B1
  have hLR : L ≤ R := hxL.trans hxR
  have hx0 : 0 ≤ x := hL0.trans hxL
  unfold boundRegion8
  simp only [hLR, ↓reduceIte]
  generalize hC0_g : s0_0 + m6 * w6_00 + m5_c0 * w5_00 = c0_v
  generalize hC1_g : s0_1 + m6 * w6_01 + m5_c0 * w5_01 + m5_c1 * w5_00 = c1_v
  generalize hC2_g : s0_2 + m6 * w6_02 + m5_c1 * w5_01 = c2_v
  generalize hB0_g : -a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2 +
    m6 * c6 - m5_c0 * (a - b) = b0_v
  generalize hB1_g : -4 * a + 2 * b - m5_c1 * (a - b) = b1_v
  have hc0_eq : C0 = c0_v := hC0_g
  have hc1_eq : C1 = c1_v := hC1_g
  have hc2_eq : C2 = c2_v := hC2_g
  have hb0_eq : B0 = b0_v := hB0_g
  have hb1_eq : B1 = b1_v := hB1_g
  rw [hc0_eq, hc1_eq, hc2_eq, hb0_eq, hb1_eq]
  set s2 : ℤ := -(b1_v - 2 * w4_1)
  set s1 : ℤ := -b1_v
  have hs2_pos : 0 < s2 := by
    rcases hm5_slope with h0 | h2
    · dsimp [s2]; rw [← hB1_g, hw4_1, h0]; omega
    · dsimp [s2]; rw [← hB1_g, hw4_1, h2]; omega
  have hs1_pos : 0 < s1 := by
    rcases hm5_slope with h0 | h2
    · dsimp [s1]; rw [← hB1_g, h0]; omega
    · dsimp [s1]; rw [← hB1_g, h2]; omega
  set cut_hi : ℤ := if 0 ≤ b0_v - 2 * w4_0 then (b0_v - 2 * w4_0) / s2 else -1
  set cut_lo : ℤ := if 0 ≤ b0_v then b0_v / s1 else -1
  set w4x : ℤ := w4_0 + w4_1 * x
  set B4x : ℤ := b0_v + b1_v * x
  set C4x : ℤ := c2_v * x ^ 2 + c1_v * x + c0_v
  by_cases h_hi : x ≤ cut_hi
  · have h2w4_le_B4 : 2 * w4x ≤ B4x := by
      dsimp [cut_hi] at h_hi
      split_ifs at h_hi with hpos
      · have hmul := (le_ediv_iff_mul_le hs2_pos).mp h_hi
        dsimp [s2, B4x, w4x] at hmul ⊢
        linarith
      · omega
    have hl4_step : C4x - l4 ^ 2 + B4x * l4 ≤ C4x - w4x ^ 2 + B4x * w4x := by
      have hdiff : (C4x - w4x ^ 2 + B4x * w4x) - (C4x - l4 ^ 2 + B4x * l4) =
          (w4x - l4) * (B4x - w4x - l4) := by ring
      have hnn : 0 ≤ (w4x - l4) * (B4x - w4x - l4) :=
        mul_nonneg (by dsimp [w4x] at *; omega) (by dsimp [w4x] at *; omega)
      linarith
    have hqA : C4x - w4x ^ 2 + B4x * w4x =
        evalQuadInt (c2_v - w4_1 ^ 2 + b1_v * w4_1)
          (c1_v - 2 * w4_0 * w4_1 + b0_v * w4_1 + b1_v * w4_0)
          (c0_v - w4_0 ^ 2 + b0_v * w4_0) x := by
      unfold evalQuadInt; dsimp [C4x, w4x, B4x]; ring
    have hLARA : L ≤ min R cut_hi := le_min hLR (hxL.trans h_hi)
    refine hl4_step.trans (le_trans ?_ (le_max_left _ _))
    rw [hqA]
    simp only [cut_hi, s2, hLARA, ↓reduceIte]
    exact evalQuadInt_le_maxQuadInt _ _ _ L (min R cut_hi) x hxL (le_min hxR h_hi)
  · by_cases h_lo : x ≤ cut_lo
    · have h4_ub : 4 * (C4x - l4 ^ 2 + B4x * l4) ≤ 4 * C4x + B4x ^ 2 := by
        have : (4 * C4x + B4x ^ 2) - 4 * (C4x - l4 ^ 2 + B4x * l4) = (2 * l4 - B4x) ^ 2 := by ring
        have hsq : 0 ≤ (2 * l4 - B4x) ^ 2 := sq_nonneg _
        linarith
      have hqB : 4 * C4x + B4x ^ 2 =
          evalQuadInt (4 * c2_v + b1_v ^ 2) (4 * c1_v + 2 * b0_v * b1_v) (4 * c0_v + b0_v ^ 2) x := by
        unfold evalQuadInt; dsimp [C4x, B4x]; ring
      have hLB : max L (cut_hi + 1) ≤ x := max_le hxL (by omega)
      have hRB : x ≤ min R cut_lo := le_min hxR h_lo
      have hLBRB : max L (cut_hi + 1) ≤ min R cut_lo := hLB.trans hRB
      refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      simp only [cut_hi, cut_lo, s2, s1, hLBRB, ↓reduceIte]
      apply (le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 4)).mpr
      exact h4_ub.trans (hqB ▸ evalQuadInt_le_maxQuadInt _ _ _ _ _ x hLB hRB)
    · have hB4_le0 : B4x ≤ 0 := by
        dsimp [cut_lo] at h_lo
        split_ifs at h_lo with hB0
        · have : ¬(s1 * x ≤ b0_v) := fun h => h_lo ((le_ediv_iff_mul_le hs1_pos).mpr h)
          dsimp [s1, B4x] at this ⊢
          linarith
        · have hmul : 0 ≤ s1 * x := mul_nonneg (le_of_lt hs1_pos) hx0
          dsimp [s1, B4x] at hmul ⊢
          linarith
      have hl4_step : C4x - l4 ^ 2 + B4x * l4 ≤ C4x := by
        have hprod : B4x * l4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB4_le0 hl4_0
        have hsq : 0 ≤ l4 ^ 2 := sq_nonneg l4
        linarith
      have hLC : max L (cut_lo + 1) ≤ x := max_le hxL (by omega)
      have hLCRC : max L (cut_lo + 1) ≤ R := hLC.trans hxR
      refine hl4_step.trans (le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _)))
      simp only [cut_lo, s1, hLCRC, ↓reduceIte]
      exact evalQuadInt_le_maxQuadInt c2_v c1_v c0_v _ R x hLC hxR

private lemma poly8_identity (a b l2 l3 l4 l5 l6 l7 : ℤ) :
    let r2 := a * b - l2
    let w3 := a * r2 + l2 * b
    let r3 := w3 - l3
    let w4 := a * r3 + l2 * r2 + l3 * b
    let r4 := w4 - l4
    let w5 := a * r4 + l2 * r3 + l3 * r2 + l4 * b
    let r5 := w5 - l5
    let w6 := a * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * b
    let r6 := w6 - l6
    let w7 := a * r6 + l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2 + l6 * b
    let r7 := w7 - l7
    let w4_0 := a * w3 + l2 * r2
    let w4_1 := -(a - b)
    let w5_00 := a * w4_0 + l2 * w3
    let w5_01 := a * w4_1 - l2 + r2
    let w6_00 := a * w5_00 + l2 * w4_0
    let w6_01 := a * w5_01 + l2 * w4_1 + w3
    let w6_02 := (-1 : ℤ)
    let w7_00 := a * w6_00 + l2 * w5_00
    let w7_01 := a * w6_01 + l2 * w5_01 + w4_0
    let w7_02 := a * w6_02 + w4_1
    let s0_0 := a * w7_00 + l2 * w6_00
    let s0_1 := a * w7_01 + l2 * w6_01 + w5_00
    let s0_2 := a * w7_02 + l2 * w6_02 + w5_01
    a * r7 + l2 * r6 + l3 * r5 + l4 * r4 + l5 * r3 + l6 * r2 + l7 * b =
      (s0_2 * l3 ^ 2 + s0_1 * l3 + s0_0) - l4 ^ 2 +
        ((-a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2) +
          (-4 * a + 2 * b) * l3) * l4 +
        (-a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - 2 * l3) * l5 +
        (-a ^ 2 + 2 * a * b - 2 * l2) * l6 - (a - b) * l7 ∧
    w6 = (w6_02 * l3 ^ 2 + w6_01 * l3 + w6_00) + (-a ^ 2 + 2 * a * b - 2 * l2) * l4 - (a - b) * l5 ∧
    w5 = (w5_00 + w5_01 * l3) - (a - b) * l4 ∧
    w4 = w4_0 + w4_1 * l3 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma size_le_boundTriple8 {q : ℕ} (F : FeasibleProfile q 8) (hrl : F.r 1 ≤ F.l 1) :
    (F.size : ℤ) ≤ boundTriple8 (q : ℤ) (F.r 1 : ℤ) (F.l 2 : ℤ) := by
  have hs1 := F.level1_sum
  have hr1_pos := F.r1_pos
  have hs2 := F.level_step 2 (by norm_num) (by norm_num)
  have hs3 := F.level_step 3 (by norm_num) (by norm_num)
  have hs4 := F.level_step 4 (by norm_num) (by norm_num)
  have hs5 := F.level_step 5 (by norm_num) (by norm_num)
  have hs6 := F.level_step 6 (by norm_num) (by norm_num)
  have hs7 := F.level_step 7 (by norm_num) (by norm_num)
  rw [sum_Icc_one_one] at hs2
  rw [sum_Icc_one_two] at hs3
  rw [sum_Icc_one_three] at hs4
  rw [sum_Icc_one_four] at hs5
  rw [sum_Icc_1_5] at hs6
  rw [sum_Icc_1_6] at hs7
  norm_num at hs2 hs3 hs4 hs5 hs6 hs7
  have hsize : F.size = F.l 1 * F.r 7 + F.l 2 * F.r 6 + F.l 3 * F.r 5 +
      F.l 4 * F.r 4 + F.l 5 * F.r 3 + F.l 6 * F.r 2 + F.l 7 * F.r 1 := by
    unfold FeasibleProfile.size
    simpa [add_assoc] using sum_Icc_1_7 (fun i => F.l i * F.r (8 - i))
  generalize hb_def : (F.r 1 : ℤ) = b
  generalize ha_def : (q : ℤ) - b = a
  have hb1 : 1 ≤ b := by rw [← hb_def]; exact_mod_cast hr1_pos
  have ha_eq : (F.l 1 : ℤ) = a := by rw [← ha_def, ← hb_def]; omega
  have hab : b ≤ a := by rw [← ha_eq, ← hb_def]; exact_mod_cast hrl
  generalize hl2_def : (F.l 2 : ℤ) = l2
  generalize hl3_def : (F.l 3 : ℤ) = l3
  generalize hl4_def : (F.l 4 : ℤ) = l4
  generalize hl5_def : (F.l 5 : ℤ) = l5
  generalize hl6_def : (F.l 6 : ℤ) = l6
  generalize hl7_def : (F.l 7 : ℤ) = l7
  rcases poly8_identity a b l2 l3 l4 l5 l6 l7 with ⟨hpoly, hw6_id, hw5_id, hw4_id⟩
  have hr2 : (F.r 2 : ℤ) = a * b - l2 := by
    have : (F.l 2 : ℤ) + (F.r 2 : ℤ) = (F.l 1 : ℤ) * (F.r 1 : ℤ) := by exact_mod_cast hs2
    rw [ha_eq, hb_def, hl2_def] at this; linarith
  generalize hr2_g : a * b - l2 = r2 at hr2 hpoly hw6_id hw5_id hw4_id
  have hr3 : (F.r 3 : ℤ) = (a * r2 + l2 * b) - l3 := by
    have : (F.l 3 : ℤ) + (F.r 3 : ℤ) = (F.l 1 : ℤ) * (F.r 2 : ℤ) + (F.l 2 : ℤ) * (F.r 1 : ℤ) := by
      exact_mod_cast hs3
    rw [ha_eq, hb_def, hl2_def, hl3_def, hr2] at this; linarith
  generalize hw3_g : a * r2 + l2 * b = w3 at hr3 hpoly hw6_id hw5_id hw4_id
  have hr4 : (F.r 4 : ℤ) = (a * (w3 - l3) + l2 * r2 + l3 * b) - l4 := by
    have : (F.l 4 : ℤ) + (F.r 4 : ℤ) =
        (F.l 1 : ℤ) * (F.r 3 : ℤ) + (F.l 2 : ℤ) * (F.r 2 : ℤ) + (F.l 3 : ℤ) * (F.r 1 : ℤ) := by
      exact_mod_cast hs4
    rw [ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hr2, hr3] at this; linarith
  generalize hw4_g : a * (w3 - l3) + l2 * r2 + l3 * b = w4 at hr4 hpoly hw6_id hw5_id hw4_id
  have hr5 : (F.r 5 : ℤ) = (a * (w4 - l4) + l2 * (w3 - l3) + l3 * r2 + l4 * b) - l5 := by
    have : (F.l 5 : ℤ) + (F.r 5 : ℤ) = (F.l 1 : ℤ) * (F.r 4 : ℤ) + (F.l 2 : ℤ) * (F.r 3 : ℤ) +
        (F.l 3 : ℤ) * (F.r 2 : ℤ) + (F.l 4 : ℤ) * (F.r 1 : ℤ) := by exact_mod_cast hs5
    rw [ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hl5_def, hr2, hr3, hr4] at this; linarith
  generalize hw5_g : a * (w4 - l4) + l2 * (w3 - l3) + l3 * r2 + l4 * b = w5 at hr5 hpoly hw6_id hw5_id
  have hr6 : (F.r 6 : ℤ) = (a * (w5 - l5) + l2 * (w4 - l4) + l3 * (w3 - l3) + l4 * r2 + l5 * b) - l6 := by
    have : (F.l 6 : ℤ) + (F.r 6 : ℤ) = (F.l 1 : ℤ) * (F.r 5 : ℤ) + (F.l 2 : ℤ) * (F.r 4 : ℤ) +
        (F.l 3 : ℤ) * (F.r 3 : ℤ) + (F.l 4 : ℤ) * (F.r 2 : ℤ) + (F.l 5 : ℤ) * (F.r 1 : ℤ) := by
      exact_mod_cast hs6
    rw [ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hl5_def, hl6_def, hr2, hr3, hr4, hr5] at this; linarith
  generalize hw6_g : a * (w5 - l5) + l2 * (w4 - l4) + l3 * (w3 - l3) + l4 * r2 + l5 * b = w6 at hr6 hpoly hw6_id
  have hr7 : (F.r 7 : ℤ) = (a * (w6 - l6) + l2 * (w5 - l5) + l3 * (w4 - l4) + l4 * (w3 - l3) + l5 * r2 + l6 * b) - l7 := by
    have : (F.l 7 : ℤ) + (F.r 7 : ℤ) = (F.l 1 : ℤ) * (F.r 6 : ℤ) + (F.l 2 : ℤ) * (F.r 5 : ℤ) +
        (F.l 3 : ℤ) * (F.r 4 : ℤ) + (F.l 4 : ℤ) * (F.r 3 : ℤ) +
        (F.l 5 : ℤ) * (F.r 2 : ℤ) + (F.l 6 : ℤ) * (F.r 1 : ℤ) := by exact_mod_cast hs7
    rw [ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hl5_def, hl6_def, hl7_def, hr2, hr3, hr4, hr5, hr6] at this; linarith
  have hl3_0 : 0 ≤ l3 := by rw [← hl3_def]; exact Nat.cast_nonneg _
  have hl3_w3 : l3 ≤ w3 := by have : 0 ≤ (F.r 3 : ℤ) := Nat.cast_nonneg _; linarith [hr3]
  have hl4_0 : 0 ≤ l4 := by rw [← hl4_def]; exact Nat.cast_nonneg _
  have hl4_w4 : l4 ≤ w4 := by have : 0 ≤ (F.r 4 : ℤ) := Nat.cast_nonneg _; linarith [hr4]
  have hl5_0 : 0 ≤ l5 := by rw [← hl5_def]; exact Nat.cast_nonneg _
  have hl5_w5 : l5 ≤ w5 := by have : 0 ≤ (F.r 5 : ℤ) := Nat.cast_nonneg _; linarith [hr5]
  have hl6_0 : 0 ≤ l6 := by rw [← hl6_def]; exact Nat.cast_nonneg _
  have hl6_w6 : l6 ≤ w6 := by have : 0 ≤ (F.r 6 : ℤ) := Nat.cast_nonneg _; linarith [hr6]
  have hl7_0 : 0 ≤ l7 := by rw [← hl7_def]; exact Nat.cast_nonneg _
  have hsize_lhs : (F.size : ℤ) =
      a * ((a * (w6 - l6) + l2 * (w5 - l5) + l3 * (w4 - l4) + l4 * (w3 - l3) + l5 * r2 + l6 * b) - l7) +
      l2 * (w6 - l6) + l3 * (w5 - l5) + l4 * (w4 - l4) + l5 * (w3 - l3) + l6 * r2 + l7 * b := by
    have hcast : (F.size : ℤ) = (F.l 1 : ℤ) * (F.r 7 : ℤ) + (F.l 2 : ℤ) * (F.r 6 : ℤ) +
        (F.l 3 : ℤ) * (F.r 5 : ℤ) + (F.l 4 : ℤ) * (F.r 4 : ℤ) +
        (F.l 5 : ℤ) * (F.r 3 : ℤ) + (F.l 6 : ℤ) * (F.r 2 : ℤ) +
        (F.l 7 : ℤ) * (F.r 1 : ℤ) := by exact_mod_cast hsize
    rw [hcast, ha_eq, hb_def, hl2_def, hl3_def, hl4_def, hl5_def, hl6_def, hl7_def, hr2, hr3, hr4, hr5, hr6, hr7]
  rw [hpoly] at hsize_lhs
  unfold boundTriple8
  simp only [ha_def, hr2_g, hw3_g]
  generalize hw4_0_g : a * w3 + l2 * r2 = w4_0 at hsize_lhs hw6_id hw5_id hw4_id ⊢
  generalize hw4_1_g : -(a - b) = w4_1 at hsize_lhs hw6_id hw5_id hw4_id ⊢
  generalize hw5_00_g : a * w4_0 + l2 * w3 = w5_00 at hsize_lhs hw6_id hw5_id ⊢
  generalize hw5_01_g : a * w4_1 - l2 + r2 = w5_01 at hsize_lhs hw6_id hw5_id ⊢
  generalize hw6_00_g : a * w5_00 + l2 * w4_0 = w6_00 at hsize_lhs hw6_id ⊢
  generalize hw6_01_g : a * w5_01 + l2 * w4_1 + w3 = w6_01 at hsize_lhs hw6_id ⊢
  generalize hs0_0_g : a * (a * w6_00 + l2 * w5_00) + l2 * w6_00 = s0_0 at hsize_lhs ⊢
  generalize hs0_1_g : a * (a * w6_01 + l2 * w5_01 + w4_0) + l2 * w6_01 + w5_00 = s0_1 at hsize_lhs ⊢
  generalize hs0_2_g : a * (a * (-1) + w4_1) + l2 * (-1) + w5_01 = s0_2 at hsize_lhs ⊢
  generalize hc6_g : -a ^ 2 + 2 * a * b - 2 * l2 = c6 at hsize_lhs hw6_id ⊢
  generalize hm6_g : max 0 c6 = m6
  generalize hc5_g : -a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - m6 * (a - b) = c5_0
  have hl4_w4' : l4 ≤ w4_0 + w4_1 * l3 := hw4_id ▸ hl4_w4
  have hstep67 : (F.size : ℤ) ≤
      (s0_2 * l3 ^ 2 + s0_1 * l3 + s0_0 + m6 * ((-1) * l3 ^ 2 + w6_01 * l3 + w6_00)) - l4 ^ 2 +
        ((-a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2 + m6 * c6) +
          (-4 * a + 2 * b) * l3) * l4 +
        (c5_0 - 2 * l3) * l5 := by
    have h7 : 0 ≤ (a - b) * l7 := mul_nonneg (by omega) hl7_0
    have hm6_0 : 0 ≤ m6 := by rw [← hm6_g]; exact le_max_left _ _
    have hm6_c : c6 ≤ m6 := by rw [← hm6_g]; exact le_max_right _ _
    have h6 : c6 * l6 ≤ m6 * w6 :=
      (mul_le_mul_of_nonneg_right hm6_c hl6_0).trans (mul_le_mul_of_nonneg_left hl6_w6 hm6_0)
    rw [hw6_id] at h6
    have h6_exp : m6 * (((-1) * l3 ^ 2 + w6_01 * l3 + w6_00) + c6 * l4 - (a - b) * l5) =
        m6 * ((-1) * l3 ^ 2 + w6_01 * l3 + w6_00) + (m6 * c6) * l4 - m6 * (a - b) * l5 := by ring
    have hc5_lin : (-a ^ 3 + 3 * a ^ 2 * b - 4 * a * l2 + 2 * b * l2 - 2 * l3) * l5 - m6 * (a - b) * l5 =
        (c5_0 - 2 * l3) * l5 := by rw [← hc5_g]; ring
    linarith
  set cut5 : ℤ := if 0 ≤ c5_0 then c5_0 / 2 else -1
  by_cases hcut5 : l3 ≤ cut5
  · have hc5_pos : 0 ≤ c5_0 - 2 * l3 := by
      dsimp [cut5] at hcut5
      split_ifs at hcut5 with hc0
      · have := (le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)).mp hcut5; omega
      · omega
    have h5 : (c5_0 - 2 * l3) * l5 ≤ (c5_0 - 2 * l3) * ((w5_00 + w5_01 * l3) - (a - b) * l4) := by
      rw [← hw5_id]; exact mul_le_mul_of_nonneg_left hl5_w5 hc5_pos
    have hreg := boundRegion8_sound w4_0 w4_1 w5_00 w5_01 w6_00 w6_01 (-1) s0_0 s0_1 s0_2
      a b l2 c6 m6 0 (min w3 cut5) c5_0 (-2) l3 l4
      hb1 hab hw4_1_g.symm (Or.inr rfl) (le_refl 0) hl3_0 (le_min hl3_w3 hcut5)
      hl4_0 hl4_w4'
    dsimp only at hreg
    refine le_trans ?_ (hreg.trans (le_max_left _ _))
    have hlin : (s0_2 * l3 ^ 2 + s0_1 * l3 + s0_0 + m6 * ((-1) * l3 ^ 2 + w6_01 * l3 + w6_00)) - l4 ^ 2 +
        ((-a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2 + m6 * c6) +
          (-4 * a + 2 * b) * l3) * l4 +
        (c5_0 - 2 * l3) * ((w5_00 + w5_01 * l3) - (a - b) * l4) =
        ((s0_2 + m6 * (-1) + (-2) * w5_01) * l3 ^ 2 +
          (s0_1 + m6 * w6_01 + c5_0 * w5_01 + (-2) * w5_00) * l3 +
          (s0_0 + m6 * w6_00 + c5_0 * w5_00)) - l4 ^ 2 +
          (((-a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2) +
            m6 * c6 - c5_0 * (a - b)) + ((-4 * a + 2 * b) - (-2) * (a - b)) * l3) * l4 := by ring
    linarith
  · have hc5_neg : c5_0 - 2 * l3 ≤ 0 := by
      dsimp [cut5] at hcut5
      split_ifs at hcut5 with hc0
      · have : ¬(2 * l3 ≤ c5_0) := fun h => hcut5 ((le_ediv_iff_mul_le (by norm_num)).mpr h)
        omega
      · omega
    have h5 : (c5_0 - 2 * l3) * l5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc5_neg hl5_0
    have hreg := boundRegion8_sound w4_0 w4_1 w5_00 w5_01 w6_00 w6_01 (-1) s0_0 s0_1 s0_2
      a b l2 c6 m6 (max 0 (cut5 + 1)) w3 0 0 l3 l4
      hb1 hab hw4_1_g.symm (Or.inl rfl) (le_max_left 0 _) (max_le hl3_0 (by omega)) hl3_w3
      hl4_0 hl4_w4'
    dsimp only at hreg
    refine le_trans ?_ (hreg.trans (le_max_right _ _))
    have hlin : (s0_2 * l3 ^ 2 + s0_1 * l3 + s0_0 + m6 * ((-1) * l3 ^ 2 + w6_01 * l3 + w6_00)) - l4 ^ 2 +
        ((-a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2 + m6 * c6) +
          (-4 * a + 2 * b) * l3) * l4 =
        ((s0_2 + m6 * (-1) + 0 * w5_01) * l3 ^ 2 +
          (s0_1 + m6 * w6_01 + 0 * w5_01 + 0 * w5_00) * l3 +
          (s0_0 + m6 * w6_00 + 0 * w5_00)) - l4 ^ 2 +
          (((-a ^ 4 + 4 * a ^ 3 * b - 6 * a ^ 2 * l2 + 6 * a * b * l2 - 3 * l2 ^ 2) +
            m6 * c6 - 0 * (a - b)) + ((-4 * a + 2 * b) - 0 * (a - b)) * l3) * l4 := by ring
    linarith

/-! ### Main All-Alphabet Classification Theorems (`n = 7` and `n = 8`) -/

/-- **Exact All-Alphabet Classification for `n = 7`**:
For every alphabet size `q ≥ 2`, `maxNonOverlappingCard q 7 = exactMaxCard7 q`. -/
theorem maxNonOverlappingCard_7_eq {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 7 = exactMaxCard7 q := by
  by_cases h12 : 12 ≤ q
  · rw [exactMaxCard7_of_ge_12 h12]
    exact exact_blackburn_threshold (by norm_num) (by simpa [blackburnThreshold] using h12)
  · apply le_antisymm _ (exactMaxCard7_le_maxNonOverlappingCard hq)
    apply maxNonOverlappingCard_le_of_profile_bound hq (by norm_num)
    intro F hrl
    have hr_lo : 1 ≤ F.r 1 := F.r1_pos
    have hr_hi : F.r 1 ≤ q / 2 := by have := F.level1_sum; omega
    have hl2_hi : F.l 2 ≤ (q - F.r 1) * F.r 1 := by
      have hs1 := F.level1_sum
      have hs2 := F.level_step 2 (by norm_num) (by norm_num)
      rw [sum_Icc_one_one] at hs2
      norm_num at hs2
      have ha : F.l 1 = q - F.r 1 := by omega
      rw [ha] at hs2; omega
    have hq_lt : q < 12 := lt_of_not_ge h12
    interval_cases q
    · have hchk : checkBound7Bool 2 (5 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (5 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 2 = 5 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 3 (99 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (99 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 3 = 99 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 4 (829 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (829 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 4 = 829 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 5 (4181 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (4181 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 5 = 4181 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 6 (15625 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (15625 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 6 = 15625 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 7 (46656 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (46656 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 7 = 46656 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 8 (117649 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (117649 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 8 = 117649 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 9 (262144 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (262144 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 9 = 262144 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 10 (536750 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (536750 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 10 = 536750 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hchk : checkBound7Bool 11 (1068028 : ℤ) = true := rfl
      have hleZ : (F.size : ℤ) ≤ (1068028 : ℤ) :=
        (size_le_boundTriple7 F hrl).trans (checkBound7Bool_sound hchk hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard7 11 = 1068028 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ

/-- Characterization of all exceptional alphabet sizes `q ≥ 2` where `S_7(q) > B_7(q)`
(Open Problem 2 of Chee, `arXiv:2611.28776`, at `n = 7`). -/
theorem maxNonOverlappingCard_7_gt_blackburnBound_iff {q : ℕ} (hq : 2 ≤ q) :
    blackburnBound 7 q < maxNonOverlappingCard q 7 ↔
      q ∈ ({2, 3, 4, 5, 10, 11} : Finset ℕ) := by
  rw [maxNonOverlappingCard_7_eq hq]
  by_cases h12 : 12 ≤ q
  · rw [exactMaxCard7_of_ge_12 h12]
    simp only [lt_self_iff_false, false_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hq_lt : q < 12 := lt_of_not_ge h12
    interval_cases q <;> decide

private lemma chk8_q2_s0 : checkBound8SliceBool 2 1 1 (8 : ℤ) = true := rfl

private lemma boundTriple8_le_q2 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 1) (hl2 : l2 ≤ (2 - b) * b) :
    boundTriple8 (2 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (8 : ℤ) := by
  exact checkBound8SliceBool_sound chk8_q2_s0 (by omega) (by omega) hl2

private lemma chk8_q3_s0 : checkBound8SliceBool 3 1 1 (247 : ℤ) = true := rfl

private lemma boundTriple8_le_q3 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 1) (hl2 : l2 ≤ (3 - b) * b) :
    boundTriple8 (3 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (247 : ℤ) := by
  exact checkBound8SliceBool_sound chk8_q3_s0 (by omega) (by omega) hl2

private lemma chk8_q4_s0 : checkBound8SliceBool 4 1 2 (2753 : ℤ) = true := rfl

private lemma boundTriple8_le_q4 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hl2 : l2 ≤ (4 - b) * b) :
    boundTriple8 (4 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (2753 : ℤ) := by
  exact checkBound8SliceBool_sound chk8_q4_s0 (by omega) (by omega) hl2

private lemma chk8_q5_s0 : checkBound8SliceBool 5 1 2 (17711 : ℤ) = true := rfl

private lemma boundTriple8_le_q5 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (hl2 : l2 ≤ (5 - b) * b) :
    boundTriple8 (5 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (17711 : ℤ) := by
  exact checkBound8SliceBool_sound chk8_q5_s0 (by omega) (by omega) hl2

private lemma chk8_q6_s0 : checkBound8SliceBool 6 1 2 (79244 : ℤ) = true := rfl

private lemma chk8_q6_s1 : checkBound8SliceBool 6 3 1 (79244 : ℤ) = true := rfl

private lemma boundTriple8_le_q6 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 3) (hl2 : l2 ≤ (6 - b) * b) :
    boundTriple8 (6 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (79244 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q6_s0 (by omega) h0 hl2
  exact checkBound8SliceBool_sound chk8_q6_s1 (by omega) (by omega) hl2

private lemma chk8_q7_s0 : checkBound8SliceBool 7 1 2 (279936 : ℤ) = true := rfl

private lemma chk8_q7_s1 : checkBound8SliceBool 7 3 1 (279936 : ℤ) = true := rfl

private lemma boundTriple8_le_q7 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 3) (hl2 : l2 ≤ (7 - b) * b) :
    boundTriple8 (7 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (279936 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q7_s0 (by omega) h0 hl2
  exact checkBound8SliceBool_sound chk8_q7_s1 (by omega) (by omega) hl2

private lemma chk8_q8_s0 : checkBound8SliceBool 8 1 2 (823543 : ℤ) = true := rfl

private lemma chk8_q8_s1 : checkBound8SliceBool 8 3 2 (823543 : ℤ) = true := rfl

private lemma boundTriple8_le_q8 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 4) (hl2 : l2 ≤ (8 - b) * b) :
    boundTriple8 (8 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (823543 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q8_s0 (by omega) h0 hl2
  exact checkBound8SliceBool_sound chk8_q8_s1 (by omega) (by omega) hl2

private lemma chk8_q9_s0 : checkBound8SliceBool 9 1 2 (2097152 : ℤ) = true := rfl

private lemma chk8_q9_s1 : checkBound8SliceBool 9 3 2 (2097152 : ℤ) = true := rfl

private lemma boundTriple8_le_q9 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 4) (hl2 : l2 ≤ (9 - b) * b) :
    boundTriple8 (9 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (2097152 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q9_s0 (by omega) h0 hl2
  exact checkBound8SliceBool_sound chk8_q9_s1 (by omega) (by omega) hl2

private lemma chk8_q10_s0 : checkBound8SliceBool 10 1 2 (4782969 : ℤ) = true := rfl

private lemma chk8_q10_s1 : checkBound8SliceBool 10 3 2 (4782969 : ℤ) = true := rfl

private lemma chk8_q10_s2 : checkBound8SliceBool 10 5 1 (4782969 : ℤ) = true := rfl

private lemma boundTriple8_le_q10 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 5) (hl2 : l2 ≤ (10 - b) * b) :
    boundTriple8 (10 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (4782969 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q10_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q10_s1 (by omega) h1 hl2
  exact checkBound8SliceBool_sound chk8_q10_s2 (by omega) (by omega) hl2

private lemma chk8_q11_s0 : checkBound8SliceBool 11 1 2 (10000000 : ℤ) = true := rfl

private lemma chk8_q11_s1 : checkBound8SliceBool 11 3 2 (10000000 : ℤ) = true := rfl

private lemma chk8_q11_s2 : checkBound8SliceBool 11 5 1 (10000000 : ℤ) = true := rfl

private lemma boundTriple8_le_q11 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 5) (hl2 : l2 ≤ (11 - b) * b) :
    boundTriple8 (11 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (10000000 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q11_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q11_s1 (by omega) h1 hl2
  exact checkBound8SliceBool_sound chk8_q11_s2 (by omega) (by omega) hl2

private lemma chk8_q12_s0 : checkBound8SliceBool 12 1 2 (20315879 : ℤ) = true := rfl

private lemma chk8_q12_s1 : checkBound8SliceBool 12 3 2 (20315879 : ℤ) = true := rfl

private lemma chk8_q12_s2 : checkBound8SliceBool 12 5 2 (20315879 : ℤ) = true := rfl

private lemma boundTriple8_le_q12 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (hl2 : l2 ≤ (12 - b) * b) :
    boundTriple8 (12 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (20315879 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q12_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q12_s1 (by omega) h1 hl2
  exact checkBound8SliceBool_sound chk8_q12_s2 (by omega) (by omega) hl2

private lemma chk8_q13_s0 : checkBound8SliceBool 13 1 2 (39104984 : ℤ) = true := rfl

private lemma chk8_q13_s1 : checkBound8SliceBool 13 3 2 (39104984 : ℤ) = true := rfl

private lemma chk8_q13_s2 : checkBound8SliceBool 13 5 2 (39104984 : ℤ) = true := rfl

private lemma boundTriple8_le_q13 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (hl2 : l2 ≤ (13 - b) * b) :
    boundTriple8 (13 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (39104984 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q13_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q13_s1 (by omega) h1 hl2
  exact checkBound8SliceBool_sound chk8_q13_s2 (by omega) (by omega) hl2

private lemma chk8_q14_s0 : checkBound8SliceBool 14 1 2 (71663616 : ℤ) = true := rfl

private lemma chk8_q14_s1 : checkBound8SliceBool 14 3 2 (71663616 : ℤ) = true := rfl

private lemma chk8_q14_s2 : checkBound8SliceBool 14 5 2 (71663616 : ℤ) = true := rfl

private lemma chk8_q14_s3 : checkBound8SliceBool 14 7 1 (71663616 : ℤ) = true := rfl

private lemma boundTriple8_le_q14 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 7) (hl2 : l2 ≤ (14 - b) * b) :
    boundTriple8 (14 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (71663616 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q14_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q14_s1 (by omega) h1 hl2
  by_cases h2 : b < 7
  · exact checkBound8SliceBool_sound chk8_q14_s2 (by omega) h2 hl2
  exact checkBound8SliceBool_sound chk8_q14_s3 (by omega) (by omega) hl2

private lemma chk8_q15_s0 : checkBound8SliceBool 15 1 2 (125497034 : ℤ) = true := rfl

private lemma chk8_q15_s1 : checkBound8SliceBool 15 3 2 (125497034 : ℤ) = true := rfl

private lemma chk8_q15_s2 : checkBound8SliceBool 15 5 2 (125497034 : ℤ) = true := rfl

private lemma chk8_q15_s3 : checkBound8SliceBool 15 7 1 (125497034 : ℤ) = true := rfl

private lemma boundTriple8_le_q15 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 7) (hl2 : l2 ≤ (15 - b) * b) :
    boundTriple8 (15 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (125497034 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q15_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q15_s1 (by omega) h1 hl2
  by_cases h2 : b < 7
  · exact checkBound8SliceBool_sound chk8_q15_s2 (by omega) h2 hl2
  exact checkBound8SliceBool_sound chk8_q15_s3 (by omega) (by omega) hl2

private lemma chk8_q16_s0 : checkBound8SliceBool 16 1 2 (210827008 : ℤ) = true := rfl

private lemma chk8_q16_s1 : checkBound8SliceBool 16 3 2 (210827008 : ℤ) = true := rfl

private lemma chk8_q16_s2 : checkBound8SliceBool 16 5 2 (210827008 : ℤ) = true := rfl

private lemma chk8_q16_s3 : checkBound8SliceBool 16 7 2 (210827008 : ℤ) = true := rfl

private lemma boundTriple8_le_q16 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 8) (hl2 : l2 ≤ (16 - b) * b) :
    boundTriple8 (16 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (210827008 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q16_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q16_s1 (by omega) h1 hl2
  by_cases h2 : b < 7
  · exact checkBound8SliceBool_sound chk8_q16_s2 (by omega) h2 hl2
  exact checkBound8SliceBool_sound chk8_q16_s3 (by omega) (by omega) hl2

private lemma chk8_q17_s0 : checkBound8SliceBool 17 1 2 (341718750 : ℤ) = true := rfl

private lemma chk8_q17_s1 : checkBound8SliceBool 17 3 2 (341718750 : ℤ) = true := rfl

private lemma chk8_q17_s2 : checkBound8SliceBool 17 5 2 (341718750 : ℤ) = true := rfl

private lemma chk8_q17_s3 : checkBound8SliceBool 17 7 2 (341718750 : ℤ) = true := rfl

private lemma boundTriple8_le_q17 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 8) (hl2 : l2 ≤ (17 - b) * b) :
    boundTriple8 (17 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (341718750 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q17_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q17_s1 (by omega) h1 hl2
  by_cases h2 : b < 7
  · exact checkBound8SliceBool_sound chk8_q17_s2 (by omega) h2 hl2
  exact checkBound8SliceBool_sound chk8_q17_s3 (by omega) (by omega) hl2

private lemma chk8_q18_s0 : checkBound8SliceBool 18 1 2 (536870912 : ℤ) = true := rfl

private lemma chk8_q18_s1 : checkBound8SliceBool 18 3 2 (536870912 : ℤ) = true := rfl

private lemma chk8_q18_s2 : checkBound8SliceBool 18 5 2 (536870912 : ℤ) = true := rfl

private lemma chk8_q18_s3 : checkBound8SliceBool 18 7 2 (536870912 : ℤ) = true := rfl

private lemma chk8_q18_s4 : checkBound8SliceBool 18 9 1 (536870912 : ℤ) = true := rfl

private lemma boundTriple8_le_q18 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 9) (hl2 : l2 ≤ (18 - b) * b) :
    boundTriple8 (18 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (536870912 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q18_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q18_s1 (by omega) h1 hl2
  by_cases h2 : b < 7
  · exact checkBound8SliceBool_sound chk8_q18_s2 (by omega) h2 hl2
  by_cases h3 : b < 9
  · exact checkBound8SliceBool_sound chk8_q18_s3 (by omega) h3 hl2
  exact checkBound8SliceBool_sound chk8_q18_s4 (by omega) (by omega) hl2

private lemma chk8_q19_s0 : checkBound8SliceBool 19 1 2 (820677346 : ℤ) = true := rfl

private lemma chk8_q19_s1 : checkBound8SliceBool 19 3 2 (820677346 : ℤ) = true := rfl

private lemma chk8_q19_s2 : checkBound8SliceBool 19 5 2 (820677346 : ℤ) = true := rfl

private lemma chk8_q19_s3 : checkBound8SliceBool 19 7 2 (820677346 : ℤ) = true := rfl

private lemma chk8_q19_s4 : checkBound8SliceBool 19 9 1 (820677346 : ℤ) = true := rfl

private lemma boundTriple8_le_q19 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 9) (hl2 : l2 ≤ (19 - b) * b) :
    boundTriple8 (19 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (820677346 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q19_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q19_s1 (by omega) h1 hl2
  by_cases h2 : b < 7
  · exact checkBound8SliceBool_sound chk8_q19_s2 (by omega) h2 hl2
  by_cases h3 : b < 9
  · exact checkBound8SliceBool_sound chk8_q19_s3 (by omega) h3 hl2
  exact checkBound8SliceBool_sound chk8_q19_s4 (by omega) (by omega) hl2

private lemma chk8_q20_s0 : checkBound8SliceBool 20 1 2 (1232802264 : ℤ) = true := rfl

private lemma chk8_q20_s1 : checkBound8SliceBool 20 3 2 (1232802264 : ℤ) = true := rfl

private lemma chk8_q20_s2 : checkBound8SliceBool 20 5 2 (1232802264 : ℤ) = true := rfl

private lemma chk8_q20_s3 : checkBound8SliceBool 20 7 2 (1232802264 : ℤ) = true := rfl

private lemma chk8_q20_s4 : checkBound8SliceBool 20 9 2 (1232802264 : ℤ) = true := rfl

private lemma boundTriple8_le_q20 {b l2 : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ 10) (hl2 : l2 ≤ (20 - b) * b) :
    boundTriple8 (20 : ℤ) (b : ℤ) (l2 : ℤ) ≤ (1232802264 : ℤ) := by
  by_cases h0 : b < 3
  · exact checkBound8SliceBool_sound chk8_q20_s0 (by omega) h0 hl2
  by_cases h1 : b < 5
  · exact checkBound8SliceBool_sound chk8_q20_s1 (by omega) h1 hl2
  by_cases h2 : b < 7
  · exact checkBound8SliceBool_sound chk8_q20_s2 (by omega) h2 hl2
  by_cases h3 : b < 9
  · exact checkBound8SliceBool_sound chk8_q20_s3 (by omega) h3 hl2
  exact checkBound8SliceBool_sound chk8_q20_s4 (by omega) (by omega) hl2

/-- **Exact All-Alphabet Classification for `n = 8`**:
For every alphabet size `q ≥ 2`, `maxNonOverlappingCard q 8 = exactMaxCard8 q`. -/
theorem maxNonOverlappingCard_8_eq {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 8 = exactMaxCard8 q := by
  by_cases h21 : 21 ≤ q
  · rw [exactMaxCard8_of_ge_21 h21]
    exact exact_blackburn_threshold (by norm_num) (by simpa [blackburnThreshold] using h21)
  · apply le_antisymm _ (exactMaxCard8_le_maxNonOverlappingCard hq)
    apply maxNonOverlappingCard_le_of_profile_bound hq (by norm_num)
    intro F hrl
    have hr_lo : 1 ≤ F.r 1 := F.r1_pos
    have hr_hi : F.r 1 ≤ q / 2 := by have := F.level1_sum; omega
    have hl2_hi : F.l 2 ≤ (q - F.r 1) * F.r 1 := by
      have hs1 := F.level1_sum
      have hs2 := F.level_step 2 (by norm_num) (by norm_num)
      rw [sum_Icc_one_one] at hs2
      norm_num at hs2
      have ha : F.l 1 = q - F.r 1 := by omega
      rw [ha] at hs2; omega
    have hq_lt : q < 21 := lt_of_not_ge h21
    interval_cases q
    · have hleZ : (F.size : ℤ) ≤ (8 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q2 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 2 = 8 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (247 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q3 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 3 = 247 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (2753 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q4 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 4 = 2753 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (17711 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q5 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 5 = 17711 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (79244 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q6 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 6 = 79244 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (279936 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q7 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 7 = 279936 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (823543 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q8 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 8 = 823543 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (2097152 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q9 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 9 = 2097152 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (4782969 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q10 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 10 = 4782969 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (10000000 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q11 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 11 = 10000000 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (20315879 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q12 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 12 = 20315879 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (39104984 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q13 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 13 = 39104984 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (71663616 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q14 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 14 = 71663616 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (125497034 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q15 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 15 = 125497034 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (210827008 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q16 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 16 = 210827008 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (341718750 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q17 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 17 = 341718750 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (536870912 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q18 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 18 = 536870912 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (820677346 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q19 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 19 = 820677346 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ
    · have hleZ : (F.size : ℤ) ≤ (1232802264 : ℤ) :=
        (size_le_boundTriple8 F hrl).trans (boundTriple8_le_q20 hr_lo hr_hi hl2_hi)
      have hM : exactMaxCard8 20 = 1232802264 := by decide
      rw [hM]
      exact Int.ofNat_le.mp hleZ

/-- Characterization of all exceptional alphabet sizes `q ≥ 2` where `S_8(q) > B_8(q)`
(Open Problem 2 of Chee, `arXiv:2611.28776`, at `n = 8`). -/
theorem maxNonOverlappingCard_8_gt_blackburnBound_iff {q : ℕ} (hq : 2 ≤ q) :
    blackburnBound 8 q < maxNonOverlappingCard q 8 ↔
      q ∈ ({2, 3, 4, 5, 6, 12, 13, 20} : Finset ℕ) := by
  rw [maxNonOverlappingCard_8_eq hq]
  by_cases h21 : 21 ≤ q
  · rw [exactMaxCard8_of_ge_21 h21]
    simp only [lt_self_iff_false, false_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hq_lt : q < 21 := lt_of_not_ge h21
    interval_cases q <;> decide

end TruthMines.NonOverlappingCodes
