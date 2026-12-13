/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.NonOverlappingCodes.Length9Classifications

/-!
# Exact All-Alphabet Classification of `S_{10}(q)`

This module determines the exact maximum size `S_{10}(q) = maxNonOverlappingCard q 10` of a
length-`10` non-overlapping code over a `q`-letter alphabet for **every** `q ≥ 2`, and proves that
the multi-band exceptional alphabet set `ℰ_{10} = {q ≥ 2 : S_{10}(q) > B_{10}(q)}` is
`{2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35}` (14 alphabets across 4 bands below
`q_0(10) = 36`), advancing Open Problem 2 of Yeow Meng Chee (`arXiv:2611.28776`, Section IV).
-/

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators
open VerifierPrimitives

/-- Exact maximum non-overlapping code size `S_{10}(q)` for every alphabet size `q ≥ 2`. -/
def exactMaxCard10 (q : ℕ) : ℕ :=
  match q with
  | 2 => 24
  | 3 => 1792
  | 4 => 34921
  | 5 => 341792
  | 6 => 2188243
  | 7 => 10458821
  | 8 => 40676943
  | 14 => 10749316896
  | 15 => 21651847576
  | 16 => 41670768673
  | 17 => 77032046368
  | 25 => 3634664527581
  | 26 => 5407901580351
  | 35 => 105806879913096
  | _ => blackburnBound 10 q

private lemma exactMaxCard10_of_ge_36 {q : ℕ} (hq : 36 ≤ q) :
    exactMaxCard10 q = blackburnBound 10 q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm]
  rfl

/-! ### 1. Constructive Profile Witnesses for All `n = 10` Alphabets -/

private def listAt10 (xs : List ℕ) (i : ℕ) : ℕ :=
  xs.getD (i - 1) 0

private abbrev ValidProfileLists10 (q : ℕ) (ls rs : List ℕ) : Prop :=
  listAt10 ls 1 + listAt10 rs 1 = q ∧
  0 < listAt10 ls 1 ∧
  0 < listAt10 rs 1 ∧
  ∀ m ∈ Finset.Icc 2 9,
    listAt10 ls m + listAt10 rs m =
      ∑ i ∈ Finset.Icc 1 (m - 1), listAt10 ls i * listAt10 rs (m - i)

private def profileOfLists10 {q : ℕ} {ls rs : List ℕ}
    (h : ValidProfileLists10 q ls rs) : FeasibleProfile q 10 where
  l := listAt10 ls
  r := listAt10 rs
  level1_sum := h.1
  l1_pos := h.2.1
  r1_pos := h.2.2.1
  level_step m hm2 hmn := h.2.2.2 m (Finset.mem_Icc.mpr ⟨hm2, hmn⟩)

private lemma le_maxNonOverlappingCard10_of_validLists {q M : ℕ}
    (ls rs : List ℕ) (h : ValidProfileLists10 q ls rs)
    (hM : M ≤ (profileOfLists10 h).size) :
    M ≤ maxNonOverlappingCard q 10 := by
  obtain ⟨C, hC, hcard⟩ := exists_code_of_feasibleProfile (by decide : 2 ≤ 10) (profileOfLists10 h)
  exact hM.trans (hcard ▸ card_le_maxNonOverlappingCard hC)

private lemma exactMaxCard10_le_maxNonOverlappingCard {q : ℕ} (_hq : 2 ≤ q) :
    exactMaxCard10 q ≤ maxNonOverlappingCard q 10 := by
  match q with
  | 2 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 2) (M := 24)
        [1, 0, 0, 1, 1, 2, 4, 7, 13] [1, 1, 1, 0, 0, 0, 0, 0, 0] (by decide) (by decide)
  | 3 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 3) (M := 1792)
        [2, 2, 0, 0, 0, 0, 0, 0, 0] [1, 0, 2, 4, 12, 32, 88, 240, 656] (by decide) (by decide)
  | 4 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 4) (M := 34921)
        [3, 2, 0, 0, 0, 0, 0, 0, 0] [1, 1, 5, 17, 61, 217, 773, 2753, 9805]
        (by decide) (by decide)
  | 5 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 5) (M := 341792)
        [4, 2, 0, 0, 0, 0, 0, 0, 0] [1, 2, 10, 44, 196, 872, 3880, 17264, 76816]
        (by decide) (by decide)
  | 6 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 6) (M := 2188243)
        [5, 2, 0, 0, 0, 0, 0, 0, 0] [1, 3, 17, 91, 489, 2627, 14113, 75819, 407321]
        (by decide) (by decide)
  | 7 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 7) (M := 10458821)
        [6, 1, 0, 0, 0, 0, 0, 0, 0] [1, 5, 31, 191, 1177, 7253, 44695, 275423, 1697233]
        (by decide) (by decide)
  | 8 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 8) (M := 40676943)
        [7, 1, 0, 0, 0, 0, 0, 0, 0] [1, 6, 43, 307, 2192, 15651, 111749, 797894, 5697007]
        (by decide) (by decide)
  | 14 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 14) (M := 10749316896)
        [12, 6, 0, 0, 0, 0, 0, 0, 0]
        [2, 18, 228, 2844, 35496, 443016, 5529168, 69008112, 861272352]
        (by decide) (by decide)
  | 15 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 15) (M := 21651847576)
        [13, 5, 0, 0, 0, 0, 0, 0, 0]
        [2, 21, 283, 3784, 50607, 676811, 9051578, 121054569, 1618967287]
        (by decide) (by decide)
  | 16 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 16) (M := 41670768673)
        [14, 3, 0, 0, 0, 0, 0, 0, 0]
        [2, 25, 356, 5059, 71894, 1021693, 14519384, 206336455, 2932268522]
        (by decide) (by decide)
  | 17 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 17) (M := 77032046368)
        [15, 2, 0, 0, 0, 0, 0, 0, 0]
        [2, 28, 424, 6416, 97088, 1469152, 22231456, 336410144, 5090615072]
        (by decide) (by decide)
  | 25 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 25) (M := 3634664527581)
        [22, 5, 0, 0, 0, 0, 0, 0, 0]
        [3, 61, 1357, 30159, 670283, 14897021, 331085877, 7358374399, 163539666163]
        (by decide) (by decide)
  | 26 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 26) (M := 5407901580351)
        [23, 3, 0, 0, 0, 0, 0, 0, 0]
        [3, 66, 1527, 35319, 816918, 18895071, 437037387, 10108545114, 233807649783]
        (by decide) (by decide)
  | 35 =>
      exact le_maxNonOverlappingCard10_of_validLists (q := 35) (M := 105806879913096)
        [31, 4, 0, 0, 0, 0, 0, 0, 0]
        [4, 120, 3736, 116296, 3620120, 112688904, 3507836504, 109193687240, 3399035650456]
        (by decide) (by decide)
  | 0 | 1 | 9 | 10 | 11 | 12 | 13 | 18 | 19 | 20 | 21 | 22 | 23 | 24
  | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | _ + 36 =>
      dsimp [exactMaxCard10]
      exact blackburnBound_le_maxNonOverlappingCard (by decide)

/-! ### 2. Pure-`ℕ` Separable Affine-Bilinear Box Upper Bound and 3D Tree Verifier -/

private lemma feasible_step5_nat {q n : ℕ} (hn : 6 ≤ n) (F : FeasibleProfile q n) :
    F.l 5 + F.r 5 = F.l 1 * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * F.r 1 := by
  have h := F.level_step 5 (by omega) (by omega)
  have h1 : Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} := by decide
  rw [h1] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton] at h
  change F.l 5 + F.r 5 = F.l 1 * F.r 4 + (F.l 2 * F.r 3 + (F.l 3 * F.r 2 + F.l 4 * F.r 1)) at h
  omega

private lemma sum_Icc_10_1 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 1, f i = f 1 := by simp
private lemma sum_Icc_10_2 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  have : Finset.Icc 1 2 = {1, 2} := by decide
  rw [this]; simp
private lemma sum_Icc_10_3 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  have : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [this]; simp; omega
private lemma sum_Icc_10_4 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  have : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [this]; simp; omega

private lemma halfHorizonDP_10_local (l r : ℕ → ℕ) (hba : r 1 ≤ l 1) :
    halfHorizonDP 10 l r =
      let dp8 := max (l 1 * r 1 + r 2) (l 1 * l 1 + l 2)
      let dp7 := max (dp8 * r 1 + l 1 * r 2 + r 3) (dp8 * l 1 + l 1 * l 2 + l 3)
      let dp6 := max (dp7 * r 1 + dp8 * r 2 + l 1 * r 3 + r 4)
                     (dp7 * l 1 + dp8 * l 2 + l 1 * l 3 + l 4)
      dp6 * (l 1 * r 5 + l 2 * r 4 + l 3 * r 3 + l 4 * r 2 + l 5 * r 1) +
      dp7 * (l 2 * r 5 + l 3 * r 4 + l 4 * r 3 + l 5 * r 2) +
      dp8 * (l 3 * r 5 + l 4 * r 4 + l 5 * r 3) +
      l 1 * (l 4 * r 5 + l 5 * r 4) +
      l 5 * r 5 := by
  dsimp only
  set dp8 := max (l 1 * r 1 + r 2) (l 1 * l 1 + l 2)
  set dp7 := max (dp8 * r 1 + l 1 * r 2 + r 3) (dp8 * l 1 + l 1 * l 2 + l 3)
  set dp6 := max (dp7 * r 1 + dp8 * r 2 + l 1 * r 3 + r 4)
                 (dp7 * l 1 + dp8 * l 2 + l 1 * l 3 + l 4)
  have hW0 : halfHorizonWeight l r 0 = 1 := rfl
  have hW1 : halfHorizonWeight l r 1 = l 1 := by
    rw [halfHorizonWeight_succ l r 0]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_10_1, sum_Icc_10_1]
    simp only [Nat.sub_self, hW0, Nat.one_mul]
    exact Nat.max_eq_right hba
  have hW2 : halfHorizonWeight l r 2 = dp8 := by
    rw [halfHorizonWeight_succ l r 1]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_10_2, sum_Icc_10_2]
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_self, hW1, hW0, Nat.one_mul]
    rfl
  have hW3 : halfHorizonWeight l r 3 = dp7 := by
    rw [halfHorizonWeight_succ l r 2]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_10_3, sum_Icc_10_3]
    simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hW2, hW1, hW0,
      Nat.one_mul]
    rfl
  have hW4 : halfHorizonWeight l r 4 = dp6 := by
    rw [halfHorizonWeight_succ l r 3]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_10_4, sum_Icc_10_4]
    simp only [show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      Nat.sub_self, hW3, hW2, hW1, hW0, Nat.one_mul]
    rfl
  unfold halfHorizonDP
  have hset : Finset.Icc (10 / 2 + 1) 10 = {6, 7, 8, 9, 10} := by decide
  rw [hset]
  simp only [Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (9 : ℕ) ∉ ({10} : Finset ℕ)),
    Finset.sum_singleton]
  simp only [show 10 - 6 = 4 by rfl, show 10 - 7 = 3 by rfl, show 10 - 8 = 2 by rfl,
    show 10 - 9 = 1 by rfl, Nat.sub_self, hW4, hW3, hW2, hW1, hW0, Nat.one_mul]
  have hb6 : halfHorizonBase 10 l r 6 =
      l 1 * r 5 + l 2 * r 4 + l 3 * r 3 + l 4 * r 2 + l 5 * r 1 := by
    unfold halfHorizonBase
    have : Finset.Icc (6 - 10 / 2) (min (10 / 2) (6 - 1)) = {1, 2, 3, 4, 5} := by decide
    rw [this]; simp; ring
  have hb7 : halfHorizonBase 10 l r 7 = l 2 * r 5 + l 3 * r 4 + l 4 * r 3 + l 5 * r 2 := by
    unfold halfHorizonBase
    have : Finset.Icc (7 - 10 / 2) (min (10 / 2) (7 - 1)) = {2, 3, 4, 5} := by decide
    rw [this]; simp; ring
  have hb8 : halfHorizonBase 10 l r 8 = l 3 * r 5 + l 4 * r 4 + l 5 * r 3 := by
    unfold halfHorizonBase
    have : Finset.Icc (8 - 10 / 2) (min (10 / 2) (8 - 1)) = {3, 4, 5} := by decide
    rw [this]; simp; ring
  have hb9 : halfHorizonBase 10 l r 9 = l 4 * r 5 + l 5 * r 4 := by
    unfold halfHorizonBase
    have : Finset.Icc (9 - 10 / 2) (min (10 / 2) (9 - 1)) = {4, 5} := by decide
    rw [this]; simp
  have hb10 : halfHorizonBase 10 l r 10 = l 5 * r 5 := by
    unfold halfHorizonBase
    have : Finset.Icc (10 - 10 / 2) (min (10 / 2) (10 - 1)) = {5} := by decide
    rw [this]; simp
  rw [hb6, hb7, hb8, hb9, hb10]
  ring

private def max1DTermNat (u v V_lo U_lo r_p r_n d : ℕ) : ℕ :=
  strictNat (V_lo * u + r_p) fun A1p =>
  strictNat (U_lo * v + r_n) fun A1n =>
  cond (Nat.ble A1p A1n) 0 <|
  strictNat (u * v) fun K =>
  cond (Nat.beq K 0) ((A1p - A1n) * d) <|
  maxQuadNat K A1p A1n 0 0 0 d

private lemma le_max1DTermNat {u v V_lo U_lo r_p r_n d t : ℕ} (ht : t ≤ d) :
    (((V_lo * u + r_p : ℕ) : ℤ) - ((U_lo * v + r_n : ℕ) : ℤ)) * (t : ℤ) -
      (u : ℤ) * (v : ℤ) * (t : ℤ) * (t : ℤ) ≤
    (max1DTermNat u v V_lo U_lo r_p r_n d : ℤ) := by
  unfold max1DTermNat
  simp only [strictNat_eq]
  set A1p : ℕ := V_lo * u + r_p
  set A1n : ℕ := U_lo * v + r_n
  cases hcmp : Nat.ble A1p A1n
  · rw [Bool.cond_false]
    have hgt : A1n < A1p := by
      by_contra hle
      have hb : Nat.ble A1p A1n = true := Nat.ble_eq.mpr (by omega)
      rw [hb] at hcmp; cases hcmp
    cases hK : Nat.beq (u * v) 0
    · rw [Bool.cond_false]
      have hKpos : 1 ≤ u * v := by
        by_contra h0
        have hb : Nat.beq (u * v) 0 = true := Nat.beq_eq.mpr (by omega)
        rw [hb] at hK; cases hK
      have hid : ((A1p : ℤ) - (A1n : ℤ)) * (t : ℤ) - (u : ℤ) * (v : ℤ) * (t : ℤ) * (t : ℤ) =
          evalQuadInt (-((u * v : ℕ) : ℤ)) ((A1p : ℤ) - (A1n : ℤ))
            (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (t : ℤ) := by
        unfold evalQuadInt; push_cast; ring
      rw [hid]
      exact le_maxQuadNat hKpos (Nat.cast_nonneg _) (Int.ofNat_le.mpr ht)
    · rw [Bool.cond_true]
      have huv0 : u * v = 0 := Nat.beq_eq.mp hK
      have huvZ : (u : ℤ) * (v : ℤ) = 0 := by exact_mod_cast huv0
      have hzero : (u : ℤ) * (v : ℤ) * (t : ℤ) * (t : ℤ) = 0 := by rw [huvZ]; ring
      have hmul : ((A1p : ℤ) - (A1n : ℤ)) * (t : ℤ) ≤ (((A1p - A1n) * d : ℕ) : ℤ) := by
        have hsub : (A1p : ℤ) - (A1n : ℤ) = ((A1p - A1n : ℕ) : ℤ) := by omega
        rw [Nat.cast_mul, hsub]
        exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ht) (Nat.cast_nonneg _)
      linarith
  · rw [Bool.cond_true]
    have hle : A1p ≤ A1n := Nat.ble_eq.mp hcmp
    have h1 : ((A1p : ℤ) - (A1n : ℤ)) * (t : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (u : ℤ) * (v : ℤ) * (t : ℤ) * (t : ℤ) := by positivity
    push_cast; linarith

private def ubBox10ValA (a b lo2 hi2 lo3 hi3 lo4 hi4 : ℕ) : ℕ :=
  strictNat (a * b) fun w2 =>
  strictNat (w2 - lo2) fun r2_hi =>
  strictNat (a * w2 - (a - b) * lo2) fun w3_hi =>
  strictNat (w3_hi - lo3) fun r3_hi =>
  strictNat (maxQuadNat 1 w2 0 0 0 lo2 hi2) fun l2r2_hi =>
  strictNat (a * w3_hi - (a - b) * lo3 + l2r2_hi) fun w4_hi =>
  strictNat (w4_hi - lo4) fun r4_hi =>
  strictNat (a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi) fun w5_hi =>
  strictNat (maxNat (a * b + r2_hi) (a * a + hi2)) fun dp8_hi =>
  strictNat (maxNat (dp8_hi * b + a * r2_hi + r3_hi) (dp8_hi * a + a * hi2 + hi3)) fun dp7_hi =>
  strictNat (maxNat (dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi)
    (dp7_hi * a + dp8_hi * hi2 + a * hi3 + hi4)) fun dp6_hi =>
  strictNat (maxQuadNat 1 w3_hi 0 0 0 lo3 hi3) fun l3r3_hi =>
  strictNat (maxQuadNat 1 w4_hi 0 0 0 lo4 hi4) fun l4r4_hi =>
  maxQuadNat 1
    (dp6_hi * b + dp7_hi * r2_hi + dp8_hi * r3_hi + a * r4_hi + w5_hi)
    (dp6_hi * a + dp7_hi * hi2 + dp8_hi * hi3 + a * hi4)
    (dp6_hi * (a * w5_hi + hi2 * r4_hi + l3r3_hi + hi4 * r2_hi) +
      dp7_hi * (hi2 * w5_hi + hi3 * r4_hi + hi4 * r3_hi) +
      dp8_hi * (hi3 * w5_hi + l4r4_hi) + a * (hi4 * w5_hi))
    0 0 w5_hi

private lemma prod_sub_le_maxQuadNat {w x lo hi : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) {y : ℕ} (hy : x + y ≤ w) :
    x * y ≤ maxQuadNat 1 w 0 0 0 lo hi := by
  suffices h : ((x * y : ℕ) : ℤ) ≤ (maxQuadNat 1 w 0 0 0 lo hi : ℤ) from Int.ofNat_le.mp h
  have h1 : ((x * y : ℕ) : ℤ) ≤ (x : ℤ) * ((w : ℤ) - (x : ℤ)) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
  have hid : (x : ℤ) * ((w : ℤ) - (x : ℤ)) =
      evalQuadInt (-(1 : ℤ)) (((w : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
        (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (x : ℤ) := by
    unfold evalQuadInt; push_cast; ring
  exact h1.trans (hid ▸ le_maxQuadNat (by decide) (Int.ofNat_le.mpr hlo) (Int.ofNat_le.mpr hhi))

private lemma feasible_w4_add_le {q n : ℕ} (hn : 5 ≤ n) (F : FeasibleProfile q n)
    (hrl : F.r 1 ≤ F.l 1) {w3_hi lo3 l2r2_hi : ℕ}
    (hw3 : F.l 3 + F.r 3 ≤ w3_hi) (hlo3 : lo3 ≤ F.l 3) (hl2r2 : F.l 2 * F.r 2 ≤ l2r2_hi) :
    (F.l 1 - F.r 1) * lo3 + (F.l 4 + F.r 4) ≤ F.l 1 * w3_hi + l2r2_hi := by
  have h4 := feasible_step4_nat hn F
  suffices hZ : (((F.l 1 - F.r 1) * lo3 + (F.l 4 + F.r 4) : ℕ) : ℤ) ≤
      ((F.l 1 * w3_hi + l2r2_hi : ℕ) : ℤ) from Int.ofNat_le.mp hZ
  have h1 : (F.l 1 : ℤ) * ((F.l 3 : ℤ) + (F.r 3 : ℤ)) ≤ (F.l 1 : ℤ) * (w3_hi : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hw3) (Nat.cast_nonneg _)
  have h2 : ((F.l 1 : ℤ) - (F.r 1 : ℤ)) * (lo3 : ℤ) ≤ ((F.l 1 : ℤ) - (F.r 1 : ℤ)) * (F.l 3 : ℤ) :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlo3) (by omega)
  have h3 : (F.l 2 : ℤ) * (F.r 2 : ℤ) ≤ (l2r2_hi : ℤ) := by exact_mod_cast hl2r2
  have h4Z : (F.l 4 : ℤ) + (F.r 4 : ℤ) =
      (F.l 1 : ℤ) * (F.r 3 : ℤ) + (F.l 2 : ℤ) * (F.r 2 : ℤ) + (F.l 3 : ℤ) * (F.r 1 : ℤ) := by
    exact_mod_cast h4
  push_cast [Nat.cast_sub hrl]
  linarith

private lemma ubBox10ValA_sound {q : ℕ} (F : FeasibleProfile q 10) (hrl : F.r 1 ≤ F.l 1)
    {lo2 hi2 lo3 hi3 lo4 hi4 : ℕ}
    (hlo2 : lo2 ≤ F.l 2) (hhi2 : F.l 2 ≤ hi2) (_hhi2_w2 : hi2 ≤ F.l 1 * F.r 1)
    (hlo3 : lo3 ≤ F.l 3) (hhi3 : F.l 3 ≤ hi3)
    (hhi3_w3 : hi3 ≤ F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2)
    (hlo4 : lo4 ≤ F.l 4) (hhi4 : F.l 4 ≤ hi4)
    (hhi4_w4 : hi4 ≤ F.l 1 * (F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2) -
      (F.l 1 - F.r 1) * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2) :
    F.size ≤ ubBox10ValA (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 lo4 hi4 := by
  suffices hZ : (F.size : ℤ) ≤ (ubBox10ValA (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 lo4 hi4 : ℤ) from
    Int.ofNat_le.mp hZ
  have hdp := profile_size_le_halfHorizonDP (by decide : 4 ≤ 10) F
  refine le_trans (Int.ofNat_le.mpr hdp) ?_
  rw [halfHorizonDP_10_local F.l F.r hrl]
  unfold ubBox10ValA
  set a : ℕ := F.l 1
  set b : ℕ := F.r 1
  rw [strictNat_eq]; set w2 : ℕ := a * b
  rw [strictNat_eq]; set r2_hi : ℕ := w2 - lo2
  rw [strictNat_eq]; set w3_hi : ℕ := a * w2 - (a - b) * lo2
  rw [strictNat_eq]; set r3_hi : ℕ := w3_hi - lo3
  rw [strictNat_eq]; set l2r2_hi : ℕ := maxQuadNat 1 w2 0 0 0 lo2 hi2
  rw [strictNat_eq]; set w4_hi : ℕ := a * w3_hi - (a - b) * lo3 + l2r2_hi
  rw [strictNat_eq]; set r4_hi : ℕ := w4_hi - lo4
  rw [strictNat_eq]; set w5_hi : ℕ := a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi
  rw [strictNat_eq, maxNat_eq]; set dp8_hi : ℕ := max (a * b + r2_hi) (a * a + hi2)
  rw [strictNat_eq, maxNat_eq]
  set dp7_hi : ℕ := max (dp8_hi * b + a * r2_hi + r3_hi) (dp8_hi * a + a * hi2 + hi3)
  rw [strictNat_eq, maxNat_eq]
  set dp6_hi : ℕ := max (dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi)
                        (dp7_hi * a + dp8_hi * hi2 + a * hi3 + hi4)
  rw [strictNat_eq]; set l3r3_hi : ℕ := maxQuadNat 1 w3_hi 0 0 0 lo3 hi3
  rw [strictNat_eq]; set l4r4_hi : ℕ := maxQuadNat 1 w4_hi 0 0 0 lo4 hi4
  have h2N : F.l 2 + F.r 2 = w2 := feasible_step2_nat (by decide) F
  have hr2_le : F.r 2 ≤ r2_hi := by omega
  have hw3_add : a * lo2 + (F.l 3 + F.r 3) ≤ a * w2 + b * lo2 :=
    feasible_w3_add_le (by decide : 4 ≤ 10) F hrl hlo2
  have hw3_le : F.l 3 + F.r 3 ≤ w3_hi := by
    have hmul : (a - b) * lo2 + b * lo2 = a * lo2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hrl]
    have h1 : (a - b) * lo2 + (F.l 3 + F.r 3) ≤ a * w2 := by omega
    have hdef : w3_hi = a * w2 - (a - b) * lo2 := rfl
    omega
  have hr3_le : F.r 3 ≤ r3_hi := by omega
  have hl2r2_le : F.l 2 * F.r 2 ≤ l2r2_hi :=
    prod_sub_le_maxQuadNat hlo2 hhi2 (le_of_eq h2N)
  have hw4_add : (a - b) * lo3 + (F.l 4 + F.r 4) ≤ a * w3_hi + l2r2_hi :=
    feasible_w4_add_le (by decide : 5 ≤ 10) F hrl hw3_le hlo3 hl2r2_le
  have hw4_le : F.l 4 + F.r 4 ≤ w4_hi := by
    have hsub : (a - b) * lo3 ≤ a * w3_hi :=
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
        (Nat.mul_le_mul_left _ (hlo3.trans (hhi3.trans hhi3_w3)))
    have hdef : w4_hi = a * w3_hi - (a - b) * lo3 + l2r2_hi := rfl
    omega
  have hr4_le : F.r 4 ≤ r4_hi := by omega
  have hw5_le : F.l 5 + F.r 5 ≤ w5_hi := by
    have h5 : F.l 5 + F.r 5 = a * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * b :=
      feasible_step5_nat (by decide : 6 ≤ 10) F
    have hsub : (a - b) * lo4 ≤ a * w4_hi :=
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
        (Nat.mul_le_mul_left _ (hlo4.trans (hhi4.trans hhi4_w4)))
    have hm1 : a * F.r 4 + F.l 4 * b ≤ a * w4_hi - (a - b) * lo4 := by
      suffices h : ((a * F.r 4 + F.l 4 * b : ℕ) : ℤ) ≤ ((a * w4_hi - (a - b) * lo4 : ℕ) : ℤ) from
        Int.ofNat_le.mp h
      have h1 : (a : ℤ) * ((F.l 4 : ℤ) + (F.r 4 : ℤ)) ≤ (a : ℤ) * (w4_hi : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hw4_le) (Nat.cast_nonneg _)
      have h2 : ((a : ℤ) - (b : ℤ)) * (lo4 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) * (F.l 4 : ℤ) :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlo4) (by omega)
      push_cast [Nat.cast_sub hsub, Nat.cast_sub hrl]; linarith
    have hm2 : F.l 2 * F.r 3 + F.l 3 * F.r 2 ≤ hi2 * r3_hi + hi3 * r2_hi :=
      Nat.add_le_add (Nat.mul_le_mul hhi2 hr3_le) (Nat.mul_le_mul hhi3 hr2_le)
    have hdef : w5_hi = a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi := rfl
    omega
  have hl3r3_le : F.l 3 * F.r 3 ≤ l3r3_hi :=
    prod_sub_le_maxQuadNat hlo3 hhi3 hw3_le
  have hl4r4_le : F.l 4 * F.r 4 ≤ l4r4_hi :=
    prod_sub_le_maxQuadNat hlo4 hhi4 hw4_le
  set dp8 : ℕ := max (a * b + F.r 2) (a * a + F.l 2)
  set dp7 : ℕ := max (dp8 * b + a * F.r 2 + F.r 3) (dp8 * a + a * F.l 2 + F.l 3)
  set dp6 : ℕ := max (dp7 * b + dp8 * F.r 2 + a * F.r 3 + F.r 4)
                     (dp7 * a + dp8 * F.l 2 + a * F.l 3 + F.l 4)
  have hdp8_hi : dp8 ≤ dp8_hi :=
    max_le_max (Nat.add_le_add_left hr2_le _) (Nat.add_le_add_left hhi2 _)
  have hdp7_hi : dp7 ≤ dp7_hi :=
    max_le_max
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right b hdp8_hi)
        (Nat.mul_le_mul_left a hr2_le)) hr3_le)
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right a hdp8_hi)
        (Nat.mul_le_mul_left a hhi2)) hhi3)
  have hdp6_hi : dp6 ≤ dp6_hi :=
    max_le_max
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right b hdp7_hi)
        (Nat.mul_le_mul hdp8_hi hr2_le)) (Nat.mul_le_mul_left a hr3_le)) hr4_le)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right a hdp7_hi)
        (Nat.mul_le_mul hdp8_hi hhi2)) (Nat.mul_le_mul_left a hhi3)) hhi4)
  have hr5_le : (F.r 5 : ℤ) ≤ (w5_hi : ℤ) - (F.l 5 : ℤ) := by omega
  have ht6 : ((dp6 * (a * F.r 5 + F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2 + F.l 5 * b) : ℕ) : ℤ) ≤
      (dp6_hi : ℤ) * ((a : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) + (hi2 : ℤ) * (r4_hi : ℤ) +
        (l3r3_hi : ℤ) + (hi4 : ℤ) * (r2_hi : ℤ) + (F.l 5 : ℤ) * (b : ℤ)) := by
    have hb6 : ((a * F.r 5 + F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2 + F.l 5 * b : ℕ) : ℤ) ≤
        (a : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) + (hi2 : ℤ) * (r4_hi : ℤ) +
          (l3r3_hi : ℤ) + (hi4 : ℤ) * (r2_hi : ℤ) + (F.l 5 : ℤ) * (b : ℤ) := by
      have hm := mul_le_mul_of_nonneg_left hr5_le (Nat.cast_nonneg a)
      have hmid : F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2 ≤
          hi2 * r4_hi + l3r3_hi + hi4 * r2_hi :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hhi2 hr4_le) hl3r3_le)
          (Nat.mul_le_mul hhi4 hr2_le)
      have hmidZ := Int.ofNat_le.mpr hmid
      push_cast at hmidZ ⊢; linarith
    rw [Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.mpr hdp6_hi) hb6 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht7 : ((dp7 * (F.l 2 * F.r 5 + F.l 3 * F.r 4 + F.l 4 * F.r 3 + F.l 5 * F.r 2) : ℕ) : ℤ) ≤
      (dp7_hi : ℤ) * ((hi2 : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) + (hi3 : ℤ) * (r4_hi : ℤ) +
        (hi4 : ℤ) * (r3_hi : ℤ) + (F.l 5 : ℤ) * (r2_hi : ℤ)) := by
    have hb7 : ((F.l 2 * F.r 5 + F.l 3 * F.r 4 + F.l 4 * F.r 3 + F.l 5 * F.r 2 : ℕ) : ℤ) ≤
        (hi2 : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) + (hi3 : ℤ) * (r4_hi : ℤ) +
          (hi4 : ℤ) * (r3_hi : ℤ) + (F.l 5 : ℤ) * (r2_hi : ℤ) := by
      have hm1 := mul_le_mul (Int.ofNat_le.mpr hhi2) hr5_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hm2 := Int.ofNat_le.mpr (Nat.add_le_add (Nat.mul_le_mul hhi3 hr4_le)
        (Nat.mul_le_mul hhi4 hr3_le))
      have hm3 := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hr2_le) (Nat.cast_nonneg (F.l 5))
      push_cast at hm2 ⊢; linarith
    rw [Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.mpr hdp7_hi) hb7 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht8 : ((dp8 * (F.l 3 * F.r 5 + F.l 4 * F.r 4 + F.l 5 * F.r 3) : ℕ) : ℤ) ≤
      (dp8_hi : ℤ) * ((hi3 : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) + (l4r4_hi : ℤ) +
        (F.l 5 : ℤ) * (r3_hi : ℤ)) := by
    have hb8 : ((F.l 3 * F.r 5 + F.l 4 * F.r 4 + F.l 5 * F.r 3 : ℕ) : ℤ) ≤
        (hi3 : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) + (l4r4_hi : ℤ) +
          (F.l 5 : ℤ) * (r3_hi : ℤ) := by
      have hm1 := mul_le_mul (Int.ofNat_le.mpr hhi3) hr5_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hm2 := Int.ofNat_le.mpr hl4r4_le
      have hm3 := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hr3_le) (Nat.cast_nonneg (F.l 5))
      push_cast; linarith
    rw [Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.mpr hdp8_hi) hb8 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht9 : ((a * (F.l 4 * F.r 5 + F.l 5 * F.r 4) : ℕ) : ℤ) ≤
      (a : ℤ) * ((hi4 : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) + (F.l 5 : ℤ) * (r4_hi : ℤ)) := by
    have hb9 : ((F.l 4 * F.r 5 + F.l 5 * F.r 4 : ℕ) : ℤ) ≤
        (hi4 : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) + (F.l 5 : ℤ) * (r4_hi : ℤ) := by
      have hm1 := mul_le_mul (Int.ofNat_le.mpr hhi4) hr5_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hm2 := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hr4_le) (Nat.cast_nonneg (F.l 5))
      push_cast; linarith
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hb9 (Nat.cast_nonneg _)
  have ht10 : ((F.l 5 * F.r 5 : ℕ) : ℤ) ≤ (F.l 5 : ℤ) * ((w5_hi : ℤ) - (F.l 5 : ℤ)) := by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hr5_le (Nat.cast_nonneg _)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add ht6 ht7) ht8) ht9) ht10
  have hsum' : ((dp6 * (a * F.r 5 + F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2 + F.l 5 * b) +
      dp7 * (F.l 2 * F.r 5 + F.l 3 * F.r 4 + F.l 4 * F.r 3 + F.l 5 * F.r 2) +
      dp8 * (F.l 3 * F.r 5 + F.l 4 * F.r 4 + F.l 5 * F.r 3) +
      a * (F.l 4 * F.r 5 + F.l 5 * F.r 4) + F.l 5 * F.r 5 : ℕ) : ℤ) ≤
      evalQuadInt (-(1 : ℤ))
        (((dp6_hi * b + dp7_hi * r2_hi + dp8_hi * r3_hi + a * r4_hi + w5_hi : ℕ) : ℤ) -
          ((dp6_hi * a + dp7_hi * hi2 + dp8_hi * hi3 + a * hi4 : ℕ) : ℤ))
        (((dp6_hi * (a * w5_hi + hi2 * r4_hi + l3r3_hi + hi4 * r2_hi) +
            dp7_hi * (hi2 * w5_hi + hi3 * r4_hi + hi4 * r3_hi) +
            dp8_hi * (hi3 * w5_hi + l4r4_hi) + a * (hi4 * w5_hi) : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
        (F.l 5 : ℤ) := by
    refine le_trans (by simpa only [Nat.cast_add] using hsum) (le_of_eq ?_)
    unfold evalQuadInt; push_cast; ring
  exact hsum'.trans (le_maxQuadNat (by decide) (Nat.cast_nonneg _) (Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans hw5_le)))

private def ubBox10ValB (a b lo2 hi2 lo3 hi3 lo4 hi4 : ℕ) : ℕ :=
  strictNat (a * b) fun w2 =>
  strictNat (w2 - hi2) fun r2_lo =>
  strictNat (w2 - lo2) fun r2_hi =>
  strictNat (a * w2 - (a - b) * hi2) fun w3_lo =>
  strictNat (a * w2 - (a - b) * lo2) fun w3_hi =>
  strictNat (w3_lo - hi3) fun r3_lo =>
  strictNat (w3_hi - lo3) fun r3_hi =>
  strictNat (a * w3_hi - (a - b) * lo3 + maxQuadNat 1 w2 0 0 0 lo2 hi2) fun w4_hi =>
  strictNat (((a * w3_lo + minNat (lo2 * (w2 - lo2)) (hi2 * (w2 - hi2))) - (a - b) * hi3) - hi4)
    fun r4_lo =>
  strictNat (w4_hi - lo4) fun r4_hi =>
  strictNat (maxQuadNat 1 w3_hi 0 0 0 lo3 hi3) fun l3r3_hi =>
  strictNat (a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi) fun w5_hi =>
  strictNat (maxNat (a * b + r2_lo) (a * a + lo2)) fun dp8_lo =>
  strictNat (maxNat (a * b + r2_hi) (a * a + hi2)) fun dp8_hi =>
  strictNat (maxNat (dp8_lo * b + a * r2_lo + r3_lo) (dp8_lo * a + a * lo2 + lo3)) fun dp7_lo =>
  strictNat (maxNat (dp8_hi * b + a * r2_hi + r3_hi) (dp8_hi * a + a * hi2 + hi3)) fun dp7_hi =>
  strictNat (maxNat (dp7_lo * b + dp8_lo * r2_lo + a * r3_lo + r4_lo)
    (dp7_lo * a + dp8_lo * lo2 + a * lo3 + lo4)) fun dp6_lo =>
  strictNat (maxNat (dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi)
    (dp7_hi * a + dp8_hi * hi2 + a * hi3 + hi4)) fun dp6_hi =>
  strictNat (a * (a * r4_hi + b * lo4 + lo2 * r3_hi + lo3 * r2_hi) +
    lo2 * r4_hi + l3r3_hi + lo4 * r2_hi) fun V_lo =>
  strictNat (dp6_hi * (a * r3_hi + r4_hi) + dp7_hi * w5_hi) fun rem2 =>
  strictNat (dp6_hi * (a * r2_hi) + dp7_hi * r4_hi + dp8_hi * w5_hi) fun rem3 =>
  strictNat (dp6_hi * r2_hi + dp7_hi * r3_hi + a * w5_hi) fun rem4 =>
  strictNat (maxNat (a * b + r2_hi) (a * a + lo2)) fun dp8_base =>
  strictNat (maxNat (dp8_base * b + a * r2_hi + r3_hi) (dp8_base * a + a * lo2 + lo3))
    fun dp7_base =>
  strictNat (dp7_base * a + dp8_base * lo2 + a * lo3 + lo4) fun UL_lo =>
  maxNat
    ((dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi) * V_lo +
      max1DTermNat 0 (a * a * a * (a - b)) V_lo dp6_lo rem2 0 (hi2 - lo2) +
      max1DTermNat 0 (a * a * (a - b)) V_lo dp6_lo rem3 0 (hi3 - lo3) +
      max1DTermNat 0 (a * (a - b)) V_lo dp6_lo rem4 0 (hi4 - lo4))
    (UL_lo * V_lo +
      max1DTermNat (2 * a * a + dp8_base + hi2) (a * a * a * (a - b)) V_lo UL_lo rem2 0 (hi2 - lo2) +
      max1DTermNat (2 * a) (a * a * (a - b)) V_lo UL_lo rem3 0 (hi3 - lo3) +
      max1DTermNat 1 (a * (a - b)) V_lo UL_lo rem4 0 (hi4 - lo4)) +
  (dp7_hi * (lo2 * w5_hi + lo3 * r4_hi + lo4 * r3_hi) +
    dp8_hi * (lo3 * w5_hi + maxQuadNat 1 w4_hi 0 0 0 lo4 hi4) + a * (lo4 * w5_hi)) +
  maxQuadNat 1 (dp7_hi * r2_hi + dp8_hi * r3_hi + a * r4_hi + w5_hi)
    (dp6_lo * (a - b) + dp7_lo * lo2 + dp8_lo * lo3 + a * lo4) 0 0 0 w5_hi

private lemma concave_min_prod {w lo hi x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) (hw : hi ≤ w) :
    min (lo * (w - lo)) (hi * (w - hi)) ≤ x * (w - x) := by
  suffices h : ((min (lo * (w - lo)) (hi * (w - hi)) : ℕ) : ℤ) ≤ ((x * (w - x) : ℕ) : ℤ) from
    Int.ofNat_le.mp h
  rw [Nat.cast_min]
  have h1 : lo ≤ w := le_trans (le_trans hlo hhi) hw
  have h2 : x ≤ w := le_trans hhi hw
  push_cast [Nat.cast_sub h1, Nat.cast_sub hw, Nat.cast_sub h2]
  by_cases hcmp : (x : ℤ) + (lo : ℤ) ≤ (w : ℤ)
  · refine le_trans (min_le_left _ _) ?_
    have : (0 : ℤ) ≤ ((x : ℤ) - (lo : ℤ)) * ((w : ℤ) - (x : ℤ) - (lo : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  · refine le_trans (min_le_right _ _) ?_
    have : (0 : ℤ) ≤ ((hi : ℤ) - (x : ℤ)) * ((x : ℤ) + (hi : ℤ) - (w : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith

private lemma ubBox10ValB_branch_le
    {a b lo2 hi2 lo3 hi3 lo4 hi4 l2 r2 l3 r3 l4 r4 : ℕ}
    {r2_hi r3_hi r4_hi : ℕ}
    {dp8_hi dp7_hi dp6_lo V_lo rem2 rem3 rem4 dp8_base dp7_base UL_lo : ℕ}
    {dp8 dp7 dp6 t2 t3 t4 : ℕ}
    (hab_nn : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ))
    (hhi2 : l2 ≤ hi2)
    (ht2_d : t2 ≤ hi2 - lo2) (ht3_d : t3 ≤ hi3 - lo3) (ht4_d : t4 ≤ hi4 - lo4)
    (hl2_eq : l2 = lo2 + t2) (hl3_eq : l3 = lo3 + t3) (hl4_eq : l4 = lo4 + t4)
    (hr2_hi : r2 ≤ r2_hi) (hr3_hi : r3 ≤ r3_hi) (hr4_hi : r4 ≤ r4_hi)
    (hdp8_hi : dp8 ≤ dp8_hi) (hdp7_hi : dp7 ≤ dp7_hi) (hdp6_lo : dp6_lo ≤ dp6)
    (hr2_aff : (r2 : ℤ) = (r2_hi : ℤ) - (t2 : ℤ))
    (_hr3_aff : (r3 : ℤ) = (r3_hi : ℤ) - ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) - (t3 : ℤ))
    (hdp8_aff : dp8 ≤ dp8_base + t2)
    (hbase1 : dp8_base * b + a * r2_hi + r3_hi ≤ dp7_base)
    (hbase2 : dp8_base * a + a * lo2 + lo3 ≤ dp7_base)
    (hUL_def : UL_lo = dp7_base * a + dp8_base * lo2 + a * lo3 + lo4)
    (hdp6_def : dp6 = max (dp7 * b + dp8 * r2 + a * r3 + r4)
                          (dp7 * a + dp8 * l2 + a * l3 + l4))
    (hdp7_def : dp7 = max (dp8 * b + a * r2 + r3) (dp8 * a + a * l2 + l3))
    (v2 v3 v4 : ℕ)
    (hP1 : (0 : ℤ) ≤ (V_lo : ℤ) - ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) +
      (v4 : ℤ) * (t4 : ℤ))) :
    (dp6 : ℤ) * ((V_lo : ℤ) - ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) +
      (v4 : ℤ) * (t4 : ℤ))) +
    ((rem2 : ℤ) * (t2 : ℤ) + (rem3 : ℤ) * (t3 : ℤ) + (rem4 : ℤ) * (t4 : ℤ)) ≤
    ((max ((dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi) * V_lo +
        max1DTermNat 0 v2 V_lo dp6_lo rem2 0 (hi2 - lo2) +
        max1DTermNat 0 v3 V_lo dp6_lo rem3 0 (hi3 - lo3) +
        max1DTermNat 0 v4 V_lo dp6_lo rem4 0 (hi4 - lo4))
      (UL_lo * V_lo +
        max1DTermNat (2 * a * a + dp8_base + hi2) v2 V_lo UL_lo rem2 0 (hi2 - lo2) +
        max1DTermNat (2 * a) v3 V_lo UL_lo rem3 0 (hi3 - lo3) +
        max1DTermNat 1 v4 V_lo UL_lo rem4 0 (hi4 - lo4)) : ℕ) : ℤ) := by
  rw [Nat.cast_max]
  rcases max_choice (dp7 * b + dp8 * r2 + a * r3 + r4)
      (dp7 * a + dp8 * l2 + a * l3 + l4) with hbr | hbr
  · refine le_trans ?_ (le_max_left _ _)
    have hUR : dp6 ≤ dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi := by
      rw [hdp6_def, hbr]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right b hdp7_hi)
        (Nat.mul_le_mul hdp8_hi hr2_hi)) (Nat.mul_le_mul_left a hr3_hi)) hr4_hi
    have hlin : (dp6 : ℤ) * ((V_lo : ℤ) - ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) +
          (v4 : ℤ) * (t4 : ℤ))) ≤
        ((dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi : ℕ) : ℤ) * (V_lo : ℤ) -
          (dp6_lo : ℤ) * ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) + (v4 : ℤ) * (t4 : ℤ)) := by
      have hUR_Z := Int.ofNat_le.mpr hUR
      have hlo_Z := Int.ofNat_le.mpr hdp6_lo
      have h1 : (0 : ℤ) ≤ (((dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi : ℕ) : ℤ) - (dp6 : ℤ)) *
          (V_lo : ℤ) := mul_nonneg (Int.sub_nonneg_of_le hUR_Z) (Nat.cast_nonneg _)
      have h2 : (0 : ℤ) ≤ ((dp6 : ℤ) - (dp6_lo : ℤ)) *
          ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) + (v4 : ℤ) * (t4 : ℤ)) :=
        mul_nonneg (Int.sub_nonneg_of_le hlo_Z) (by positivity)
      have hid1 : (((dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi : ℕ) : ℤ) - (dp6 : ℤ)) *
            (V_lo : ℤ) +
          ((dp6 : ℤ) - (dp6_lo : ℤ)) *
            ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) + (v4 : ℤ) * (t4 : ℤ)) =
          (((dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi : ℕ) : ℤ) * (V_lo : ℤ) -
            (dp6_lo : ℤ) * ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) + (v4 : ℤ) * (t4 : ℤ))) -
          (dp6 : ℤ) * ((V_lo : ℤ) - ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) +
            (v4 : ℤ) * (t4 : ℤ))) := by ring
      linarith
    have q2 := le_max1DTermNat (u := 0) (v := v2) (V_lo := V_lo) (U_lo := dp6_lo)
      (r_p := rem2) (r_n := 0) ht2_d
    have q3 := le_max1DTermNat (u := 0) (v := v3) (V_lo := V_lo) (U_lo := dp6_lo)
      (r_p := rem3) (r_n := 0) ht3_d
    have q4 := le_max1DTermNat (u := 0) (v := v4) (V_lo := V_lo) (U_lo := dp6_lo)
      (r_p := rem4) (r_n := 0) ht4_d
    push_cast at q2 q3 q4 hlin ⊢
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hdp7_aff : dp7 ≤ dp7_base + 2 * a * t2 + t3 := by
      rw [hdp7_def]
      refine max_le ?_ ?_
      · suffices h : ((dp8 * b + a * r2 + r3 : ℕ) : ℤ) ≤ ((dp7_base : ℕ) : ℤ) from
          (Int.ofNat_le.mp h).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        have hm1 : (dp8 : ℤ) * (b : ℤ) ≤ (dp8_base : ℤ) * (b : ℤ) + (t2 : ℤ) * (b : ℤ) := by
          have := mul_le_mul_of_nonneg_right (by exact_mod_cast hdp8_aff :
            (dp8 : ℤ) ≤ (dp8_base : ℤ) + (t2 : ℤ)) (Nat.cast_nonneg b)
          linarith
        have hm2 : (a : ℤ) * (r2 : ℤ) = (a : ℤ) * (r2_hi : ℤ) - (a : ℤ) * (t2 : ℤ) := by
          rw [hr2_aff]; ring
        have hbase1Z := Int.ofNat_le.mpr hbase1
        have hnn_ab : (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) :=
          mul_nonneg hab_nn (Nat.cast_nonneg _)
        have hexp_ab : ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) = (a : ℤ) * (t2 : ℤ) - (t2 : ℤ) * (b : ℤ) := by ring
        push_cast at hbase1Z ⊢
        linarith
      · calc dp8 * a + a * l2 + l3
          ≤ (dp8_base + t2) * a + a * (lo2 + t2) + (lo3 + t3) := by
              rw [← hl2_eq, ← hl3_eq]
              exact Nat.add_le_add_right
                (Nat.add_le_add_right (Nat.mul_le_mul_right a hdp8_aff) _) _
          _ = (dp8_base * a + a * lo2 + lo3) + 2 * a * t2 + t3 := by ring
          _ ≤ dp7_base + 2 * a * t2 + t3 :=
              Nat.add_le_add_right (Nat.add_le_add_right hbase2 _) _
    have hUL : dp6 ≤ UL_lo + (2 * a * a + dp8_base + hi2) * t2 + (2 * a) * t3 + 1 * t4 := by
      rw [hdp6_def, hbr]
      have m1 : dp7 * a ≤ (dp7_base + 2 * a * t2 + t3) * a := Nat.mul_le_mul_right a hdp7_aff
      have m2 : dp8 * l2 ≤ dp8_base * lo2 + (dp8_base + hi2) * t2 := by
        calc dp8 * l2 ≤ (dp8_base + t2) * l2 := Nat.mul_le_mul_right _ hdp8_aff
          _ = dp8_base * l2 + t2 * l2 := Nat.add_mul _ _ _
          _ ≤ dp8_base * (lo2 + t2) + t2 * hi2 := by
              rw [← hl2_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left t2 hhi2) _
          _ = dp8_base * lo2 + (dp8_base + hi2) * t2 := by ring
      calc dp7 * a + dp8 * l2 + a * l3 + l4
        ≤ (dp7_base + 2 * a * t2 + t3) * a + (dp8_base * lo2 + (dp8_base + hi2) * t2) +
            a * (lo3 + t3) + (lo4 + t4) := by
              rw [← hl3_eq, ← hl4_eq]
              exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add m1 m2) _) _
        _ = UL_lo + (2 * a * a + dp8_base + hi2) * t2 + (2 * a) * t3 + 1 * t4 := by
              rw [hUL_def]; ring
    set u2 : ℕ := 2 * a * a + dp8_base + hi2
    set u3 : ℕ := 2 * a
    have hUL' : dp6 ≤ UL_lo + u2 * t2 + u3 * t3 + 1 * t4 := hUL
    have hUL_Z : (dp6 : ℤ) ≤ (UL_lo : ℤ) + (u2 : ℤ) * (t2 : ℤ) +
        (u3 : ℤ) * (t3 : ℤ) + (1 : ℤ) * (t4 : ℤ) := by
      have h := Int.ofNat_le.mpr hUL'
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h
      exact h
    have hprod := mul_le_mul_of_nonneg_right hUL_Z hP1
    have hcross : (0 : ℤ) ≤ ((u2 : ℤ) * (v3 : ℤ) + (u3 : ℤ) * (v2 : ℤ)) * ((t2 : ℤ) * (t3 : ℤ)) +
        ((u2 : ℤ) * (v4 : ℤ) + (1 : ℤ) * (v2 : ℤ)) * ((t2 : ℤ) * (t4 : ℤ)) +
        ((u3 : ℤ) * (v4 : ℤ) + (1 : ℤ) * (v3 : ℤ)) * ((t3 : ℤ) * (t4 : ℤ)) := by positivity
    have hexp : ((UL_lo : ℤ) + (u2 : ℤ) * (t2 : ℤ) + (u3 : ℤ) * (t3 : ℤ) + (1 : ℤ) * (t4 : ℤ)) *
        ((V_lo : ℤ) - ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) + (v4 : ℤ) * (t4 : ℤ))) +
        ((rem2 : ℤ) * (t2 : ℤ) + (rem3 : ℤ) * (t3 : ℤ) + (rem4 : ℤ) * (t4 : ℤ)) =
        (UL_lo : ℤ) * (V_lo : ℤ) +
        ((((V_lo * u2 + rem2 : ℕ) : ℤ) - ((UL_lo * v2 + 0 : ℕ) : ℤ)) * (t2 : ℤ) -
          (u2 : ℤ) * (v2 : ℤ) * (t2 : ℤ) * (t2 : ℤ)) +
        ((((V_lo * u3 + rem3 : ℕ) : ℤ) - ((UL_lo * v3 + 0 : ℕ) : ℤ)) * (t3 : ℤ) -
          (u3 : ℤ) * (v3 : ℤ) * (t3 : ℤ) * (t3 : ℤ)) +
        ((((V_lo * 1 + rem4 : ℕ) : ℤ) - ((UL_lo * v4 + 0 : ℕ) : ℤ)) * (t4 : ℤ) -
          (1 : ℤ) * (v4 : ℤ) * (t4 : ℤ) * (t4 : ℤ)) -
        (((u2 : ℤ) * (v3 : ℤ) + (u3 : ℤ) * (v2 : ℤ)) * ((t2 : ℤ) * (t3 : ℤ)) +
          ((u2 : ℤ) * (v4 : ℤ) + (1 : ℤ) * (v2 : ℤ)) * ((t2 : ℤ) * (t4 : ℤ)) +
          ((u3 : ℤ) * (v4 : ℤ) + (1 : ℤ) * (v3 : ℤ)) * ((t3 : ℤ) * (t4 : ℤ))) := by
      push_cast; ring
    have q2 := le_max1DTermNat (u := u2) (v := v2) (V_lo := V_lo) (U_lo := UL_lo)
      (r_p := rem2) (r_n := 0) ht2_d
    have q3 := le_max1DTermNat (u := u3) (v := v3) (V_lo := V_lo) (U_lo := UL_lo)
      (r_p := rem3) (r_n := 0) ht3_d
    have q4 := le_max1DTermNat (u := 1) (v := v4) (V_lo := V_lo) (U_lo := UL_lo)
      (r_p := rem4) (r_n := 0) ht4_d
    rw [Nat.cast_one] at q4
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    linarith

private lemma ubBox10ValB_core_le
    {a b lo2 hi2 lo3 hi3 lo4 hi4 l2 r2 l3 r3 l4 r4 l5 r5 : ℕ}
    {r2_hi w3_hi r3_hi l2r2_hi r4_hi l3r3_hi l4r4_hi w5_hi : ℕ}
    {dp8_lo dp8_hi dp7_lo dp7_hi dp6_lo dp6_hi V_lo rem2 rem3 rem4 dp8_base dp7_base UL_lo : ℕ}
    {dp8 dp7 dp6 t2 t3 t4 w5 : ℕ}
    (hrl : b ≤ a) (hab_nn : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ))
    (hlo2 : lo2 ≤ l2) (hhi2 : l2 ≤ hi2)
    (hlo3 : lo3 ≤ l3)
    (hlo4 : lo4 ≤ l4)
    (ht2_d : t2 ≤ hi2 - lo2) (ht3_d : t3 ≤ hi3 - lo3) (ht4_d : t4 ≤ hi4 - lo4)
    (hl2_eq : l2 = lo2 + t2) (hl3_eq : l3 = lo3 + t3) (hl4_eq : l4 = lo4 + t4)
    (hr2_hi : r2 ≤ r2_hi) (hr3_hi : r3 ≤ r3_hi) (hr4_hi : r4 ≤ r4_hi)
    (hw5_le : w5 ≤ w5_hi) (hl5_w5 : l5 ≤ w5_hi)
    (hl2r2_le : l2 * r2 ≤ l2r2_hi) (hl3r3_le : l3 * r3 ≤ l3r3_hi) (hl4r4_le : l4 * r4 ≤ l4r4_hi)
    (hdp8_lo : dp8_lo ≤ dp8) (hdp8_hi : dp8 ≤ dp8_hi)
    (hdp7_lo : dp7_lo ≤ dp7) (hdp7_hi : dp7 ≤ dp7_hi)
    (hdp6_lo : dp6_lo ≤ dp6) (hdp6_hi : dp6 ≤ dp6_hi)
    (hw3_Z : (l3 : ℤ) + (r3 : ℤ) = (a : ℤ) * ((a * b : ℕ) : ℤ) - ((a : ℤ) - (b : ℤ)) * (l2 : ℤ))
    (hw3_hi_Z : (w3_hi : ℤ) = (a : ℤ) * ((a * b : ℕ) : ℤ) - ((a : ℤ) - (b : ℤ)) * (lo2 : ℤ))
    (hr3_hi_Z : (r3_hi : ℤ) = (w3_hi : ℤ) - (lo3 : ℤ))
    (hr4_hi_Z : (r4_hi : ℤ) = (a : ℤ) * (r3_hi : ℤ) + (b : ℤ) * (lo3 : ℤ) +
      (l2r2_hi : ℤ) - (lo4 : ℤ))
    (h4N : l4 + r4 = a * r3 + l2 * r2 + l3 * b)
    (hw5_def : w5 = a * r4 + l2 * r3 + l3 * r2 + l4 * b)
    (hr2_aff : (r2 : ℤ) = (r2_hi : ℤ) - (t2 : ℤ))
    (hr5Z : (r5 : ℤ) = (w5 : ℤ) - (l5 : ℤ))
    (hV_split : (V_lo : ℤ) = ((a * a * r4_hi + a * b * lo4 + l3r3_hi : ℕ) : ℤ) +
      ((lo2 * (a * r3_hi + r4_hi) + lo3 * (a * r2_hi) + lo4 * r2_hi : ℕ) : ℤ))
    (hrem_eq :
      (dp6_hi : ℤ) * (((a * r3_hi + r4_hi : ℕ) : ℤ) * (t2 : ℤ) +
        ((a * r2_hi : ℕ) : ℤ) * (t3 : ℤ) + (r2_hi : ℤ) * (t4 : ℤ)) +
      (((dp7_hi * w5_hi : ℕ) : ℤ) * (t2 : ℤ) +
        ((dp7_hi * r4_hi + dp8_hi * w5_hi : ℕ) : ℤ) * (t3 : ℤ) +
        ((dp7_hi * r3_hi + a * w5_hi : ℕ) : ℤ) * (t4 : ℤ)) =
      (rem2 : ℤ) * (t2 : ℤ) + (rem3 : ℤ) * (t3 : ℤ) + (rem4 : ℤ) * (t4 : ℤ))
    (hdp8_aff : dp8 ≤ dp8_base + t2)
    (hbase1 : dp8_base * b + a * r2_hi + r3_hi ≤ dp7_base)
    (hbase2 : dp8_base * a + a * lo2 + lo3 ≤ dp7_base)
    (hUL_def : UL_lo = dp7_base * a + dp8_base * lo2 + a * lo3 + lo4)
    (hdp6_def : dp6 = max (dp7 * b + dp8 * r2 + a * r3 + r4)
                          (dp7 * a + dp8 * l2 + a * l3 + l4))
    (hdp7_def : dp7 = max (dp8 * b + a * r2 + r3) (dp8 * a + a * l2 + l3)) :
    ((dp6 * (a * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * b) +
      dp7 * (l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2) +
      dp8 * (l3 * r5 + l4 * r4 + l5 * r3) +
      a * (l4 * r5 + l5 * r4) + l5 * r5 : ℕ) : ℤ) ≤
    ((max
        ((dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi) * V_lo +
          max1DTermNat 0 (a * a * a * (a - b)) V_lo dp6_lo rem2 0 (hi2 - lo2) +
          max1DTermNat 0 (a * a * (a - b)) V_lo dp6_lo rem3 0 (hi3 - lo3) +
          max1DTermNat 0 (a * (a - b)) V_lo dp6_lo rem4 0 (hi4 - lo4))
        (UL_lo * V_lo +
          max1DTermNat (2 * a * a + dp8_base + hi2) (a * a * a * (a - b)) V_lo UL_lo rem2 0 (hi2 - lo2) +
          max1DTermNat (2 * a) (a * a * (a - b)) V_lo UL_lo rem3 0 (hi3 - lo3) +
          max1DTermNat 1 (a * (a - b)) V_lo UL_lo rem4 0 (hi4 - lo4)) +
      (dp7_hi * (lo2 * w5_hi + lo3 * r4_hi + lo4 * r3_hi) +
        dp8_hi * (lo3 * w5_hi + l4r4_hi) + a * (lo4 * w5_hi)) +
      maxQuadNat 1 (dp7_hi * r2_hi + dp8_hi * r3_hi + a * r4_hi + w5_hi)
        (dp6_lo * (a - b) + dp7_lo * lo2 + dp8_lo * lo3 + a * lo4) 0 0 0 w5_hi : ℕ) : ℤ) := by
  -- 1. Split off `l_5`-dependent part and bound by `l5_exc`:
  have hl5_exc :
      (-(dp6 : ℤ) * ((a : ℤ) - (b : ℤ)) + (dp7 : ℤ) * ((r2 : ℤ) - (l2 : ℤ)) +
        (dp8 : ℤ) * ((r3 : ℤ) - (l3 : ℤ)) + (a : ℤ) * ((r4 : ℤ) - (l4 : ℤ)) +
        (w5 : ℤ)) * (l5 : ℤ) - (l5 : ℤ) * (l5 : ℤ) ≤
      (maxQuadNat 1 (dp7_hi * r2_hi + dp8_hi * r3_hi + a * r4_hi + w5_hi)
        (dp6_lo * (a - b) + dp7_lo * lo2 + dp8_lo * lo3 + a * lo4) 0 0 0 w5_hi : ℤ) := by
    have hcoef :
        -(dp6 : ℤ) * ((a : ℤ) - (b : ℤ)) + (dp7 : ℤ) * ((r2 : ℤ) - (l2 : ℤ)) +
          (dp8 : ℤ) * ((r3 : ℤ) - (l3 : ℤ)) + (a : ℤ) * ((r4 : ℤ) - (l4 : ℤ)) +
          (w5 : ℤ) ≤
        ((dp7_hi * r2_hi + dp8_hi * r3_hi + a * r4_hi + w5_hi : ℕ) : ℤ) -
          ((dp6_lo * (a - b) + dp7_lo * lo2 + dp8_lo * lo3 + a * lo4 : ℕ) : ℤ) := by
      have m1 : (dp6_lo : ℤ) * ((a : ℤ) - (b : ℤ)) ≤ (dp6 : ℤ) * ((a : ℤ) - (b : ℤ)) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hdp6_lo) hab_nn
      have m2 := Int.ofNat_le.mpr (Nat.mul_le_mul hdp7_hi hr2_hi)
      have m3 := Int.ofNat_le.mpr (Nat.mul_le_mul hdp7_lo hlo2)
      have m4 := Int.ofNat_le.mpr (Nat.mul_le_mul hdp8_hi hr3_hi)
      have m5 := Int.ofNat_le.mpr (Nat.mul_le_mul hdp8_lo hlo3)
      have m6 := Int.ofNat_le.mpr (Nat.mul_le_mul_left a hr4_hi)
      have m7 := Int.ofNat_le.mpr (Nat.mul_le_mul_left a hlo4)
      have m8 := Int.ofNat_le.mpr hw5_le
      push_cast [Nat.cast_sub hrl] at m2 m3 m4 m5 m6 m7 ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (l5))
    refine le_trans (sub_le_sub_right hmul _) ?_
    refine le_trans (le_of_eq ?_)
      (le_maxQuadNat (by decide) (Nat.cast_nonneg _) (Int.ofNat_le.mpr hl5_w5))
    unfold evalQuadInt; push_cast; ring
  -- 2. Bound `k = 7, 8, 9` terms at `l_5 = 0`:
  set rest_lo : ℕ := dp7_hi * (lo2 * w5_hi + lo3 * r4_hi + lo4 * r3_hi) +
    dp8_hi * (lo3 * w5_hi + l4r4_hi) + a * (lo4 * w5_hi)
  have hrest0 :
      dp7 * (l2 * w5 + l3 * r4 + l4 * r3) +
      dp8 * (l3 * w5 + l4 * r4) +
      a * (l4 * w5) ≤
      rest_lo + (dp7_hi * w5_hi) * t2 + (dp7_hi * r4_hi + dp8_hi * w5_hi) * t3 +
        (dp7_hi * r3_hi + a * w5_hi) * t4 := by
    have p1 : dp7 * (l2 * w5 + l3 * r4 + l4 * r3) ≤
        dp7_hi * ((lo2 + t2) * w5_hi + (lo3 + t3) * r4_hi + (lo4 + t4) * r3_hi) := by
      rw [← hl2_eq, ← hl3_eq, ← hl4_eq]
      exact Nat.mul_le_mul hdp7_hi (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ hw5_le) (Nat.mul_le_mul_left _ hr4_hi))
        (Nat.mul_le_mul_left _ hr3_hi))
    have p2 : dp8 * (l3 * w5 + l4 * r4) ≤
        dp8_hi * ((lo3 + t3) * w5_hi + l4r4_hi) := by
      rw [← hl3_eq]
      exact Nat.mul_le_mul hdp8_hi
        (Nat.add_le_add (Nat.mul_le_mul_left _ hw5_le) hl4r4_le)
    have p3 : a * (l4 * w5) ≤ a * ((lo4 + t4) * w5_hi) := by
      rw [← hl4_eq]
      exact Nat.mul_le_mul_left a (Nat.mul_le_mul_left _ hw5_le)
    refine (Nat.add_le_add (Nat.add_le_add p1 p2) p3).trans (le_of_eq ?_)
    dsimp only [rest_lo]; ring
  -- 3. Bound `k = 6` term at `l_5 = 0`:
  set v2 : ℕ := a * a * a * (a - b)
  set v3 : ℕ := a * a * (a - b)
  set v4 : ℕ := a * (a - b)
  have hr3_aff : (r3 : ℤ) =
      (r3_hi : ℤ) - ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) - (t3 : ℤ) := by
    have ht2Z : (l2 : ℤ) = (lo2 : ℤ) + (t2 : ℤ) := by exact_mod_cast hl2_eq
    have ht3Z : (l3 : ℤ) = (lo3 : ℤ) + (t3 : ℤ) := by exact_mod_cast hl3_eq
    have hexp2 : ((a : ℤ) - (b : ℤ)) * (l2 : ℤ) =
        ((a : ℤ) - (b : ℤ)) * (lo2 : ℤ) + ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) := by
      rw [ht2Z]; ring
    linarith
  have hr4_aff : (r4 : ℤ) ≤
      (r4_hi : ℤ) - (a : ℤ) * ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) -
        ((a : ℤ) - (b : ℤ)) * (t3 : ℤ) - (t4 : ℤ) := by
    have h4Z : (l4 : ℤ) + (r4 : ℤ) =
        (a : ℤ) * (r3 : ℤ) + (l2 : ℤ) * (r2 : ℤ) + (l3 : ℤ) * (b : ℤ) := by
      exact_mod_cast h4N
    have hm1 : (a : ℤ) * (r3 : ℤ) =
        (a : ℤ) * (r3_hi : ℤ) - (a : ℤ) * ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) -
          (a : ℤ) * (t3 : ℤ) := by
      rw [hr3_aff]; ring
    have hm2 : (l2 : ℤ) * (r2 : ℤ) ≤ (l2r2_hi : ℤ) := by exact_mod_cast hl2r2_le
    have ht3Z : (l3 : ℤ) * (b : ℤ) = (b : ℤ) * (lo3 : ℤ) + (b : ℤ) * (t3 : ℤ) := by
      have : (l3 : ℤ) = (lo3 : ℤ) + (t3 : ℤ) := by exact_mod_cast hl3_eq
      rw [this]; ring
    have ht4Z : (l4 : ℤ) = (lo4 : ℤ) + (t4 : ℤ) := by exact_mod_cast hl4_eq
    linarith
  have hcore : ((a * a * r4 + a * b * l4 + l3 * r3 : ℕ) : ℤ) ≤
      ((a * a * r4_hi + a * b * lo4 + l3r3_hi : ℕ) : ℤ) -
        ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) + (v4 : ℤ) * (t4 : ℤ)) := by
    have hm : (a : ℤ) * (a : ℤ) * (r4 : ℤ) ≤
        (a : ℤ) * (a : ℤ) * (r4_hi : ℤ) -
          (a : ℤ) * (a : ℤ) * (a : ℤ) * ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) -
          (a : ℤ) * (a : ℤ) * ((a : ℤ) - (b : ℤ)) * (t3 : ℤ) -
          (a : ℤ) * (a : ℤ) * (t4 : ℤ) := by
      have h0 := mul_le_mul_of_nonneg_left hr4_aff (by positivity : (0 : ℤ) ≤ (a : ℤ) * (a : ℤ))
      have heq : (a : ℤ) * (a : ℤ) *
          ((r4_hi : ℤ) - (a : ℤ) * ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) -
            ((a : ℤ) - (b : ℤ)) * (t3 : ℤ) - (t4 : ℤ)) =
          (a : ℤ) * (a : ℤ) * (r4_hi : ℤ) -
            (a : ℤ) * (a : ℤ) * (a : ℤ) * ((a : ℤ) - (b : ℤ)) * (t2 : ℤ) -
            (a : ℤ) * (a : ℤ) * ((a : ℤ) - (b : ℤ)) * (t3 : ℤ) -
            (a : ℤ) * (a : ℤ) * (t4 : ℤ) := by ring
      linarith
    have hm3 : (l3 : ℤ) * (r3 : ℤ) ≤ (l3r3_hi : ℤ) := by exact_mod_cast hl3r3_le
    have ht4Z : (a : ℤ) * (b : ℤ) * (l4 : ℤ) =
        (a : ℤ) * (b : ℤ) * (lo4 : ℤ) + (a : ℤ) * (b : ℤ) * (t4 : ℤ) := by
      have : (l4 : ℤ) = (lo4 : ℤ) + (t4 : ℤ) := by exact_mod_cast hl4_eq
      rw [this]; ring
    have hv2 : (v2 : ℤ) = (a : ℤ) * (a : ℤ) * (a : ℤ) * ((a : ℤ) - (b : ℤ)) := by
      dsimp only [v2]; push_cast [Nat.cast_sub hrl]; ring
    have hv3 : (v3 : ℤ) = (a : ℤ) * (a : ℤ) * ((a : ℤ) - (b : ℤ)) := by
      dsimp only [v3]; push_cast [Nat.cast_sub hrl]; ring
    have hv4 : (v4 : ℤ) = (a : ℤ) * ((a : ℤ) - (b : ℤ)) := by
      dsimp only [v4]; push_cast [Nat.cast_sub hrl]; ring
    rw [hv2, hv3, hv4]; push_cast; linarith
  have hP1 : (0 : ℤ) ≤ (V_lo : ℤ) - ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) +
      (v4 : ℤ) * (t4 : ℤ)) := by
    have hnn : (0 : ℤ) ≤ ((a * a * r4 + a * b * l4 + l3 * r3 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℤ) ≤ ((lo2 * (a * r3_hi + r4_hi) + lo3 * (a * r2_hi) + lo4 * r2_hi : ℕ) : ℤ) :=
      Nat.cast_nonneg _
    linarith
  have hB6_split : ((a * w5 + l2 * r4 + l3 * r3 + l4 * r2 : ℕ) : ℤ) ≤
      ((V_lo : ℤ) - ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) + (v4 : ℤ) * (t4 : ℤ))) +
        (((a * r3_hi + r4_hi : ℕ) : ℤ) * (t2 : ℤ) + ((a * r2_hi : ℕ) : ℤ) * (t3 : ℤ) +
          (r2_hi : ℤ) * (t4 : ℤ)) := by
    have hrem : l2 * (a * r3 + r4) + l3 * (a * r2) + l4 * r2 ≤
        (lo2 * (a * r3_hi + r4_hi) + lo3 * (a * r2_hi) + lo4 * r2_hi) +
          ((a * r3_hi + r4_hi) * t2 + (a * r2_hi) * t3 + r2_hi * t4) := by
      have m1 : l2 * (a * r3 + r4) ≤ (lo2 + t2) * (a * r3_hi + r4_hi) := by
        rw [← hl2_eq]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left a hr3_hi) hr4_hi)
      have m2 : l3 * (a * r2) ≤ (lo3 + t3) * (a * r2_hi) := by
        rw [← hl3_eq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left a hr2_hi)
      have m3 : l4 * r2 ≤ (lo4 + t4) * r2_hi := by
        rw [← hl4_eq]; exact Nat.mul_le_mul_left _ hr2_hi
      refine (Nat.add_le_add (Nat.add_le_add m1 m2) m3).trans (le_of_eq (by ring))
    have hid : a * w5 + l2 * r4 + l3 * r3 + l4 * r2 =
        (a * a * r4 + a * b * l4 + l3 * r3) +
          (l2 * (a * r3 + r4) + l3 * (a * r2) + l4 * r2) := by
      rw [hw5_def]; ring
    have hremZ := Int.ofNat_le.mpr hrem
    have hcore' := hcore
    have hV' := hV_split
    rw [hid, Nat.cast_add]
    push_cast at hcore' hV' hremZ ⊢; linarith
  have hterm6_0 : ((dp6 * (a * w5 + l2 * r4 + l3 * r3 + l4 * r2) : ℕ) : ℤ) ≤
      (dp6 : ℤ) * ((V_lo : ℤ) - ((v2 : ℤ) * (t2 : ℤ) + (v3 : ℤ) * (t3 : ℤ) + (v4 : ℤ) * (t4 : ℤ))) +
        (dp6_hi : ℤ) * (((a * r3_hi + r4_hi : ℕ) : ℤ) * (t2 : ℤ) + ((a * r2_hi : ℕ) : ℤ) * (t3 : ℤ) +
          (r2_hi : ℤ) * (t4 : ℤ)) := by
    rw [Nat.cast_mul]
    have hm1 := mul_le_mul_of_nonneg_left hB6_split (Nat.cast_nonneg dp6)
    have hm2 : (dp6 : ℤ) * (((a * r3_hi + r4_hi : ℕ) : ℤ) * (t2 : ℤ) +
          ((a * r2_hi : ℕ) : ℤ) * (t3 : ℤ) + (r2_hi : ℤ) * (t4 : ℤ)) ≤
        (dp6_hi : ℤ) * (((a * r3_hi + r4_hi : ℕ) : ℤ) * (t2 : ℤ) +
          ((a * r2_hi : ℕ) : ℤ) * (t3 : ℤ) + (r2_hi : ℤ) * (t4 : ℤ)) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hdp6_hi) (by positivity)
    linarith
  have hmain := ubBox10ValB_branch_le (rem2 := rem2) (rem3 := rem3) (rem4 := rem4) hab_nn hhi2 ht2_d ht3_d ht4_d hl2_eq hl3_eq hl4_eq
    hr2_hi hr3_hi hr4_hi hdp8_hi hdp7_hi hdp6_lo hr2_aff hr3_aff hdp8_aff hbase1 hbase2
    hUL_def hdp6_def hdp7_def v2 v3 v4 hP1
  -- Combine all 3 pieces!
  have hid_dp : ((dp6 * (a * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * b) +
      dp7 * (l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2) +
      dp8 * (l3 * r5 + l4 * r4 + l5 * r3) +
      a * (l4 * r5 + l5 * r4) + l5 * r5 : ℕ) : ℤ) =
      ((dp6 * (a * w5 + l2 * r4 + l3 * r3 + l4 * r2) : ℕ) : ℤ) +
      ((dp7 * (l2 * w5 + l3 * r4 + l4 * r3) +
        dp8 * (l3 * w5 + l4 * r4) + a * (l4 * w5) : ℕ) : ℤ) +
      ((-(dp6 : ℤ) * ((a : ℤ) - (b : ℤ)) + (dp7 : ℤ) * ((r2 : ℤ) - (l2 : ℤ)) +
        (dp8 : ℤ) * ((r3 : ℤ) - (l3 : ℤ)) + (a : ℤ) * ((r4 : ℤ) - (l4 : ℤ)) +
        (w5 : ℤ)) * (l5 : ℤ) - (l5 : ℤ) * (l5 : ℤ)) := by
    push_cast; rw [hr5Z]; ring
  clear_value rest_lo
  have hrest0Z : ((dp7 * (l2 * w5 + l3 * r4 + l4 * r3) +
      dp8 * (l3 * w5 + l4 * r4) + a * (l4 * w5) : ℕ) : ℤ) ≤
      (rest_lo : ℤ) + ((dp7_hi * w5_hi : ℕ) : ℤ) * (t2 : ℤ) +
        ((dp7_hi * r4_hi + dp8_hi * w5_hi : ℕ) : ℤ) * (t3 : ℤ) +
        ((dp7_hi * r3_hi + a * w5_hi : ℕ) : ℤ) * (t4 : ℤ) := by
    refine (Int.ofNat_le.mpr hrest0).trans (le_of_eq ?_)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add,
      Nat.cast_mul (dp7_hi * w5_hi) t2,
      Nat.cast_mul (dp7_hi * r4_hi + dp8_hi * w5_hi) t3,
      Nat.cast_mul (dp7_hi * r3_hi + a * w5_hi) t4]
  rw [hid_dp, Nat.cast_add _ (maxQuadNat _ _ _ _ _ _ _), Nat.cast_add _ rest_lo]
  dsimp only [v2, v3, v4] at hterm6_0 hmain ⊢
  linarith

private lemma ubBox10ValB_sound {q : ℕ} (F : FeasibleProfile q 10) (hrl : F.r 1 ≤ F.l 1)
    {lo2 hi2 lo3 hi3 lo4 hi4 : ℕ}
    (hlo2 : lo2 ≤ F.l 2) (hhi2 : F.l 2 ≤ hi2) (hhi2_w2 : hi2 ≤ F.l 1 * F.r 1)
    (hlo3 : lo3 ≤ F.l 3) (hhi3 : F.l 3 ≤ hi3)
    (hhi3_w3 : hi3 ≤ F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2)
    (hlo4 : lo4 ≤ F.l 4) (hhi4 : F.l 4 ≤ hi4)
    (hhi4_w4 : hi4 ≤ F.l 1 * (F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2) -
      (F.l 1 - F.r 1) * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2) :
    F.size ≤ ubBox10ValB (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 lo4 hi4 := by
  suffices hZ : (F.size : ℤ) ≤ (ubBox10ValB (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 lo4 hi4 : ℤ) from
    Int.ofNat_le.mp hZ
  have hdp := profile_size_le_halfHorizonDP (by decide : 4 ≤ 10) F
  refine le_trans (Int.ofNat_le.mpr hdp) ?_
  rw [halfHorizonDP_10_local F.l F.r hrl]
  unfold ubBox10ValB
  set a : ℕ := F.l 1
  set b : ℕ := F.r 1
  rw [strictNat_eq]; set w2 : ℕ := a * b
  rw [strictNat_eq]; set r2_lo : ℕ := w2 - hi2
  rw [strictNat_eq]; set r2_hi : ℕ := w2 - lo2
  rw [strictNat_eq]; set w3_lo : ℕ := a * w2 - (a - b) * hi2
  rw [strictNat_eq]; set w3_hi : ℕ := a * w2 - (a - b) * lo2
  rw [strictNat_eq]; set r3_lo : ℕ := w3_lo - hi3
  rw [strictNat_eq]; set r3_hi : ℕ := w3_hi - lo3
  set l2r2_hi : ℕ := maxQuadNat 1 w2 0 0 0 lo2 hi2
  rw [strictNat_eq]; set w4_hi : ℕ := a * w3_hi - (a - b) * lo3 + l2r2_hi
  rw [strictNat_eq, minNat_eq]
  set l2r2_lo : ℕ := min (lo2 * (w2 - lo2)) (hi2 * (w2 - hi2))
  set r4_lo : ℕ := ((a * w3_lo + l2r2_lo) - (a - b) * hi3) - hi4
  rw [strictNat_eq]; set r4_hi : ℕ := w4_hi - lo4
  rw [strictNat_eq]; set l3r3_hi : ℕ := maxQuadNat 1 w3_hi 0 0 0 lo3 hi3
  rw [strictNat_eq]; set w5_hi : ℕ := a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi
  set l4r4_hi : ℕ := maxQuadNat 1 w4_hi 0 0 0 lo4 hi4
  set t2 : ℕ := F.l 2 - lo2
  set t3 : ℕ := F.l 3 - lo3
  set t4 : ℕ := F.l 4 - lo4
  have ht2_d : t2 ≤ hi2 - lo2 := Nat.sub_le_sub_right hhi2 _
  have ht3_d : t3 ≤ hi3 - lo3 := Nat.sub_le_sub_right hhi3 _
  have ht4_d : t4 ≤ hi4 - lo4 := Nat.sub_le_sub_right hhi4 _
  have h2N : F.l 2 + F.r 2 = w2 := feasible_step2_nat (by decide) F
  have h3N : F.l 3 + F.r 3 = a * F.r 2 + F.l 2 * b := feasible_step3_nat (by decide) F
  have h4N : F.l 4 + F.r 4 = a * F.r 3 + F.l 2 * F.r 2 + F.l 3 * b :=
    feasible_step4_nat (by decide) F
  have h5N : F.l 5 + F.r 5 = a * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * b :=
    feasible_step5_nat (by decide) F
  have hr2_lo : r2_lo ≤ F.r 2 := by omega
  have hr2_hi : F.r 2 ≤ r2_hi := by omega
  have hw3_sub_lo : (a - b) * lo2 ≤ a * w2 :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_left _ (hlo2.trans (hhi2.trans hhi2_w2)))
  have hw3_sub_hi : (a - b) * hi2 ≤ a * w2 :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_left _ hhi2_w2)
  have hw3_Z : (F.l 3 : ℤ) + (F.r 3 : ℤ) = (a : ℤ) * (w2 : ℤ) - ((a : ℤ) - (b : ℤ)) * (F.l 2 : ℤ) := by
    have h2Z : (F.r 2 : ℤ) = (w2 : ℤ) - (F.l 2 : ℤ) := by
      have : (F.l 2 : ℤ) + (F.r 2 : ℤ) = (w2 : ℤ) := by exact_mod_cast h2N
      linarith
    have h3Z : (F.l 3 : ℤ) + (F.r 3 : ℤ) = (a : ℤ) * (F.r 2 : ℤ) + (F.l 2 : ℤ) * (b : ℤ) := by
      exact_mod_cast h3N
    rw [h3Z, h2Z]; ring
  have hw3_hi_Z : (w3_hi : ℤ) = (a : ℤ) * (w2 : ℤ) - ((a : ℤ) - (b : ℤ)) * (lo2 : ℤ) := by
    dsimp [w3_hi]; push_cast [Nat.cast_sub hw3_sub_lo, Nat.cast_sub hrl]; ring
  have hw3_lo_Z : (w3_lo : ℤ) = (a : ℤ) * (w2 : ℤ) - ((a : ℤ) - (b : ℤ)) * (hi2 : ℤ) := by
    dsimp [w3_lo]; push_cast [Nat.cast_sub hw3_sub_hi, Nat.cast_sub hrl]; ring
  have hw3_le : F.l 3 + F.r 3 ≤ w3_hi := by
    suffices h : ((F.l 3 + F.r 3 : ℕ) : ℤ) ≤ (w3_hi : ℤ) from Int.ofNat_le.mp h
    push_cast; rw [hw3_Z, hw3_hi_Z]
    have : ((a : ℤ) - (b : ℤ)) * (lo2 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) * (F.l 2 : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlo2) (by omega)
    linarith
  have hw3_ge : w3_lo ≤ F.l 3 + F.r 3 := by
    suffices h : (w3_lo : ℤ) ≤ ((F.l 3 + F.r 3 : ℕ) : ℤ) from Int.ofNat_le.mp h
    push_cast; rw [hw3_Z, hw3_lo_Z]
    have : ((a : ℤ) - (b : ℤ)) * (F.l 2 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) * (hi2 : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hhi2) (by omega)
    linarith
  have hr3_lo : r3_lo ≤ F.r 3 := by dsimp [r3_lo]; omega
  have hr3_hi : F.r 3 ≤ r3_hi := by dsimp [r3_hi]; omega
  have hl2r2_ge : l2r2_lo ≤ F.l 2 * F.r 2 := by
    have hrew : F.r 2 = w2 - F.l 2 := by omega
    rw [hrew]; exact concave_min_prod hlo2 hhi2 hhi2_w2
  have hl2r2_le : F.l 2 * F.r 2 ≤ l2r2_hi :=
    prod_sub_le_maxQuadNat hlo2 hhi2 (le_of_eq h2N)
  have hw4_sub_lo : (a - b) * lo3 ≤ a * w3_hi :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_left _ (hlo3.trans (hhi3.trans hhi3_w3)))
  have hw4_add : (a - b) * lo3 + (F.l 4 + F.r 4) ≤ a * w3_hi + l2r2_hi :=
    feasible_w4_add_le (by decide : 5 ≤ 10) F hrl hw3_le hlo3 hl2r2_le
  have hw4_le : F.l 4 + F.r 4 ≤ w4_hi := by
    have hdef : w4_hi = a * w3_hi - (a - b) * lo3 + l2r2_hi := rfl
    omega
  have hr4_hi : F.r 4 ≤ r4_hi := by dsimp [r4_hi]; omega
  have hr4_lo : r4_lo ≤ F.r 4 := by
    have h1 : a * w3_lo + l2r2_lo ≤ a * (F.l 3 + F.r 3) + F.l 2 * F.r 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left a hw3_ge) hl2r2_ge
    have h2 : a * (F.l 3 + F.r 3) + F.l 2 * F.r 2 ≤ (a - b) * hi3 + (F.l 4 + F.r 4) := by
      suffices h : ((a * (F.l 3 + F.r 3) + F.l 2 * F.r 2 : ℕ) : ℤ) ≤
          (((a - b) * hi3 + (F.l 4 + F.r 4) : ℕ) : ℤ) from Int.ofNat_le.mp h
      have h4Z : (F.l 4 : ℤ) + (F.r 4 : ℤ) =
          (a : ℤ) * (F.r 3 : ℤ) + (F.l 2 : ℤ) * (F.r 2 : ℤ) + (F.l 3 : ℤ) * (b : ℤ) := by
        exact_mod_cast h4N
      have hm : ((a : ℤ) - (b : ℤ)) * (F.l 3 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) * (hi3 : ℤ) :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hhi3) (by omega)
      push_cast [Nat.cast_sub hrl]; linarith
    dsimp [r4_lo]; omega
  have hw5_le : F.l 5 + F.r 5 ≤ w5_hi := by
    have hsub : (a - b) * lo4 ≤ a * w4_hi :=
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
        (Nat.mul_le_mul_left _ (hlo4.trans (hhi4.trans hhi4_w4)))
    have hm1 : a * F.r 4 + F.l 4 * b ≤ a * w4_hi - (a - b) * lo4 := by
      suffices h : ((a * F.r 4 + F.l 4 * b : ℕ) : ℤ) ≤ ((a * w4_hi - (a - b) * lo4 : ℕ) : ℤ) from
        Int.ofNat_le.mp h
      have h1 : (a : ℤ) * ((F.l 4 : ℤ) + (F.r 4 : ℤ)) ≤ (a : ℤ) * (w4_hi : ℤ) :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hw4_le) (Nat.cast_nonneg _)
      have h2 : ((a : ℤ) - (b : ℤ)) * (lo4 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) * (F.l 4 : ℤ) :=
        mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlo4) (by omega)
      push_cast [Nat.cast_sub hsub, Nat.cast_sub hrl]; linarith
    have hm2 : F.l 2 * F.r 3 + F.l 3 * F.r 2 ≤ hi2 * r3_hi + hi3 * r2_hi :=
      Nat.add_le_add (Nat.mul_le_mul hhi2 hr3_hi) (Nat.mul_le_mul hhi3 hr2_hi)
    have hdef : w5_hi = a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi := rfl
    omega
  have hl3r3_le : F.l 3 * F.r 3 ≤ l3r3_hi :=
    prod_sub_le_maxQuadNat hlo3 hhi3 hw3_le
  have hl4r4_le : F.l 4 * F.r 4 ≤ l4r4_hi :=
    prod_sub_le_maxQuadNat hlo4 hhi4 hw4_le
  set w5 : ℕ := F.l 5 + F.r 5
  have hl2_eq : F.l 2 = lo2 + t2 := (Nat.add_sub_of_le hlo2).symm
  have hl3_eq : F.l 3 = lo3 + t3 := (Nat.add_sub_of_le hlo3).symm
  have hl4_eq : F.l 4 = lo4 + t4 := (Nat.add_sub_of_le hlo4).symm
  have hab_nn : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := Int.sub_nonneg_of_le (Int.ofNat_le.mpr hrl)
  have hl5_w5 : F.l 5 ≤ w5_hi := (Nat.le_add_right _ _).trans hw5_le
  have hr2_aff : (F.r 2 : ℤ) = (r2_hi : ℤ) - (t2 : ℤ) := by omega
  have hr5Z : (F.r 5 : ℤ) = (w5 : ℤ) - (F.l 5 : ℤ) := by dsimp [w5]; omega
  rw [strictNat_eq, maxNat_eq]; set dp8_lo : ℕ := max (a * b + r2_lo) (a * a + lo2)
  rw [strictNat_eq, maxNat_eq]; set dp8_hi : ℕ := max (a * b + r2_hi) (a * a + hi2)
  rw [strictNat_eq, maxNat_eq]
  set dp7_lo : ℕ := max (dp8_lo * b + a * r2_lo + r3_lo) (dp8_lo * a + a * lo2 + lo3)
  rw [strictNat_eq, maxNat_eq]
  set dp7_hi : ℕ := max (dp8_hi * b + a * r2_hi + r3_hi) (dp8_hi * a + a * hi2 + hi3)
  rw [strictNat_eq, maxNat_eq]
  set dp6_lo : ℕ := max (dp7_lo * b + dp8_lo * r2_lo + a * r3_lo + r4_lo)
                        (dp7_lo * a + dp8_lo * lo2 + a * lo3 + lo4)
  rw [strictNat_eq, maxNat_eq]
  set dp6_hi : ℕ := max (dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi)
                        (dp7_hi * a + dp8_hi * hi2 + a * hi3 + hi4)
  rw [strictNat_eq]
  set V_lo : ℕ := a * (a * r4_hi + b * lo4 + lo2 * r3_hi + lo3 * r2_hi) +
    lo2 * r4_hi + l3r3_hi + lo4 * r2_hi
  rw [strictNat_eq]; set rem2 : ℕ := dp6_hi * (a * r3_hi + r4_hi) + dp7_hi * w5_hi
  rw [strictNat_eq]; set rem3 : ℕ := dp6_hi * (a * r2_hi) + dp7_hi * r4_hi + dp8_hi * w5_hi
  rw [strictNat_eq]; set rem4 : ℕ := dp6_hi * r2_hi + dp7_hi * r3_hi + a * w5_hi
  rw [strictNat_eq, maxNat_eq]; set dp8_base : ℕ := max (a * b + r2_hi) (a * a + lo2)
  rw [strictNat_eq, maxNat_eq]
  set dp7_base : ℕ := max (dp8_base * b + a * r2_hi + r3_hi) (dp8_base * a + a * lo2 + lo3)
  rw [strictNat_eq]; set UL_lo : ℕ := dp7_base * a + dp8_base * lo2 + a * lo3 + lo4
  rw [maxNat_eq]
  set dp8 : ℕ := max (a * b + F.r 2) (a * a + F.l 2)
  set dp7 : ℕ := max (dp8 * b + a * F.r 2 + F.r 3) (dp8 * a + a * F.l 2 + F.l 3)
  set dp6 : ℕ := max (dp7 * b + dp8 * F.r 2 + a * F.r 3 + F.r 4)
                     (dp7 * a + dp8 * F.l 2 + a * F.l 3 + F.l 4)
  have hdp8_lo : dp8_lo ≤ dp8 :=
    max_le_max (Nat.add_le_add_left hr2_lo _) (Nat.add_le_add_left hlo2 _)
  have hdp8_hi : dp8 ≤ dp8_hi :=
    max_le_max (Nat.add_le_add_left hr2_hi _) (Nat.add_le_add_left hhi2 _)
  have hdp7_lo : dp7_lo ≤ dp7 :=
    max_le_max
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right b hdp8_lo)
        (Nat.mul_le_mul_left a hr2_lo)) hr3_lo)
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right a hdp8_lo)
        (Nat.mul_le_mul_left a hlo2)) hlo3)
  have hdp7_hi : dp7 ≤ dp7_hi :=
    max_le_max
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right b hdp8_hi)
        (Nat.mul_le_mul_left a hr2_hi)) hr3_hi)
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right a hdp8_hi)
        (Nat.mul_le_mul_left a hhi2)) hhi3)
  have hdp6_lo : dp6_lo ≤ dp6 :=
    max_le_max
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right b hdp7_lo)
        (Nat.mul_le_mul hdp8_lo hr2_lo)) (Nat.mul_le_mul_left a hr3_lo)) hr4_lo)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right a hdp7_lo)
        (Nat.mul_le_mul hdp8_lo hlo2)) (Nat.mul_le_mul_left a hlo3)) hlo4)
  have hdp6_hi : dp6 ≤ dp6_hi :=
    max_le_max
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right b hdp7_hi)
        (Nat.mul_le_mul hdp8_hi hr2_hi)) (Nat.mul_le_mul_left a hr3_hi)) hr4_hi)
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right a hdp7_hi)
        (Nat.mul_le_mul hdp8_hi hhi2)) (Nat.mul_le_mul_left a hhi3)) hhi4)

  have hlo3_w3 : lo3 ≤ w3_hi := hlo3.trans (hhi3.trans hhi3_w3)
  have hlo4_w4 : lo4 ≤ w4_hi := hlo4.trans (hhi4.trans hhi4_w4)
  have hr3_hi_Z : (r3_hi : ℤ) = (w3_hi : ℤ) - (lo3 : ℤ) := Nat.cast_sub hlo3_w3
  have hr4_hi_Z : (r4_hi : ℤ) = (a : ℤ) * (r3_hi : ℤ) + (b : ℤ) * (lo3 : ℤ) +
      (l2r2_hi : ℤ) - (lo4 : ℤ) := by
    have hw4_Z : (w4_hi : ℤ) = (a : ℤ) * (w3_hi : ℤ) - ((a : ℤ) - (b : ℤ)) * (lo3 : ℤ) +
        (l2r2_hi : ℤ) := by
      change (((a * w3_hi - (a - b) * lo3 + l2r2_hi : ℕ) : ℤ) = _)
      push_cast [Nat.cast_sub hw4_sub_lo, Nat.cast_sub hrl]; ring
    have hr4_def : (r4_hi : ℤ) = (w4_hi : ℤ) - (lo4 : ℤ) := Nat.cast_sub hlo4_w4
    rw [hr4_def, hw4_Z, hr3_hi_Z]; ring
  have hV_split : (V_lo : ℤ) = ((a * a * r4_hi + a * b * lo4 + l3r3_hi : ℕ) : ℤ) +
      ((lo2 * (a * r3_hi + r4_hi) + lo3 * (a * r2_hi) + lo4 * r2_hi : ℕ) : ℤ) := by
    change (((a * (a * r4_hi + b * lo4 + lo2 * r3_hi + lo3 * r2_hi) +
      lo2 * r4_hi + l3r3_hi + lo4 * r2_hi : ℕ) : ℤ) = _)
    push_cast; ring
  have hrem_eq :
      (dp6_hi : ℤ) * (((a * r3_hi + r4_hi : ℕ) : ℤ) * (t2 : ℤ) +
        ((a * r2_hi : ℕ) : ℤ) * (t3 : ℤ) + (r2_hi : ℤ) * (t4 : ℤ)) +
      (((dp7_hi * w5_hi : ℕ) : ℤ) * (t2 : ℤ) +
        ((dp7_hi * r4_hi + dp8_hi * w5_hi : ℕ) : ℤ) * (t3 : ℤ) +
        ((dp7_hi * r3_hi + a * w5_hi : ℕ) : ℤ) * (t4 : ℤ)) =
      (rem2 : ℤ) * (t2 : ℤ) + (rem3 : ℤ) * (t3 : ℤ) + (rem4 : ℤ) * (t4 : ℤ) := by
    have hr2d : rem2 = dp6_hi * (a * r3_hi + r4_hi) + dp7_hi * w5_hi := rfl
    have hr3d : rem3 = dp6_hi * (a * r2_hi) + dp7_hi * r4_hi + dp8_hi * w5_hi := rfl
    have hr4d : rem4 = dp6_hi * r2_hi + dp7_hi * r3_hi + a * w5_hi := rfl
    rw [hr2d, hr3d, hr4d]; push_cast; ring
  have hdp8_aff : dp8 ≤ dp8_base + t2 := by
    refine max_le ?_ ?_
    · exact (Nat.add_le_add_left hr2_hi _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · rw [hl2_eq, ← Nat.add_assoc]
      exact Nat.add_le_add_right (le_max_right _ _) _
  have hbase1 : dp8_base * b + a * r2_hi + r3_hi ≤ dp7_base := le_max_left _ _
  have hbase2 : dp8_base * a + a * lo2 + lo3 ≤ dp7_base := le_max_right _ _
  have hUL_def : UL_lo = dp7_base * a + dp8_base * lo2 + a * lo3 + lo4 := rfl
  have hdp6_def : dp6 = max (dp7 * b + dp8 * F.r 2 + a * F.r 3 + F.r 4)
                            (dp7 * a + dp8 * F.l 2 + a * F.l 3 + F.l 4) := rfl
  have hdp7_def : dp7 = max (dp8 * b + a * F.r 2 + F.r 3) (dp8 * a + a * F.l 2 + F.l 3) := rfl
  have hw5_def : w5 = a * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * b := h5N
  have hl5_w5 : F.l 5 ≤ w5_hi := (Nat.le_add_right _ _).trans hw5_le
  exact ubBox10ValB_core_le hrl hab_nn hlo2 hhi2 hlo3 hlo4 ht2_d ht3_d ht4_d
    hl2_eq hl3_eq hl4_eq hr2_hi hr3_hi hr4_hi hw5_le hl5_w5 hl2r2_le hl3r3_le hl4r4_le
    hdp8_lo hdp8_hi hdp7_lo hdp7_hi hdp6_lo hdp6_hi hw3_Z hw3_hi_Z hr3_hi_Z hr4_hi_Z
    h4N hw5_def hr2_aff hr5Z hV_split hrem_eq hdp8_aff hbase1 hbase2 hUL_def hdp6_def hdp7_def

private def classify10Nat (a b target lo2 hi2 lo3 hi3 lo4 hi4 : ℕ) : ℕ :=
  strictNat (a * b) fun w2 =>
  cond (Nat.ble (w2 + 1) lo2 || Nat.ble (hi2 + 1) lo2) 0 <|
  cond (Nat.ble (a * w2 + b * lo2 + 1) (a * lo2 + lo3)) 0 <|
  strictNat (a * w2 + b * lo2 - a * lo2) fun w3_hi =>
  cond (Nat.ble (hi3 + 1) lo3) 0 <|
  strictNat (maxQuadNat 1 w2 0 0 0 lo2 hi2) fun l2r2_hi =>
  cond (Nat.ble (a * w3_hi + b * lo3 + l2r2_hi + 1) (a * lo3 + lo4)) 0 <|
  strictNat (a * w3_hi + b * lo3 + l2r2_hi - a * lo3) fun w4_hi =>
  cond (Nat.ble (hi4 + 1) lo4) 0 <|
  cond (Nat.ble (ubBox10ValA a b lo2 hi2 lo3 hi3 lo4 hi4) target) 0 <|
  cond (Nat.ble (ubBox10ValB a b lo2 hi2 lo3 hi3 lo4 hi4) target) 0 <|
  strictNat (hi2 - lo2) fun d2 =>
  strictNat (hi3 - lo3) fun d3 =>
  strictNat (hi4 - lo4) fun d4 =>
  strictNat (d2 * maxNat 1 w3_hi * maxNat 1 w4_hi) fun s2 =>
  strictNat (d3 * maxNat 1 w2 * maxNat 1 w4_hi) fun s3 =>
  strictNat (d4 * maxNat 1 w2 * maxNat 1 w3_hi) fun s4 =>
  cond (Nat.ble 1 d2 && Nat.ble s3 s2 && Nat.ble s4 s2) 1 <|
  cond (Nat.ble 1 d3 && Nat.ble s4 s3) 2 <|
  cond (Nat.ble 1 d4) 3 4

private lemma classify10Nat_zero_sound {q target : ℕ} (F : FeasibleProfile q 10)
    (hrl : F.r 1 ≤ F.l 1)
    {lo2 hi2 lo3 hi3 lo4 hi4 : ℕ}
    (hlo2 : lo2 ≤ F.l 2) (hhi2 : F.l 2 ≤ hi2) (hhi2_w2 : hi2 ≤ F.l 1 * F.r 1)
    (hlo3 : lo3 ≤ F.l 3) (hhi3 : F.l 3 ≤ hi3)
    (hhi3_w3 : hi3 ≤ F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2)
    (hlo4 : lo4 ≤ F.l 4) (hhi4 : F.l 4 ≤ hi4)
    (hhi4_w4 : hi4 ≤ F.l 1 * (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2) +
      F.r 1 * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 - F.l 1 * lo3)
    (h0 : classify10Nat (F.l 1) (F.r 1) target lo2 hi2 lo3 hi3 lo4 hi4 = 0) :
    F.size ≤ target := by
  unfold classify10Nat at h0
  simp only [strictNat_eq] at h0
  have hw2 : F.l 2 ≤ F.l 1 * F.r 1 := by
    have h := feasible_step2_nat (by decide : 3 ≤ 10) F; omega
  have hc1 : (Nat.ble (F.l 1 * F.r 1 + 1) lo2 || Nat.ble (hi2 + 1) lo2) = false := by
    cases hb1 : Nat.ble (F.l 1 * F.r 1 + 1) lo2
    · cases hb2 : Nat.ble (hi2 + 1) lo2
      · rfl
      · exfalso; have := Nat.ble_eq.mp hb2; omega
    · exfalso; have := Nat.ble_eq.mp hb1; omega
  rw [hc1, Bool.cond_false] at h0
  have hw3_add := feasible_w3_add_le (by decide : 4 ≤ 10) F hrl hlo2
  have hc2 : Nat.ble (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 + 1) (F.l 1 * lo2 + lo3) = false := by
    cases hb : Nat.ble (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 + 1) (F.l 1 * lo2 + lo3)
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hc2, Bool.cond_false] at h0
  have hc3 : Nat.ble (hi3 + 1) lo3 = false := by
    cases hb : Nat.ble (hi3 + 1) lo3
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hc3, Bool.cond_false] at h0
  have hw3_eq : F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2 =
      F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2 := by
    have hmul : (F.l 1 - F.r 1) * lo2 + F.r 1 * lo2 = F.l 1 * lo2 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hrl]
    omega
  have hl2r2_le : F.l 2 * F.r 2 ≤ maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 := by
    have h2N := feasible_step2_nat (by decide : 3 ≤ 10) F
    exact prod_sub_le_maxQuadNat hlo2 hhi2 (le_of_eq h2N)
  have hw3_le : F.l 3 + F.r 3 ≤ F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2 := by omega
  have hw4_add := feasible_w4_add_le (by decide : 5 ≤ 10) F hrl hw3_le hlo3 hl2r2_le
  have hmul3 : (F.l 1 - F.r 1) * lo3 + F.r 1 * lo3 = F.l 1 * lo3 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hrl]
  have hc4 : Nat.ble (F.l 1 * (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2) +
      F.r 1 * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 + 1)
      (F.l 1 * lo3 + lo4) = false := by
    cases hb : Nat.ble (F.l 1 * (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2) +
        F.r 1 * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 + 1) (F.l 1 * lo3 + lo4)
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hc4, Bool.cond_false] at h0
  have hc5 : Nat.ble (hi4 + 1) lo4 = false := by
    cases hb : Nat.ble (hi4 + 1) lo4
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hc5, Bool.cond_false] at h0
  have hw4_eq : F.l 1 * (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2) +
      F.r 1 * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 - F.l 1 * lo3 =
      F.l 1 * (F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2) -
        (F.l 1 - F.r 1) * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 := by
    rw [hw3_eq]
    have hsub3 : (F.l 1 - F.r 1) * lo3 ≤
        F.l 1 * (F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2) := by
      rw [← hw3_eq]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans
        (Nat.mul_le_mul_left _ (hlo3.trans (hhi3.trans hhi3_w3)))
    omega
  cases hubA : Nat.ble (ubBox10ValA (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 lo4 hi4) target
  · rw [hubA, Bool.cond_false] at h0
    cases hubB : Nat.ble (ubBox10ValB (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 lo4 hi4) target
    · rw [hubB, Bool.cond_false] at h0
      exfalso
      revert h0
      cases (Nat.ble 1 (hi2 - lo2) && _ && _) <;>
        cases (Nat.ble 1 (hi3 - lo3) && _) <;>
        cases Nat.ble 1 (hi4 - lo4) <;> decide
    · exact (ubBox10ValB_sound F hrl hlo2 hhi2 hhi2_w2 hlo3 hhi3 (hw3_eq ▸ hhi3_w3)
        hlo4 hhi4 (hw4_eq ▸ hhi4_w4)).trans (Nat.ble_eq.mp hubB)
  · exact (ubBox10ValA_sound F hrl hlo2 hhi2 hhi2_w2 hlo3 hhi3 (hw3_eq ▸ hhi3_w3)
      hlo4 hhi4 (hw4_eq ▸ hhi4_w4)).trans (Nat.ble_eq.mp hubA)

private def clampHi3 (a b lo2 hi3_in : ℕ) : ℕ :=
  minNat hi3_in (a * (a * b) + b * lo2 - a * lo2)

private def clampHi4 (a b lo2 hi2 lo3 hi4_in : ℕ) : ℕ :=
  strictNat (a * b) fun w2 =>
  strictNat (a * w2 + b * lo2 - a * lo2) fun w3_hi =>
  strictNat (maxQuadNat 1 w2 0 0 0 lo2 hi2) fun l2r2_hi =>
  minNat hi4_in (a * w3_hi + b * lo3 + l2r2_hi - a * lo3)

private def verifyTree10PureNat (depth a b target lo2 hi2 lo3 hi3 lo4 hi4 : ℕ) : Bool :=
  match depth with
  | 0 =>
      Nat.beq (classify10Nat a b target lo2 hi2 lo3 hi3 lo4 hi4) 0
  | d + 1 =>
      strictNat (classify10Nat a b target lo2 hi2 lo3 hi3 lo4 hi4) fun tag =>
      cond (Nat.beq tag 0) true <|
      cond (Nat.beq tag 1)
        (strictNat ((lo2 + hi2) / 2) fun mid =>
         strictNat (clampHi4 a b lo2 mid lo3 hi4) fun hi4L =>
          cond (verifyTree10PureNat d a b target lo2 mid lo3 hi3 lo4 hi4L)
            (strictNat (mid + 1) fun mid1 =>
             strictNat (clampHi3 a b mid1 hi3) fun hi3R =>
             strictNat (clampHi4 a b mid1 hi2 lo3 hi4) fun hi4R =>
             verifyTree10PureNat d a b target mid1 hi2 lo3 hi3R lo4 hi4R)
            false) <|
      cond (Nat.beq tag 2)
        (strictNat ((lo3 + hi3) / 2) fun mid =>
          cond (verifyTree10PureNat d a b target lo2 hi2 lo3 mid lo4 hi4)
            (strictNat (mid + 1) fun mid1 =>
             strictNat (clampHi4 a b lo2 hi2 mid1 hi4) fun hi4R =>
             verifyTree10PureNat d a b target lo2 hi2 mid1 hi3 lo4 hi4R)
            false) <|
      cond (Nat.beq tag 3)
        (strictNat ((lo4 + hi4) / 2) fun mid =>
          cond (verifyTree10PureNat d a b target lo2 hi2 lo3 hi3 lo4 mid)
            (strictNat (mid + 1) fun mid1 =>
             verifyTree10PureNat d a b target lo2 hi2 lo3 hi3 mid1 hi4)
            false)
        false
termination_by structural depth

private lemma cond_eq_true_iff {c : Bool} {t : Bool} :
    cond c t false = true ↔ c = true ∧ t = true := by
  cases c <;> simp

private lemma clampHi4_sound {q : ℕ} (F : FeasibleProfile q 10) (hrl : F.r 1 ≤ F.l 1)
    {lo2 hi2 lo3 hi4 : ℕ}
    (hlo2 : lo2 ≤ F.l 2) (hhi2 : F.l 2 ≤ hi2) (hlo3 : lo3 ≤ F.l 3) (hhi4 : F.l 4 ≤ hi4) :
    F.l 4 ≤ clampHi4 (F.l 1) (F.r 1) lo2 hi2 lo3 hi4 ∧
    clampHi4 (F.l 1) (F.r 1) lo2 hi2 lo3 hi4 ≤
      F.l 1 * (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2) +
        F.r 1 * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 - F.l 1 * lo3 := by
  unfold clampHi4
  simp only [strictNat_eq, minNat_eq]
  refine ⟨le_min hhi4 ?_, min_le_right _ _⟩
  have hw3_add := feasible_w3_add_le (by decide : 4 ≤ 10) F hrl hlo2
  have hw3_le : F.l 3 + F.r 3 ≤ F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2 := by omega
  have hl2r2_le : F.l 2 * F.r 2 ≤ maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 := by
    have h2N := feasible_step2_nat (by decide : 3 ≤ 10) F
    exact prod_sub_le_maxQuadNat hlo2 hhi2 (le_of_eq h2N)
  have hw4_add := feasible_w4_add_le (by decide : 5 ≤ 10) F hrl hw3_le hlo3 hl2r2_le
  have hmul3 : (F.l 1 - F.r 1) * lo3 + F.r 1 * lo3 = F.l 1 * lo3 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hrl]
  omega

private lemma verifyTree10PureNat_sound {q target : ℕ} (F : FeasibleProfile q 10)
    (hrl : F.r 1 ≤ F.l 1) :
    ∀ {depth lo2 hi2 lo3 hi3 lo4 hi4 : ℕ},
      verifyTree10PureNat depth (F.l 1) (F.r 1) target lo2 hi2 lo3 hi3 lo4 hi4 = true →
      lo2 ≤ F.l 2 → F.l 2 ≤ hi2 → hi2 ≤ F.l 1 * F.r 1 →
      lo3 ≤ F.l 3 → F.l 3 ≤ hi3 →
      hi3 ≤ F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2 →
      lo4 ≤ F.l 4 → F.l 4 ≤ hi4 →
      hi4 ≤ F.l 1 * (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2) +
        F.r 1 * lo3 + maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 lo2 hi2 - F.l 1 * lo3 →
      F.size ≤ target
  | 0, lo2, hi2, lo3, hi3, lo4, hi4, hchk, hlo2, hhi2, hw2, hlo3, hhi3, hw3, hlo4, hhi4, hw4 => by
      unfold verifyTree10PureNat at hchk
      exact classify10Nat_zero_sound F hrl hlo2 hhi2 hw2 hlo3 hhi3 hw3 hlo4 hhi4 hw4
        (Nat.beq_eq.mp hchk)
  | d + 1, lo2, hi2, lo3, hi3, lo4, hi4, hchk, hlo2, hhi2, hw2, hlo3, hhi3, hw3,
      hlo4, hhi4, hw4 => by
      unfold verifyTree10PureNat at hchk
      simp only [strictNat_eq] at hchk
      set tag := classify10Nat (F.l 1) (F.r 1) target lo2 hi2 lo3 hi3 lo4 hi4
      generalize ht0 : Nat.beq tag 0 = b0 at hchk
      cases b0
      · rw [Bool.cond_false] at hchk
        generalize ht1 : Nat.beq tag 1 = b1 at hchk
        cases b1
        · rw [Bool.cond_false] at hchk
          generalize ht2 : Nat.beq tag 2 = b2 at hchk
          cases b2
          · rw [Bool.cond_false] at hchk
            generalize ht3 : Nat.beq tag 3 = b3 at hchk
            cases b3
            · rw [Bool.cond_false] at hchk
              exact False.elim (Bool.false_ne_true hchk)
            · rw [Bool.cond_true, cond_eq_true_iff] at hchk
              by_cases hmid : F.l 4 ≤ (lo4 + hi4) / 2
              · exact verifyTree10PureNat_sound F hrl hchk.1 hlo2 hhi2 hw2 hlo3 hhi3 hw3
                  hlo4 hmid (le_trans (Nat.div_le_of_le_mul (by omega)) hw4)
              · exact verifyTree10PureNat_sound F hrl hchk.2 hlo2 hhi2 hw2 hlo3 hhi3 hw3
                  (by omega) hhi4 hw4
          · rw [Bool.cond_true, cond_eq_true_iff] at hchk
            by_cases hmid : F.l 3 ≤ (lo3 + hi3) / 2
            · exact verifyTree10PureNat_sound F hrl hchk.1 hlo2 hhi2 hw2 hlo3 hmid
                (le_trans (Nat.div_le_of_le_mul (by omega)) hw3) hlo4 hhi4 hw4
            · have hm1 : (lo3 + hi3) / 2 + 1 ≤ F.l 3 := by omega
              obtain ⟨h4a, h4b⟩ := clampHi4_sound F hrl hlo2 hhi2 hm1 hhi4
              exact verifyTree10PureNat_sound F hrl hchk.2 hlo2 hhi2 hw2 hm1 hhi3 hw3
                hlo4 h4a h4b
        · rw [Bool.cond_true, cond_eq_true_iff] at hchk
          by_cases hmid : F.l 2 ≤ (lo2 + hi2) / 2
          · obtain ⟨h4a, h4b⟩ := clampHi4_sound F hrl hlo2 hmid hlo3 hhi4
            exact verifyTree10PureNat_sound F hrl hchk.1 hlo2 hmid
              (le_trans (Nat.div_le_of_le_mul (by omega)) hw2) hlo3 hhi3 hw3 hlo4 h4a h4b
          · have hm1 : (lo2 + hi2) / 2 + 1 ≤ F.l 2 := by omega
            have h3a : F.l 3 ≤ clampHi3 (F.l 1) (F.r 1) ((lo2 + hi2) / 2 + 1) hi3 := by
              unfold clampHi3; rw [minNat_eq]; refine le_min hhi3 ?_
              have hw3_add := feasible_w3_add_le (by decide : 4 ≤ 10) F hrl hm1
              omega
            have h3b : clampHi3 (F.l 1) (F.r 1) ((lo2 + hi2) / 2 + 1) hi3 ≤
                F.l 1 * (F.l 1 * F.r 1) + F.r 1 * ((lo2 + hi2) / 2 + 1) -
                  F.l 1 * ((lo2 + hi2) / 2 + 1) := by
              unfold clampHi3; rw [minNat_eq]; exact min_le_right _ _
            obtain ⟨h4a, h4b⟩ := clampHi4_sound F hrl hm1 hhi2 hlo3 hhi4
            exact verifyTree10PureNat_sound F hrl hchk.2 hm1 hhi2 hw2 hlo3 h3a h3b hlo4 h4a h4b
      · exact classify10Nat_zero_sound F hrl hlo2 hhi2 hw2 hlo3 hhi3 hw3 hlo4 hhi4 hw4
          (Nat.beq_eq.mp ht0)

private def checkRange10PureNat (q target : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | b, cnt + 1 =>
      strictNat (q - b) fun a =>
      strictNat (a * b) fun w2 =>
      strictNat (a * w2) fun w3 =>
      strictNat (a * w3 + maxQuadNat 1 w2 0 0 0 0 w2) fun w4 =>
      cond (verifyTree10PureNat 36 a b target 0 w2 0 w3 0 w4)
        (checkRange10PureNat q target (b + 1) cnt)
        false

private lemma checkRange10PureNat_mem {q target : ℕ} :
    ∀ {b0 cnt b : ℕ},
      checkRange10PureNat q target b0 cnt = true →
      b0 ≤ b → b < b0 + cnt →
      let a := q - b
      let w2 := a * b
      let w3 := a * w2
      let w4 := a * w3 + maxQuadNat 1 w2 0 0 0 0 w2
      verifyTree10PureNat 36 a b target 0 w2 0 w3 0 w4 = true
  | _, 0, _, _, h1, h2 => by omega
  | b0, cnt + 1, b, hchk, hlo, hhi => by
      unfold checkRange10PureNat at hchk
      simp only [strictNat_eq, cond_eq_true_iff] at hchk
      by_cases heq : b = b0
      · subst heq; exact hchk.1
      · exact checkRange10PureNat_mem hchk.2 (by omega) (by omega)

private def checkAll10PureNat (q target : ℕ) : Bool :=
  strictNat target fun tgt =>
  strictNat (q / 9 + 1) fun bMin =>
  checkRange10PureNat q tgt bMin (q / 2 + 1 - bMin)

private lemma maxNonOverlappingCard_10_le_of_checkAll {q target : ℕ}
    (hq : 2 ≤ q) (hB : blackburnBound 10 q ≤ target)
    (hchk : checkAll10PureNat q target = true) :
    maxNonOverlappingCard q 10 ≤ target := by
  apply maxNonOverlappingCard_le_of_profile_bound hq (by decide : 2 ≤ 10)
  intro F hrl
  by_cases hskew : (10 - 2) * F.r 1 ≤ F.l 1
  · exact (profile_size_le_blackburnBound_of_skewed (by decide : 3 ≤ 10) F hskew).trans hB
  · unfold checkAll10PureNat at hchk
    simp only [strictNat_eq] at hchk
    have hsum := F.level1_sum
    have hb_lo : q / 9 + 1 ≤ F.r 1 := by omega
    have hb_hi : F.r 1 ≤ q / 2 := by omega
    have htree := checkRange10PureNat_mem hchk hb_lo (by omega)
    dsimp only at htree
    have ha_eq : q - F.r 1 = F.l 1 := by omega
    rw [ha_eq] at htree
    have hl2_le : F.l 2 ≤ F.l 1 * F.r 1 := by
      have h := feasible_step2_nat (by decide : 3 ≤ 10) F; omega
    have hl3_le : F.l 3 ≤ F.l 1 * (F.l 1 * F.r 1) := by
      have hadd := feasible_w3_add_le (by decide : 4 ≤ 10) F hrl (Nat.zero_le (F.l 2))
      omega
    have hl2r2_le : F.l 2 * F.r 2 ≤ maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 0 (F.l 1 * F.r 1) := by
      have h2N := feasible_step2_nat (by decide : 3 ≤ 10) F
      exact prod_sub_le_maxQuadNat (Nat.zero_le _) hl2_le (le_of_eq h2N)
    have hw3_tot : F.l 3 + F.r 3 ≤ F.l 1 * (F.l 1 * F.r 1) := by
      have hadd := feasible_w3_add_le (by decide : 4 ≤ 10) F hrl (Nat.zero_le (F.l 2))
      omega
    have hl4_le : F.l 4 ≤ F.l 1 * (F.l 1 * (F.l 1 * F.r 1)) +
        maxQuadNat 1 (F.l 1 * F.r 1) 0 0 0 0 (F.l 1 * F.r 1) := by
      have h4 := feasible_w4_add_le (by decide : 5 ≤ 10) F hrl hw3_tot (Nat.zero_le (F.l 3))
        hl2r2_le
      omega
    exact verifyTree10PureNat_sound F hrl htree
      (Nat.zero_le _) hl2_le (le_refl _)
      (Nat.zero_le _) hl3_le (by simp)
      (Nat.zero_le _) hl4_le (by simp)

/-! ### 3. Parallel Pure-Kernel `rfl` Certificates and Complete `n = 10` Classification -/

private lemma cert10_q2 : checkAll10PureNat 2 24 = true := rfl
private lemma cert10_q3 : checkAll10PureNat 3 1792 = true := rfl
private lemma cert10_q4 : checkAll10PureNat 4 34921 = true := rfl
private lemma cert10_q5 : checkAll10PureNat 5 341792 = true := rfl
private lemma cert10_q6 : checkAll10PureNat 6 2188243 = true := rfl
private lemma cert10_q7 : checkAll10PureNat 7 10458821 = true := rfl
private lemma cert10_q8 : checkAll10PureNat 8 40676943 = true := rfl
private lemma cert10_q12 : checkAll10PureNat 12 2357947691 = true := rfl
private lemma cert10_q13 : checkAll10PureNat 13 5159780352 = true := rfl
private lemma cert10_q14 : checkAll10PureNat 14 10749316896 = true := rfl
private lemma cert10_q15 : checkAll10PureNat 15 21651847576 = true := rfl
private lemma cert10_q16 : checkAll10PureNat 16 41670768673 = true := rfl
private lemma cert10_q17 : checkAll10PureNat 17 77032046368 = true := rfl
private lemma cert10_q23 : checkAll10PureNat 23 1588560093162 = true := rfl
private lemma cert10_q24 : checkAll10PureNat 24 2414538435584 = true := rfl
private lemma cert10_q25 : checkAll10PureNat 25 3634664527581 = true := rfl
private lemma cert10_q26 : checkAll10PureNat 26 5407901580351 = true := rfl
private lemma cert10_q32 : checkAll10PureNat 32 43521437927607 = true := rfl
private lemma cert10_q33 : checkAll10PureNat 33 59049000000000 = true := rfl
private lemma cert10_q34 : checkAll10PureNat 34 79318866482013 = true := rfl
private lemma cert10_q35 : checkAll10PureNat 35 105806879913096 = true := rfl

private lemma maxNonOverlappingCard_le_exactMaxCard10 {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 10 ≤ exactMaxCard10 q := by
  by_cases h36 : 36 ≤ q
  · rw [exactMaxCard10_of_ge_36 h36]
    have hth : blackburnThreshold 10 ≤ q := by
      have : blackburnThreshold 10 = 36 := by decide
      omega
    exact le_of_eq (exact_blackburn_threshold (by decide : 2 ≤ 10) hth)
  · have hlt36 : q < 36 := lt_of_not_ge h36
    interval_cases q
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q2
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q3
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q4
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q5
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q6
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q7
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q8
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 1) (by decide) (le_refl 1) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 1) (by decide) (le_refl 1) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 1) (by decide) (le_refl 1) (by decide) (by decide) (by decide)).2
    · exact (maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q12).trans (by decide)
    · exact (maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q13).trans (by decide)
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q14
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q15
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q16
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q17
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact (maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q23).trans (by decide)
    · exact (maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q24).trans (by decide)
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q25
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q26
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 10) (b := 3) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact (maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q32).trans (by decide)
    · exact (maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q33).trans (by decide)
    · exact (maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q34).trans (by decide)
    · exact maxNonOverlappingCard_10_le_of_checkAll hq (by decide) cert10_q35

/-- **Exact All-Alphabet Classification of `S_{10}(q)`**:
for every alphabet size `q ≥ 2`, `maxNonOverlappingCard q 10 = exactMaxCard10 q`. -/
theorem maxNonOverlappingCard_10_eq {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 10 = exactMaxCard10 q :=
  le_antisymm (maxNonOverlappingCard_le_exactMaxCard10 hq)
    (exactMaxCard10_le_maxNonOverlappingCard hq)

/-- **Characterization of All Exceptional Alphabets at `n = 10`** (Chee Open Problem 2 at `n = 10`):
for every `q ≥ 2`, `B_{10}(q) < S_{10}(q)` iff
`q ∈ {2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35}`. -/
theorem maxNonOverlappingCard_10_gt_blackburnBound_iff {q : ℕ} (hq : 2 ≤ q) :
    blackburnBound 10 q < maxNonOverlappingCard q 10 ↔
      q ∈ ({2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35} : Finset ℕ) := by
  rw [maxNonOverlappingCard_10_eq hq]
  by_cases h36 : 36 ≤ q
  · rw [exactMaxCard10_of_ge_36 h36]
    simp only [lt_self_iff_false, false_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hlt36 : q < 36 := lt_of_not_ge h36
    interval_cases q <;> decide

/-- Explicit multi-band identification of `exceptionalAlphabets 10`. -/
theorem exceptionalAlphabets_10_eq :
    exceptionalAlphabets 10 = {2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35} := by
  ext q
  by_cases hq : 2 ≤ q
  · exact (mem_exceptionalAlphabets_iff (by decide : 2 ≤ 10) hq).trans
      (maxNonOverlappingCard_10_gt_blackburnBound_iff hq)
  · constructor
    · intro hmem
      unfold exceptionalAlphabets at hmem
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
      omega
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

end TruthMines.NonOverlappingCodes
