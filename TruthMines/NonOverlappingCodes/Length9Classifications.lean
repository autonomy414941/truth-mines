/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.NonOverlappingCodes.SubThresholdBands
import TruthMines.NonOverlappingCodes.HalfHorizonDuality

/-!
# Exact All-Alphabet Classification of `S_9(q)`

This module determines the exact maximum size `S_9(q) = maxNonOverlappingCard q 9` of a
length-`9` non-overlapping code over a `q`-letter alphabet for **every** `q ≥ 2`, and proves that
the multi-band exceptional alphabet set `ℰ_9 = {q ≥ 2 : S_9(q) > B_9(q)}` is
`{2, 3, 4, 5, 6, 7, 13, 14, 15, 23}` (10 alphabets across 3 bands below `q_0(9) = 24`),
advancing Open Problem 2 of Yeow Meng Chee (`arXiv:2611.28776`, Section IV).
-/

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-- Exact maximum non-overlapping code size `S_9(q)` for every alphabet size `q ≥ 2`. -/
def exactMaxCard9 (q : ℕ) : ℕ :=
  match q with
  | 2 => 14
  | 3 => 656
  | 4 => 9805
  | 5 => 76816
  | 6 => 411481
  | 7 => 1697233
  | 13 => 440835566
  | 14 => 869648562
  | 15 => 1635481828
  | 23 => 76882157763
  | _ => blackburnBound 9 q

private lemma exactMaxCard9_of_ge_24 {q : ℕ} (hq : 24 ≤ q) :
    exactMaxCard9 q = blackburnBound 9 q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm]
  rfl

/-! ### 1. Constructive Profile Witnesses for All `n = 9` Alphabets -/

private def listAt9 (xs : List ℕ) (i : ℕ) : ℕ :=
  xs.getD (i - 1) 0

private abbrev ValidProfileLists9 (q : ℕ) (ls rs : List ℕ) : Prop :=
  listAt9 ls 1 + listAt9 rs 1 = q ∧
  0 < listAt9 ls 1 ∧
  0 < listAt9 rs 1 ∧
  ∀ m ∈ Finset.Icc 2 8,
    listAt9 ls m + listAt9 rs m = ∑ i ∈ Finset.Icc 1 (m - 1), listAt9 ls i * listAt9 rs (m - i)

private def profileOfLists9 {q : ℕ} {ls rs : List ℕ}
    (h : ValidProfileLists9 q ls rs) : FeasibleProfile q 9 where
  l := listAt9 ls
  r := listAt9 rs
  level1_sum := h.1
  l1_pos := h.2.1
  r1_pos := h.2.2.1
  level_step m hm2 hmn := h.2.2.2 m (Finset.mem_Icc.mpr ⟨hm2, hmn⟩)

private lemma le_maxNonOverlappingCard9_of_validLists {q M : ℕ}
    (ls rs : List ℕ) (h : ValidProfileLists9 q ls rs)
    (hM : M ≤ (profileOfLists9 h).size) :
    M ≤ maxNonOverlappingCard q 9 := by
  obtain ⟨C, hC, hcard⟩ := exists_code_of_feasibleProfile (by decide : 2 ≤ 9) (profileOfLists9 h)
  exact hM.trans (hcard ▸ card_le_maxNonOverlappingCard hC)

private lemma exactMaxCard9_le_maxNonOverlappingCard {q : ℕ} (_hq : 2 ≤ q) :
    exactMaxCard9 q ≤ maxNonOverlappingCard q 9 := by
  match q with
  | 2 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 2) (M := 14)
        [1, 0, 1, 0, 2, 2, 5, 7] [1, 1, 0, 1, 0, 0, 0, 0] (by decide) (by decide)
  | 3 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 3) (M := 656)
        [2, 2, 0, 0, 0, 0, 0, 0] [1, 0, 2, 4, 12, 32, 88, 240] (by decide) (by decide)
  | 4 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 4) (M := 9805)
        [3, 2, 0, 0, 0, 0, 0, 0] [1, 1, 5, 17, 61, 217, 773, 2753] (by decide) (by decide)
  | 5 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 5) (M := 76816)
        [4, 2, 0, 0, 0, 0, 0, 0] [1, 2, 10, 44, 196, 872, 3880, 17264] (by decide) (by decide)
  | 6 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 6) (M := 411481)
        [5, 1, 0, 0, 0, 0, 0, 0] [1, 4, 21, 109, 566, 2939, 15261, 79244] (by decide) (by decide)
  | 7 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 7) (M := 1697233)
        [6, 1, 0, 0, 0, 0, 0, 0] [1, 5, 31, 191, 1177, 7253, 44695, 275423] (by decide) (by decide)
  | 13 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 13) (M := 440835566)
        [11, 4, 0, 0, 0, 0, 0, 0]
        [2, 18, 206, 2338, 26542, 301314, 3420622, 38832098] (by decide) (by decide)
  | 14 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 14) (M := 869648562)
        [12, 3, 0, 0, 0, 0, 0, 0]
        [2, 21, 258, 3159, 38682, 473661, 5799978, 71020719] (by decide) (by decide)
  | 15 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 15) (M := 1635481828)
        [13, 2, 0, 0, 0, 0, 0, 0]
        [2, 24, 316, 4156, 54660, 718892, 9454916, 124351692] (by decide) (by decide)
  | 23 =>
      exact le_maxNonOverlappingCard9_of_validLists (q := 23) (M := 76882157763)
        [20, 3, 0, 0, 0, 0, 0, 0]
        [3, 57, 1149, 23151, 466467, 9398793, 189375261, 3815701599] (by decide) (by decide)
  | 0 | 1 | 8 | 9 | 10 | 11 | 12 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | _ + 24 =>
      dsimp [exactMaxCard9]
      exact blackburnBound_le_maxNonOverlappingCard (by decide)

/-! ### 2. Strict Pure-`ℕ` Concave-Quadratic & Tree Bisection Primitives -/

namespace VerifierPrimitives

/-- Strict CPS `ℕ`-binder forcing `x` to a single GMP `NatVal` literal in WHNF. -/
def strictNat {α : Type*} (x : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (Nat.add 1 x) (k 0) k

@[simp] lemma strictNat_eq {α : Type*} (x : ℕ) (k : ℕ → α) :
    strictNat x k = k x := by
  change Nat.casesOn (1 + x) (k 0) k = k x
  rw [Nat.one_add]

/-- Pure-`ℕ` maximum via `Nat.ble` and `cond`. -/
def maxNat (x y : ℕ) : ℕ := cond (Nat.ble x y) y x

@[simp] lemma maxNat_eq (x y : ℕ) : maxNat x y = max x y := by
  unfold maxNat
  cases h : Nat.ble x y
  · rw [Bool.cond_false]
    have hgt : y < x := by
      by_contra hle
      have hb : Nat.ble x y = true := Nat.ble_eq.mpr (by omega)
      rw [hb] at h; cases h
    omega
  · rw [Bool.cond_true]
    have hle : x ≤ y := Nat.ble_eq.mp h
    omega

/-- Pure-`ℕ` minimum via `Nat.ble` and `cond`. -/
def minNat (x y : ℕ) : ℕ := cond (Nat.ble x y) x y

@[simp] lemma minNat_eq (x y : ℕ) : minNat x y = min x y := by
  unfold minNat
  cases h : Nat.ble x y
  · rw [Bool.cond_false]
    have hgt : y < x := by
      by_contra hle
      have hb : Nat.ble x y = true := Nat.ble_eq.mpr (by omega)
      rw [hb] at h; cases h
    omega
  · rw [Bool.cond_true]
    have hle : x ≤ y := Nat.ble_eq.mp h
    omega

/-- Pure-`ℕ` truncated evaluation `max(0, -K x^2 + (A1p - A1n) x + (A0p - A0n))`. -/
def evalQuadSNat (K A1p A1n A0p A0n x : ℕ) : ℕ :=
  (A1p * x + A0p) - (K * x * x + A1n * x + A0n)

lemma evalQuadInt_le_evalQuadSNat (K A1p A1n A0p A0n x : ℕ) :
    evalQuadInt (-(K : ℤ)) ((A1p : ℤ) - (A1n : ℤ)) ((A0p : ℤ) - (A0n : ℤ)) (x : ℤ) ≤
      (evalQuadSNat K A1p A1n A0p A0n x : ℤ) := by
  unfold evalQuadInt evalQuadSNat
  have hsub : ((A1p * x + A0p : ℕ) : ℤ) - ((K * x * x + A1n * x + A0n : ℕ) : ℤ) ≤
      (((A1p * x + A0p) - (K * x * x + A1n * x + A0n) : ℕ) : ℤ) := by omega
  refine le_trans ?_ hsub
  push_cast
  linarith

/-- Pure-`ℕ` upper bound on `max_{lo ≤ x ≤ hi} (-K x^2 + (A1p - A1n) x + (A0p - A0n))`. -/
def maxQuadNat (K A1p A1n A0p A0n lo hi : ℕ) : ℕ :=
  strictNat (evalQuadSNat K A1p A1n A0p A0n lo) fun vlo =>
  strictNat (evalQuadSNat K A1p A1n A0p A0n hi) fun vhi =>
  strictNat (maxNat vlo vhi) fun base =>
  cond (Nat.ble A1p A1n) base <|
  strictNat ((A1p - A1n) / (2 * K)) fun x0 =>
  strictNat (cond (Nat.ble lo x0 && Nat.ble x0 hi)
    (maxNat base (evalQuadSNat K A1p A1n A0p A0n x0)) base) fun b1 =>
  cond (Nat.ble lo (x0 + 1) && Nat.ble (x0 + 1) hi)
    (maxNat b1 (evalQuadSNat K A1p A1n A0p A0n (x0 + 1))) b1

lemma le_maxQuadNat {K A1p A1n A0p A0n lo hi : ℕ} {x : ℤ}
    (hK : 1 ≤ K) (hlo : (lo : ℤ) ≤ x) (hhi : x ≤ (hi : ℤ)) :
    evalQuadInt (-(K : ℤ)) ((A1p : ℤ) - (A1n : ℤ)) ((A0p : ℤ) - (A0n : ℤ)) x ≤
      (maxQuadNat K A1p A1n A0p A0n lo hi : ℤ) := by
  unfold maxQuadNat
  simp only [strictNat_eq, maxNat_eq]
  cases hcmp : Nat.ble A1p A1n
  · rw [Bool.cond_false]
    have hcmp' : A1n < A1p := by
      by_contra hle
      have hb : Nat.ble A1p A1n = true := Nat.ble_eq.mpr (by omega)
      rw [hb] at hcmp; cases hcmp
    refine le_trans (le_maxQuadRange (by omega : -(K : ℤ) < 0) hlo hhi) ?_
    unfold maxQuadRange
    dsimp only
    have hK_eq : - -(K : ℤ) = (K : ℤ) := by ring
    have hdiv_eq : ((A1p : ℤ) - (A1n : ℤ)) / (2 * - -(K : ℤ)) =
        (((A1p - A1n) / (2 * K) : ℕ) : ℤ) := by
      rw [hK_eq]
      have h1 : (A1p : ℤ) - (A1n : ℤ) = ((A1p - A1n : ℕ) : ℤ) := by omega
      have h2 : (2 : ℤ) * (K : ℤ) = ((2 * K : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]; rfl
    rw [hdiv_eq]
    set x0 : ℕ := (A1p - A1n) / (2 * K)
    set baseZ : ℤ := max
      (evalQuadInt (-(K : ℤ)) ((A1p : ℤ) - (A1n : ℤ)) ((A0p : ℤ) - (A0n : ℤ)) (lo : ℤ))
      (evalQuadInt (-(K : ℤ)) ((A1p : ℤ) - (A1n : ℤ)) ((A0p : ℤ) - (A0n : ℤ)) (hi : ℤ))
    set baseN : ℕ := max (evalQuadSNat K A1p A1n A0p A0n lo) (evalQuadSNat K A1p A1n A0p A0n hi)
    have hbase : baseZ ≤ (baseN : ℤ) := by
      dsimp [baseZ, baseN]; rw [Nat.cast_max]
      exact max_le_max (evalQuadInt_le_evalQuadSNat K A1p A1n A0p A0n lo)
        (evalQuadInt_le_evalQuadSNat K A1p A1n A0p A0n hi)
    set b1Z : ℤ := if (lo : ℤ) ≤ (x0 : ℤ) ∧ (x0 : ℤ) ≤ (hi : ℤ) then
      max baseZ (evalQuadInt (-(K : ℤ)) ((A1p : ℤ) - (A1n : ℤ)) ((A0p : ℤ) - (A0n : ℤ)) (x0 : ℤ))
      else baseZ
    set b1N : ℕ := cond (Nat.ble lo x0 && Nat.ble x0 hi)
      (max baseN (evalQuadSNat K A1p A1n A0p A0n x0)) baseN
    have hb1 : b1Z ≤ (b1N : ℤ) := by
      dsimp [b1Z, b1N]
      by_cases hc : lo ≤ x0 ∧ x0 ≤ hi
      · have hcZ : (lo : ℤ) ≤ (x0 : ℤ) ∧ (x0 : ℤ) ≤ (hi : ℤ) :=
          ⟨Int.ofNat_le.mpr hc.1, Int.ofNat_le.mpr hc.2⟩
        have hcB : (Nat.ble lo x0 && Nat.ble x0 hi) = true := by
          simp [Nat.ble_eq, hc.1, hc.2]
        rw [hcB, Bool.cond_true]; simp only [hcZ, Nat.cast_max]
        exact max_le_max hbase (evalQuadInt_le_evalQuadSNat K A1p A1n A0p A0n x0)
      · have hcZ : ¬ ((lo : ℤ) ≤ (x0 : ℤ) ∧ (x0 : ℤ) ≤ (hi : ℤ)) := by
          rintro ⟨h1, h2⟩; exact hc ⟨Int.ofNat_le.mp h1, Int.ofNat_le.mp h2⟩
        have hcB : (Nat.ble lo x0 && Nat.ble x0 hi) = false := by
          cases hb_1 : Nat.ble lo x0
          · rfl
          · cases hb_2 : Nat.ble x0 hi
            · rfl
            · exfalso; exact hc ⟨Nat.ble_eq.mp hb_1, Nat.ble_eq.mp hb_2⟩
        rw [hcB, Bool.cond_false]; simp only [hcZ, ↓reduceIte]; exact hbase
    by_cases hc1 : lo ≤ x0 + 1 ∧ x0 + 1 ≤ hi
    · have hc1Z : (lo : ℤ) ≤ (x0 : ℤ) + 1 ∧ (x0 : ℤ) + 1 ≤ (hi : ℤ) :=
        ⟨by exact_mod_cast hc1.1, by exact_mod_cast hc1.2⟩
      have hc1B : (Nat.ble lo (x0 + 1) && Nat.ble (x0 + 1) hi) = true := by
        simp [Nat.ble_eq, hc1.1, hc1.2]
      rw [hc1B, Bool.cond_true]; simp only [hc1Z, Nat.cast_max]
      refine max_le_max hb1 ?_
      simpa [Nat.cast_add, Nat.cast_one] using
        evalQuadInt_le_evalQuadSNat K A1p A1n A0p A0n (x0 + 1)
    · have hc1Z : ¬ ((lo : ℤ) ≤ (x0 : ℤ) + 1 ∧ (x0 : ℤ) + 1 ≤ (hi : ℤ)) := by
        rintro ⟨h1, h2⟩
        exact hc1 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hc1B : (Nat.ble lo (x0 + 1) && Nat.ble (x0 + 1) hi) = false := by
        cases hb_1 : Nat.ble lo (x0 + 1)
        · rfl
        · cases hb_2 : Nat.ble (x0 + 1) hi
          · rfl
          · exfalso; exact hc1 ⟨Nat.ble_eq.mp hb_1, Nat.ble_eq.mp hb_2⟩
      rw [hc1B, Bool.cond_false]; simp only [hc1Z, ↓reduceIte]; exact hb1
  · rw [Bool.cond_true]
    have hcmp' : A1p ≤ A1n := Nat.ble_eq.mp hcmp
    rw [Nat.cast_max]
    refine le_trans ?_ (le_trans (evalQuadInt_le_evalQuadSNat K A1p A1n A0p A0n lo) (le_max_left _ _))
    unfold evalQuadInt
    have hlo_nn : (0 : ℤ) ≤ (lo : ℤ) := Nat.cast_nonneg lo
    have hdiff : (-(K : ℤ) * (lo : ℤ) * (lo : ℤ) + ((A1p : ℤ) - (A1n : ℤ)) * (lo : ℤ) +
          ((A0p : ℤ) - (A0n : ℤ))) -
        (-(K : ℤ) * x * x + ((A1p : ℤ) - (A1n : ℤ)) * x + ((A0p : ℤ) - (A0n : ℤ))) =
        (x - (lo : ℤ)) * ((K : ℤ) * (x + (lo : ℤ)) + ((A1n : ℤ) - (A1p : ℤ))) := by ring
    have hA1_nn : (0 : ℤ) ≤ (A1n : ℤ) - (A1p : ℤ) := by omega
    have hK_nn : (0 : ℤ) ≤ (K : ℤ) := by omega
    have hfac_nn : 0 ≤ (x - (lo : ℤ)) * ((K : ℤ) * (x + (lo : ℤ)) + ((A1n : ℤ) - (A1p : ℤ))) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hK_nn (by linarith)) hA1_nn)
    linarith

end VerifierPrimitives

open VerifierPrimitives

/-! ### 3. Pure-`ℕ` `n = 9` Box Upper Bound and Tree Verifier -/

lemma feasible_step2_nat {q n : ℕ} (hn : 3 ≤ n) (F : FeasibleProfile q n) :
    F.l 2 + F.r 2 = F.l 1 * F.r 1 := by
  have h := F.level_step 2 (by omega) (by omega)
  have h1 : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [h1] at h; simpa using h

lemma feasible_step3_nat {q n : ℕ} (hn : 4 ≤ n) (F : FeasibleProfile q n) :
    F.l 3 + F.r 3 = F.l 1 * F.r 2 + F.l 2 * F.r 1 := by
  have h := F.level_step 3 (by omega) (by omega)
  have h1 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [h1] at h; simpa using h

lemma feasible_step4_nat {q n : ℕ} (hn : 5 ≤ n) (F : FeasibleProfile q n) :
    F.l 4 + F.r 4 = F.l 1 * F.r 3 + F.l 2 * F.r 2 + F.l 3 * F.r 1 := by
  have h := F.level_step 4 (by omega) (by omega)
  have h1 : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
  rw [h1] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at h
  change F.l 4 + F.r 4 = F.l 1 * F.r 3 + (F.l 2 * F.r 2 + F.l 3 * F.r 1) at h
  omega

lemma feasible_w3_add_le {q n : ℕ} (hn : 4 ≤ n) (F : FeasibleProfile q n)
    (hrl : F.r 1 ≤ F.l 1) {lo2 : ℕ} (hlo2 : lo2 ≤ F.l 2) :
    F.l 1 * lo2 + (F.l 3 + F.r 3) ≤ F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 := by
  have h2 := feasible_step2_nat (by omega) F
  have h3 := feasible_step3_nat hn F
  suffices hZ : ((F.l 1 * lo2 + (F.l 3 + F.r 3) : ℕ) : ℤ) ≤
      ((F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 : ℕ) : ℤ) from Int.ofNat_le.mp hZ
  have h2Z : (F.l 2 : ℤ) + (F.r 2 : ℤ) = (F.l 1 : ℤ) * (F.r 1 : ℤ) := by exact_mod_cast h2
  have h3Z : (F.l 3 : ℤ) + (F.r 3 : ℤ) = (F.l 1 : ℤ) * (F.r 2 : ℤ) + (F.l 2 : ℤ) * (F.r 1 : ℤ) := by
    exact_mod_cast h3
  have hdiff : ((F.l 1 : ℤ) * ((F.l 1 : ℤ) * (F.r 1 : ℤ)) + (F.r 1 : ℤ) * (lo2 : ℤ)) -
      ((F.l 1 : ℤ) * (lo2 : ℤ) + ((F.l 1 : ℤ) * (F.r 2 : ℤ) + (F.l 2 : ℤ) * (F.r 1 : ℤ))) =
      ((F.l 1 : ℤ) - (F.r 1 : ℤ)) * ((F.l 2 : ℤ) - (lo2 : ℤ)) := by
    have hr2 : (F.r 2 : ℤ) = (F.l 1 : ℤ) * (F.r 1 : ℤ) - (F.l 2 : ℤ) := by linarith
    rw [hr2]; ring
  have hnn : 0 ≤ ((F.l 1 : ℤ) - (F.r 1 : ℤ)) * ((F.l 2 : ℤ) - (lo2 : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  push_cast; linarith

private lemma sum_Icc_9_1 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 1, f i = f 1 := by simp
private lemma sum_Icc_9_2 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  have : Finset.Icc 1 2 = {1, 2} := by decide
  rw [this]; simp
private lemma sum_Icc_9_3 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  have : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [this]; simp; omega
private lemma sum_Icc_9_4 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  have : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [this]; simp; omega

private lemma halfHorizonDP_9_local (l r : ℕ → ℕ) (hba : r 1 ≤ l 1) :
    halfHorizonDP 9 l r =
      let dp7 := max (l 1 * r 1 + r 2) (l 1 * l 1 + l 2)
      let dp6 := max (dp7 * r 1 + l 1 * r 2 + r 3) (dp7 * l 1 + l 1 * l 2 + l 3)
      let dp5 := max (dp6 * r 1 + dp7 * r 2 + l 1 * r 3 + r 4)
                     (dp6 * l 1 + dp7 * l 2 + l 1 * l 3 + l 4)
      dp5 * (l 1 * r 4 + l 2 * r 3 + l 3 * r 2 + l 4 * r 1) +
      dp6 * (l 2 * r 4 + l 3 * r 3 + l 4 * r 2) +
      dp7 * (l 3 * r 4 + l 4 * r 3) +
      l 1 * (l 4 * r 4) := by
  dsimp only
  set dp7 := max (l 1 * r 1 + r 2) (l 1 * l 1 + l 2)
  set dp6 := max (dp7 * r 1 + l 1 * r 2 + r 3) (dp7 * l 1 + l 1 * l 2 + l 3)
  set dp5 := max (dp6 * r 1 + dp7 * r 2 + l 1 * r 3 + r 4)
                 (dp6 * l 1 + dp7 * l 2 + l 1 * l 3 + l 4)
  have hW0 : halfHorizonWeight l r 0 = 1 := rfl
  have hW1 : halfHorizonWeight l r 1 = l 1 := by
    rw [halfHorizonWeight_succ l r 0]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_9_1, sum_Icc_9_1]
    simp only [Nat.sub_self, hW0, Nat.one_mul]
    exact Nat.max_eq_right hba
  have hW2 : halfHorizonWeight l r 2 = dp7 := by
    rw [halfHorizonWeight_succ l r 1]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_9_2, sum_Icc_9_2]
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_self, hW1, hW0, Nat.one_mul]
    rfl
  have hW3 : halfHorizonWeight l r 3 = dp6 := by
    rw [halfHorizonWeight_succ l r 2]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_9_3, sum_Icc_9_3]
    simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hW2, hW1, hW0,
      Nat.one_mul]
    rfl
  have hW4 : halfHorizonWeight l r 4 = dp5 := by
    rw [halfHorizonWeight_succ l r 3]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_9_4, sum_Icc_9_4]
    simp only [show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      Nat.sub_self, hW3, hW2, hW1, hW0, Nat.one_mul]
    rfl
  unfold halfHorizonDP
  have hset : Finset.Icc (9 / 2 + 1) 9 = {5, 6, 7, 8, 9} := by decide
  rw [hset]
  simp only [Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9} : Finset ℕ)),
    Finset.sum_singleton]
  simp only [show 9 - 5 = 4 by rfl, show 9 - 6 = 3 by rfl, show 9 - 7 = 2 by rfl,
    show 9 - 8 = 1 by rfl, Nat.sub_self, hW4, hW3, hW2, hW1, hW0]
  have hb5 : halfHorizonBase 9 l r 5 = l 1 * r 4 + l 2 * r 3 + l 3 * r 2 + l 4 * r 1 := by
    unfold halfHorizonBase
    have : Finset.Icc (5 - 9 / 2) (min (9 / 2) (5 - 1)) = {1, 2, 3, 4} := by decide
    rw [this]; simp; ring
  have hb6 : halfHorizonBase 9 l r 6 = l 2 * r 4 + l 3 * r 3 + l 4 * r 2 := by
    unfold halfHorizonBase
    have : Finset.Icc (6 - 9 / 2) (min (9 / 2) (6 - 1)) = {2, 3, 4} := by decide
    rw [this]; simp; ring
  have hb7 : halfHorizonBase 9 l r 7 = l 3 * r 4 + l 4 * r 3 := by
    unfold halfHorizonBase
    have : Finset.Icc (7 - 9 / 2) (min (9 / 2) (7 - 1)) = {3, 4} := by decide
    rw [this]; simp
  have hb8 : halfHorizonBase 9 l r 8 = l 4 * r 4 := by
    unfold halfHorizonBase
    have : Finset.Icc (8 - 9 / 2) (min (9 / 2) (8 - 1)) = {4} := by decide
    rw [this]; simp
  have hb9 : halfHorizonBase 9 l r 9 = 0 := by
    unfold halfHorizonBase
    have : Finset.Icc (9 - 9 / 2) (min (9 / 2) (9 - 1)) = ∅ := by decide
    rw [this]; simp
  rw [hb5, hb6, hb7, hb8, hb9]
  ring

private def ubBox9PureNat (a b lo2 hi2 lo3 hi3 : ℕ) : ℕ :=
  strictNat (a * b) fun w2 =>
  strictNat (w2 - lo2) fun r2_hi =>
  strictNat (a * w2 - (a - b) * lo2) fun w3_hi =>
  strictNat (w3_hi - lo3) fun r3_hi =>
  strictNat (maxQuadNat 1 w2 0 0 0 lo2 hi2) fun l2r2_hi =>
  strictNat (a * w3_hi - (a - b) * lo3 + l2r2_hi) fun w4_hi =>
  strictNat (maxQuadNat 1 w3_hi 0 0 0 lo3 hi3) fun l3r3_hi =>
  strictNat (maxNat (a * b + r2_hi) (a * a + hi2)) fun dp7_hi =>
  strictNat (maxNat (dp7_hi * b + a * r2_hi + r3_hi) (dp7_hi * a + a * hi2 + hi3)) fun dp6_hi =>
  strictNat (dp6_hi * b + dp7_hi * r2_hi + a * r3_hi + w4_hi) fun CR_hi =>
  strictNat (dp6_hi * a + dp7_hi * hi2 + a * hi3) fun CL_hi =>
  strictNat (a * w4_hi + hi2 * r3_hi + hi3 * r2_hi) fun B5_0 =>
  strictNat (dp6_hi * (hi2 * w4_hi + l3r3_hi) + dp7_hi * (hi3 * w4_hi)) fun R0 =>
  strictNat (dp6_hi * r2_hi + dp7_hi * r3_hi + a * w4_hi) fun R1p =>
  strictNat (dp6_hi * hi2 + dp7_hi * hi3) fun R1n =>
  strictNat (maxQuadNat b (R1p + CR_hi * b) (R1n + CR_hi * a + B5_0)
    (R0 + CR_hi * B5_0) 0 0 w4_hi) fun vR =>
  strictNat (maxQuadNat (2 * a - b) (R1p + CL_hi * b + B5_0) (R1n + CL_hi * a)
    (R0 + CL_hi * B5_0) 0 0 w4_hi) fun vL =>
  maxNat vR vL

private lemma ubBox9PureNat_sound {q : ℕ} (F : FeasibleProfile q 9) (hrl : F.r 1 ≤ F.l 1)
    {lo2 hi2 lo3 hi3 : ℕ}
    (hlo2 : lo2 ≤ F.l 2) (hhi2 : F.l 2 ≤ hi2) (hhi2_w2 : hi2 ≤ F.l 1 * F.r 1)
    (hlo3 : lo3 ≤ F.l 3) (hhi3 : F.l 3 ≤ hi3)
    (hhi3_w3 : hi3 ≤ F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2) :
    F.size ≤ ubBox9PureNat (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 := by
  suffices hZ : (F.size : ℤ) ≤ (ubBox9PureNat (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 : ℤ) from
    Int.ofNat_le.mp hZ
  have hdp := profile_size_le_halfHorizonDP (by decide : 4 ≤ 9) F
  refine le_trans (Int.ofNat_le.mpr hdp) ?_
  rw [halfHorizonDP_9_local F.l F.r hrl]
  unfold ubBox9PureNat
  simp only [strictNat_eq, maxNat_eq]
  set aN : ℕ := F.l 1
  set bN : ℕ := F.r 1
  have hb_posN : 1 ≤ bN := F.r1_pos
  have hbaN : bN ≤ aN := hrl
  have h2N : F.l 2 + F.r 2 = aN * bN := feasible_step2_nat (by decide) F
  have h3N : F.l 3 + F.r 3 = aN * F.r 2 + F.l 2 * bN := feasible_step3_nat (by decide) F
  have h4N : F.l 4 + F.r 4 = aN * F.r 3 + F.l 2 * F.r 2 + F.l 3 * bN :=
    feasible_step4_nat (by decide) F
  set w2N : ℕ := aN * bN
  set r2_hiN : ℕ := w2N - lo2
  have hab_lo2 : (aN - bN) * lo2 ≤ aN * w2N :=
    Nat.mul_le_mul (Nat.sub_le aN bN) (hlo2.trans (hhi2.trans hhi2_w2))
  set w3_hiN : ℕ := aN * w2N - (aN - bN) * lo2
  set r3_hiN : ℕ := w3_hiN - lo3
  set l2r2_hiN : ℕ := maxQuadNat 1 w2N 0 0 0 lo2 hi2
  have hr2_leN : F.r 2 ≤ r2_hiN := by dsimp [r2_hiN, w2N]; omega
  have hw3_leN : F.l 3 + F.r 3 ≤ w3_hiN := by
    have hadd := feasible_w3_add_le (by decide : 4 ≤ 9) F hrl hlo2
    have hsub : (F.l 1 - F.r 1) * lo2 = F.l 1 * lo2 - F.r 1 * lo2 := Nat.sub_mul _ _ _
    have hle1 : F.r 1 * lo2 ≤ F.l 1 * lo2 := Nat.mul_le_mul_right lo2 hrl
    dsimp [w3_hiN, w2N, aN, bN]; omega
  have hr3_leN : F.r 3 ≤ r3_hiN := by dsimp [r3_hiN]; omega
  have hl2r2_leN : F.l 2 * F.r 2 ≤ l2r2_hiN := by
    have hZ : ((F.l 2 * F.r 2 : ℕ) : ℤ) ≤ (l2r2_hiN : ℤ) := by
      have hr2Z : (F.r 2 : ℤ) = (w2N : ℤ) - (F.l 2 : ℤ) := by omega
      have heq : ((F.l 2 * F.r 2 : ℕ) : ℤ) =
          evalQuadInt (-(1 : ℤ)) ((w2N : ℤ) - (0 : ℤ)) ((0 : ℤ) - (0 : ℤ)) (F.l 2 : ℤ) := by
        unfold evalQuadInt; push_cast; rw [hr2Z]; ring
      rw [heq]
      exact le_maxQuadNat (le_refl 1) (Int.ofNat_le.mpr hlo2) (Int.ofNat_le.mpr hhi2)
    exact Int.ofNat_le.mp hZ
  have hab_lo3 : (aN - bN) * lo3 ≤ aN * w3_hiN :=
    Nat.mul_le_mul (Nat.sub_le aN bN) (hlo3.trans (hhi3.trans hhi3_w3))
  set w4_hiN : ℕ := aN * w3_hiN - (aN - bN) * lo3 + l2r2_hiN
  have hw4_leN : F.l 4 + F.r 4 ≤ w4_hiN := by
    have hZ : ((F.l 4 + F.r 4 : ℕ) : ℤ) ≤ (w4_hiN : ℤ) := by
      dsimp [w4_hiN]
      push_cast [Nat.cast_sub hab_lo3, Nat.cast_sub hbaN]
      have h4Z : (F.l 4 : ℤ) + (F.r 4 : ℤ) =
          (aN : ℤ) * ((F.l 3 : ℤ) + (F.r 3 : ℤ)) - ((aN : ℤ) - (bN : ℤ)) * (F.l 3 : ℤ) +
            ((F.l 2 * F.r 2 : ℕ) : ℤ) := by
        have h := congrArg Int.ofNat h4N
        push_cast at h ⊢; linarith
      rw [h4Z]
      exact add_le_add
        (sub_le_sub (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hw3_leN) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hlo3) (by omega)))
        (Int.ofNat_le.mpr hl2r2_leN)
    exact Int.ofNat_le.mp hZ
  set l3r3_hiN : ℕ := maxQuadNat 1 w3_hiN 0 0 0 lo3 hi3
  have hl3r3_leN : F.l 3 * F.r 3 ≤ l3r3_hiN := by
    have hZ : ((F.l 3 * F.r 3 : ℕ) : ℤ) ≤ (l3r3_hiN : ℤ) := by
      have h1 : (F.l 3 : ℤ) * (F.r 3 : ℤ) ≤ (F.l 3 : ℤ) * ((w3_hiN : ℤ) - (F.l 3 : ℤ)) :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
      have h2 : (F.l 3 : ℤ) * ((w3_hiN : ℤ) - (F.l 3 : ℤ)) =
          evalQuadInt (-(1 : ℤ)) ((w3_hiN : ℤ) - (0 : ℤ)) ((0 : ℤ) - (0 : ℤ)) (F.l 3 : ℤ) := by
        unfold evalQuadInt; ring
      push_cast
      exact h1.trans (h2 ▸ le_maxQuadNat (le_refl 1) (Int.ofNat_le.mpr hlo3) (Int.ofNat_le.mpr hhi3))
    exact Int.ofNat_le.mp hZ
  set dp7_nat : ℕ := max (aN * bN + F.r 2) (aN * aN + F.l 2)
  set dp6_nat : ℕ := max (dp7_nat * bN + aN * F.r 2 + F.r 3)
                         (dp7_nat * aN + aN * F.l 2 + F.l 3)
  set dp5_nat : ℕ := max (dp6_nat * bN + dp7_nat * F.r 2 + aN * F.r 3 + F.r 4)
                         (dp6_nat * aN + dp7_nat * F.l 2 + aN * F.l 3 + F.l 4)
  set dp7_hi : ℕ := max (aN * bN + r2_hiN) (aN * aN + hi2)
  set dp6_hi : ℕ := max (dp7_hi * bN + aN * r2_hiN + r3_hiN) (dp7_hi * aN + aN * hi2 + hi3)
  have hdp7_le : dp7_nat ≤ dp7_hi :=
    max_le_max (Nat.add_le_add_left hr2_leN _) (Nat.add_le_add_left hhi2 _)
  have hdp6_le : dp6_nat ≤ dp6_hi :=
    max_le_max
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right bN hdp7_le)
        (Nat.mul_le_mul_left aN hr2_leN)) hr3_leN)
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right aN hdp7_le)
        (Nat.mul_le_mul_left aN hhi2)) hhi3)
  set CR_hi : ℕ := dp6_hi * bN + dp7_hi * r2_hiN + aN * r3_hiN + w4_hiN
  set CL_hi : ℕ := dp6_hi * aN + dp7_hi * hi2 + aN * hi3
  have hdp5_le : (dp5_nat : ℤ) ≤ max ((CR_hi : ℤ) - (F.l 4 : ℤ)) ((CL_hi : ℤ) + (F.l 4 : ℤ)) := by
    rw [Nat.cast_max]
    refine max_le_max ?_ ?_
    · have h1 : dp6_nat * bN + dp7_nat * F.r 2 + aN * F.r 3 ≤
          dp6_hi * bN + dp7_hi * r2_hiN + aN * r3_hiN :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right bN hdp6_le)
          (Nat.mul_le_mul hdp7_le hr2_leN)) (Nat.mul_le_mul_left aN hr3_leN)
      have h1Z := Int.ofNat_le.mpr h1
      have h4Z := Int.ofNat_le.mpr hw4_leN
      dsimp [CR_hi]; push_cast at h1Z h4Z ⊢; linarith
    · have h1 : dp6_nat * aN + dp7_nat * F.l 2 + aN * F.l 3 + F.l 4 ≤ CL_hi + F.l 4 :=
        Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right aN hdp6_le)
            (Nat.mul_le_mul hdp7_le hhi2)) (Nat.mul_le_mul_left aN hhi3)) _
      exact_mod_cast h1
  set B5_0 : ℕ := aN * w4_hiN + hi2 * r3_hiN + hi3 * r2_hiN
  have hb5_le : ((aN * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * bN : ℕ) : ℤ) ≤
      (B5_0 : ℤ) + ((bN : ℤ) - (aN : ℤ)) * (F.l 4 : ℤ) := by
    have h1 : F.l 2 * F.r 3 + F.l 3 * F.r 2 ≤ hi2 * r3_hiN + hi3 * r2_hiN :=
      Nat.add_le_add (Nat.mul_le_mul hhi2 hr3_leN) (Nat.mul_le_mul hhi3 hr2_leN)
    have hr4_le : (F.r 4 : ℤ) ≤ (w4_hiN : ℤ) - (F.l 4 : ℤ) := by omega
    have hm4 : (aN : ℤ) * (F.r 4 : ℤ) ≤ (aN : ℤ) * ((w4_hiN : ℤ) - (F.l 4 : ℤ)) :=
      mul_le_mul_of_nonneg_left hr4_le (Nat.cast_nonneg _)
    have h1Z := Int.ofNat_le.mpr h1
    dsimp [B5_0]; push_cast at h1Z ⊢; linarith
  have hterm5 : ((dp5_nat * (aN * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * bN) : ℕ) : ℤ) ≤
      max ((CR_hi : ℤ) - (F.l 4 : ℤ)) ((CL_hi : ℤ) + (F.l 4 : ℤ)) *
        ((B5_0 : ℤ) + ((bN : ℤ) - (aN : ℤ)) * (F.l 4 : ℤ)) := by
    push_cast
    exact mul_le_mul hdp5_le hb5_le (by positivity)
      (le_trans (by positivity : (0 : ℤ) ≤ (CL_hi : ℤ) + (F.l 4 : ℤ)) (le_max_right _ _))
  set R0 : ℕ := dp6_hi * (hi2 * w4_hiN + l3r3_hiN) + dp7_hi * (hi3 * w4_hiN)
  set R1p : ℕ := dp6_hi * r2_hiN + dp7_hi * r3_hiN + aN * w4_hiN
  set R1n : ℕ := dp6_hi * hi2 + dp7_hi * hi3
  have hrest : ((dp6_nat * (F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2) +
      dp7_nat * (F.l 3 * F.r 4 + F.l 4 * F.r 3) + aN * (F.l 4 * F.r 4) : ℕ) : ℤ) ≤
      (R0 : ℤ) + ((R1p : ℤ) - (R1n : ℤ)) * (F.l 4 : ℤ) -
        (aN : ℤ) * (F.l 4 : ℤ) * (F.l 4 : ℤ) := by
    have hr4_le : (F.r 4 : ℤ) ≤ (w4_hiN : ℤ) - (F.l 4 : ℤ) := by omega
    have hb6 : ((F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2 : ℕ) : ℤ) ≤
        (hi2 : ℤ) * ((w4_hiN : ℤ) - (F.l 4 : ℤ)) + (l3r3_hiN : ℤ) + (F.l 4 : ℤ) * (r2_hiN : ℤ) := by
      push_cast
      exact add_le_add
        (add_le_add (mul_le_mul (Int.ofNat_le.mpr hhi2) hr4_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Int.ofNat_le.mpr hl3r3_leN))
        (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hr2_leN) (Nat.cast_nonneg _))
    have hb7 : ((F.l 3 * F.r 4 + F.l 4 * F.r 3 : ℕ) : ℤ) ≤
        (hi3 : ℤ) * ((w4_hiN : ℤ) - (F.l 4 : ℤ)) + (F.l 4 : ℤ) * (r3_hiN : ℤ) := by
      push_cast
      exact add_le_add
        (mul_le_mul (Int.ofNat_le.mpr hhi3) hr4_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hr3_leN) (Nat.cast_nonneg _))
    have hb8 : ((F.l 4 * F.r 4 : ℕ) : ℤ) ≤ (F.l 4 : ℤ) * ((w4_hiN : ℤ) - (F.l 4 : ℤ)) := by
      push_cast; exact mul_le_mul_of_nonneg_left hr4_le (Nat.cast_nonneg _)
    have hm6 := mul_le_mul (Int.ofNat_le.mpr hdp6_le) hb6 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hm7 := mul_le_mul (Int.ofNat_le.mpr hdp7_le) hb7 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hm8 := mul_le_mul_of_nonneg_left hb8 (Nat.cast_nonneg aN)
    calc
      ((dp6_nat * (F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2) +
          dp7_nat * (F.l 3 * F.r 4 + F.l 4 * F.r 3) + aN * (F.l 4 * F.r 4) : ℕ) : ℤ)
        = (dp6_nat : ℤ) * ((F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2 : ℕ) : ℤ) +
            (dp7_nat : ℤ) * ((F.l 3 * F.r 4 + F.l 4 * F.r 3 : ℕ) : ℤ) +
            (aN : ℤ) * ((F.l 4 * F.r 4 : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      _ ≤ (dp6_hi : ℤ) * ((hi2 : ℤ) * ((w4_hiN : ℤ) - (F.l 4 : ℤ)) + (l3r3_hiN : ℤ) +
              (F.l 4 : ℤ) * (r2_hiN : ℤ)) +
            (dp7_hi : ℤ) * ((hi3 : ℤ) * ((w4_hiN : ℤ) - (F.l 4 : ℤ)) +
              (F.l 4 : ℤ) * (r3_hiN : ℤ)) +
            (aN : ℤ) * ((F.l 4 : ℤ) * ((w4_hiN : ℤ) - (F.l 4 : ℤ))) :=
          add_le_add (add_le_add hm6 hm7) hm8
      _ = (R0 : ℤ) + ((R1p : ℤ) - (R1n : ℤ)) * (F.l 4 : ℤ) -
            (aN : ℤ) * (F.l 4 : ℤ) * (F.l 4 : ℤ) := by
          dsimp [R0, R1p, R1n]; ring
  have htot : ((dp5_nat * (aN * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * bN) +
      dp6_nat * (F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2) +
      dp7_nat * (F.l 3 * F.r 4 + F.l 4 * F.r 3) + aN * (F.l 4 * F.r 4) : ℕ) : ℤ) ≤
      max ((CR_hi : ℤ) - (F.l 4 : ℤ)) ((CL_hi : ℤ) + (F.l 4 : ℤ)) *
        ((B5_0 : ℤ) + ((bN : ℤ) - (aN : ℤ)) * (F.l 4 : ℤ)) +
      ((R0 : ℤ) + ((R1p : ℤ) - (R1n : ℤ)) * (F.l 4 : ℤ) -
        (aN : ℤ) * (F.l 4 : ℤ) * (F.l 4 : ℤ)) := by
    have hadd := add_le_add hterm5 hrest
    simpa only [Nat.cast_add, add_assoc] using hadd
  refine le_trans htot ?_
  rw [Nat.cast_max]
  have hl4_hi : (F.l 4 : ℤ) ≤ (w4_hiN : ℤ) := Int.ofNat_le.mpr (by omega)
  by_cases hbr : (CL_hi : ℤ) + (F.l 4 : ℤ) ≤ (CR_hi : ℤ) - (F.l 4 : ℤ)
  · rw [max_eq_left hbr]
    refine le_trans ?_ (le_max_left _ _)
    have hid : ((CR_hi : ℤ) - (F.l 4 : ℤ)) * ((B5_0 : ℤ) + ((bN : ℤ) - (aN : ℤ)) * (F.l 4 : ℤ)) +
        ((R0 : ℤ) + ((R1p : ℤ) - (R1n : ℤ)) * (F.l 4 : ℤ) -
          (aN : ℤ) * (F.l 4 : ℤ) * (F.l 4 : ℤ)) =
        evalQuadInt (-(bN : ℤ)) (((R1p + CR_hi * bN : ℕ) : ℤ) - ((R1n + CR_hi * aN + B5_0 : ℕ) : ℤ))
          (((R0 + CR_hi * B5_0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (F.l 4 : ℤ) := by
      unfold evalQuadInt; push_cast; ring
    rw [hid]
    exact le_maxQuadNat hb_posN (Nat.cast_nonneg _) hl4_hi
  · rw [max_eq_right (by omega)]
    refine le_trans ?_ (le_max_right _ _)
    have h2ab : bN ≤ 2 * aN := by omega
    have hid : ((CL_hi : ℤ) + (F.l 4 : ℤ)) * ((B5_0 : ℤ) + ((bN : ℤ) - (aN : ℤ)) * (F.l 4 : ℤ)) +
        ((R0 : ℤ) + ((R1p : ℤ) - (R1n : ℤ)) * (F.l 4 : ℤ) -
          (aN : ℤ) * (F.l 4 : ℤ) * (F.l 4 : ℤ)) =
        evalQuadInt (-((2 * aN - bN : ℕ) : ℤ))
          (((R1p + CL_hi * bN + B5_0 : ℕ) : ℤ) - ((R1n + CL_hi * aN : ℕ) : ℤ))
          (((R0 + CL_hi * B5_0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) (F.l 4 : ℤ) := by
      unfold evalQuadInt; push_cast [Nat.cast_sub h2ab]; ring
    rw [hid]
    exact le_maxQuadNat (by omega) (Nat.cast_nonneg _) hl4_hi

private def classify9Nat (a b target lo2 hi2 lo3 hi3 : ℕ) : ℕ :=
  strictNat (a * b) fun w2 =>
  cond (Nat.ble (w2 + 1) lo2 || Nat.ble (hi2 + 1) lo2) 0 <|
  cond (Nat.ble (a * w2 + b * lo2 + 1) (a * lo2 + lo3)) 0 <|
  strictNat (a * w2 + b * lo2 - a * lo2) fun w3_hi =>
  cond (Nat.ble (hi3 + 1) lo3) 0 <|
  cond (Nat.ble (ubBox9PureNat a b lo2 hi2 lo3 hi3) target) 0 <|
  let d2 := hi2 - lo2
  let d3 := hi3 - lo3
  cond (Nat.ble 1 d2 && Nat.ble (d3 * maxNat 1 w2) (d2 * maxNat 1 w3_hi)) 1 <|
  cond (Nat.ble 1 d3) 2 3

private def verifyTree9PureNat (depth a b target lo2 hi2_in lo3 hi3_in : ℕ) : Bool :=
  match depth with
  | 0 =>
      let w2 := a * b
      let hi2 := minNat hi2_in w2
      let w3_hi := a * w2 + b * lo2 - a * lo2
      let hi3 := minNat hi3_in w3_hi
      Nat.beq (classify9Nat a b target lo2 hi2 lo3 hi3) 0
  | d + 1 =>
      strictNat (minNat hi2_in (a * b)) fun hi2 =>
      strictNat (minNat hi3_in (a * (a * b) + b * lo2 - a * lo2)) fun hi3 =>
      strictNat (classify9Nat a b target lo2 hi2 lo3 hi3) fun tag =>
      cond (Nat.beq tag 0) true <|
      cond (Nat.beq tag 1)
        (strictNat ((lo2 + hi2) / 2) fun mid =>
         verifyTree9PureNat d a b target lo2 mid lo3 hi3 &&
         verifyTree9PureNat d a b target (mid + 1) hi2 lo3 hi3) <|
      cond (Nat.beq tag 2)
        (strictNat ((lo3 + hi3) / 2) fun mid =>
         verifyTree9PureNat d a b target lo2 hi2 lo3 mid &&
         verifyTree9PureNat d a b target lo2 hi2 (mid + 1) hi3)
        false
termination_by structural depth

private lemma classify9Nat_zero_sound {q : ℕ} (F : FeasibleProfile q 9) (hrl : F.r 1 ≤ F.l 1)
    {target lo2 hi2 lo3 hi3 : ℕ}
    (hlo2 : lo2 ≤ F.l 2) (hhi2 : F.l 2 ≤ hi2) (hhi2_w2 : hi2 ≤ F.l 1 * F.r 1)
    (hlo3 : lo3 ≤ F.l 3) (hhi3 : F.l 3 ≤ hi3)
    (hhi3_w3 : hi3 ≤ F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2)
    (hcls : classify9Nat (F.l 1) (F.r 1) target lo2 hi2 lo3 hi3 = 0) :
    F.size ≤ target := by
  unfold classify9Nat at hcls
  simp only [strictNat_eq] at hcls
  have hw2 := feasible_step2_nat (by decide : 3 ≤ 9) F
  have hw3_add := feasible_w3_add_le (by decide : 4 ≤ 9) F hrl hlo2
  have hc1 : (Nat.ble (F.l 1 * F.r 1 + 1) lo2 || Nat.ble (hi2 + 1) lo2) = false := by
    cases hb1 : Nat.ble (F.l 1 * F.r 1 + 1) lo2 <;> cases hb2 : Nat.ble (hi2 + 1) lo2 <;>
      simp_all [Nat.ble_eq] <;> omega
  rw [hc1, Bool.cond_false] at hcls
  have hc2 : Nat.ble (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 + 1) (F.l 1 * lo2 + lo3) = false := by
    cases hb : Nat.ble (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 + 1) (F.l 1 * lo2 + lo3)
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hc2, Bool.cond_false] at hcls
  have hc3 : Nat.ble (hi3 + 1) lo3 = false := by
    cases hb : Nat.ble (hi3 + 1) lo3
    · rfl
    · exfalso; have := Nat.ble_eq.mp hb; omega
  rw [hc3, Bool.cond_false] at hcls
  generalize hub_var : Nat.ble (ubBox9PureNat (F.l 1) (F.r 1) lo2 hi2 lo3 hi3) target = ub_b at hcls
  cases ub_b
  · rw [Bool.cond_false] at hcls
    generalize hbA : (Nat.ble 1 (hi2 - lo2) &&
      Nat.ble ((hi3 - lo3) * maxNat 1 (F.l 1 * F.r 1))
        ((hi2 - lo2) * maxNat 1 (F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2))) = bA at hcls
    generalize hbB : Nat.ble 1 (hi3 - lo3) = bB at hcls
    cases bA <;> cases bB <;> simp only [Bool.cond_true, Bool.cond_false] at hcls <;> omega
  · have hub' : ubBox9PureNat (F.l 1) (F.r 1) lo2 hi2 lo3 hi3 ≤ target := Nat.ble_eq.mp hub_var
    have hw3_eq : F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2 =
        F.l 1 * (F.l 1 * F.r 1) - (F.l 1 - F.r 1) * lo2 := by
      have hsub : (F.l 1 - F.r 1) * lo2 = F.l 1 * lo2 - F.r 1 * lo2 := Nat.sub_mul _ _ _
      have hle1 : F.r 1 * lo2 ≤ F.l 1 * lo2 := Nat.mul_le_mul_right lo2 hrl
      omega
    rw [hw3_eq] at hhi3_w3
    exact (ubBox9PureNat_sound F hrl hlo2 hhi2 hhi2_w2 hlo3 hhi3 hhi3_w3).trans hub'

private lemma verifyTree9PureNat_sound {q : ℕ} (F : FeasibleProfile q 9) (hrl : F.r 1 ≤ F.l 1) :
    ∀ {depth target lo2 hi2_in lo3 hi3_in : ℕ},
      verifyTree9PureNat depth (F.l 1) (F.r 1) target lo2 hi2_in lo3 hi3_in = true →
      lo2 ≤ F.l 2 → F.l 2 ≤ hi2_in → lo3 ≤ F.l 3 → F.l 3 ≤ hi3_in →
      F.size ≤ target
  | 0, target, lo2, hi2_in, lo3, hi3_in, hchk, hlo2, hhi2_in, hlo3, hhi3_in => by
      unfold verifyTree9PureNat at hchk
      simp only [minNat_eq, Nat.beq_eq] at hchk
      have hw2 : F.l 2 ≤ F.l 1 * F.r 1 := by
        have h := feasible_step2_nat (by decide : 3 ≤ 9) F; omega
      have hw3 : F.l 3 ≤ F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2 := by
        have hadd := feasible_w3_add_le (by decide : 4 ≤ 9) F hrl hlo2; omega
      exact classify9Nat_zero_sound F hrl hlo2 (le_min hhi2_in hw2) (min_le_right _ _)
        hlo3 (le_min hhi3_in hw3) (min_le_right _ _) hchk
  | d + 1, target, lo2, hi2_in, lo3, hi3_in, hchk, hlo2, hhi2_in, hlo3, hhi3_in => by
      unfold verifyTree9PureNat at hchk
      simp only [strictNat_eq, minNat_eq] at hchk
      set hi2 := min hi2_in (F.l 1 * F.r 1)
      set w3_hi := F.l 1 * (F.l 1 * F.r 1) + F.r 1 * lo2 - F.l 1 * lo2
      set hi3 := min hi3_in w3_hi
      have hw2 : F.l 2 ≤ F.l 1 * F.r 1 := by
        have h := feasible_step2_nat (by decide : 3 ≤ 9) F; omega
      have hw3 : F.l 3 ≤ w3_hi := by
        have hadd := feasible_w3_add_le (by decide : 4 ≤ 9) F hrl hlo2
        dsimp [w3_hi]; omega
      have hhi2 : F.l 2 ≤ hi2 := le_min hhi2_in hw2
      have hhi3 : F.l 3 ≤ hi3 := le_min hhi3_in hw3
      set tag := classify9Nat (F.l 1) (F.r 1) target lo2 hi2 lo3 hi3
      generalize ht0 : Nat.beq tag 0 = b0 at hchk
      cases b0
      · rw [Bool.cond_false] at hchk
        generalize ht1 : Nat.beq tag 1 = b1 at hchk
        cases b1
        · rw [Bool.cond_false] at hchk
          generalize ht2 : Nat.beq tag 2 = b2 at hchk
          cases b2
          · rw [Bool.cond_false] at hchk
            exact False.elim (Bool.false_ne_true hchk)
          · rw [Bool.cond_true, Bool.and_eq_true] at hchk
            by_cases hmid : F.l 3 ≤ (lo3 + hi3) / 2
            · exact verifyTree9PureNat_sound F hrl hchk.1 hlo2 hhi2 hlo3 hmid
            · exact verifyTree9PureNat_sound F hrl hchk.2 hlo2 hhi2 (by omega) hhi3
        · rw [Bool.cond_true, Bool.and_eq_true] at hchk
          by_cases hmid : F.l 2 ≤ (lo2 + hi2) / 2
          · exact verifyTree9PureNat_sound F hrl hchk.1 hlo2 hmid hlo3 hhi3
          · exact verifyTree9PureNat_sound F hrl hchk.2 (by omega) hhi2 hlo3 hhi3
      · have htag0 : tag = 0 := Nat.beq_eq.mp ht0
        exact classify9Nat_zero_sound F hrl hlo2 hhi2 (min_le_right _ _)
          hlo3 hhi3 (min_le_right _ _) htag0

private def checkRange9PureNat (q target : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | b, cnt + 1 =>
      let a := q - b
      let w2 := a * b
      verifyTree9PureNat 22 a b target 0 w2 0 (a * w2) &&
      checkRange9PureNat q target (b + 1) cnt

private lemma checkRange9PureNat_mem {q target : ℕ} :
    ∀ {b0 cnt b : ℕ},
      checkRange9PureNat q target b0 cnt = true →
      b0 ≤ b → b < b0 + cnt →
      verifyTree9PureNat 22 (q - b) b target 0 ((q - b) * b) 0 ((q - b) * ((q - b) * b)) = true
  | _, 0, _, _, h1, h2 => by omega
  | b0, cnt + 1, b, hchk, hlo, hhi => by
      unfold checkRange9PureNat at hchk
      rw [Bool.and_eq_true] at hchk
      by_cases heq : b = b0
      · subst heq; exact hchk.1
      · exact checkRange9PureNat_mem hchk.2 (by omega) (by omega)

private def checkAll9PureNat (q target : ℕ) : Bool :=
  let bMin := q / 8 + 1
  checkRange9PureNat q target bMin (q / 2 + 1 - bMin)

private lemma maxNonOverlappingCard_9_le_of_checkAll {q target : ℕ}
    (hq : 2 ≤ q) (hB : blackburnBound 9 q ≤ target)
    (hchk : checkAll9PureNat q target = true) :
    maxNonOverlappingCard q 9 ≤ target := by
  apply maxNonOverlappingCard_le_of_profile_bound hq (by decide : 2 ≤ 9)
  intro F hrl
  by_cases hskew : (9 - 2) * F.r 1 ≤ F.l 1
  · exact (profile_size_le_blackburnBound_of_skewed (by decide : 3 ≤ 9) F hskew).trans hB
  · have hsum := F.level1_sum
    have hb_lo : q / 8 + 1 ≤ F.r 1 := by omega
    have hb_hi : F.r 1 ≤ q / 2 := by omega
    have htree := checkRange9PureNat_mem hchk hb_lo (by omega)
    have ha_eq : q - F.r 1 = F.l 1 := by omega
    rw [ha_eq] at htree
    have hl2_le : F.l 2 ≤ F.l 1 * F.r 1 := by
      have h := feasible_step2_nat (by decide : 3 ≤ 9) F; omega
    have hl3_le : F.l 3 ≤ F.l 1 * (F.l 1 * F.r 1) := by
      have hadd := feasible_w3_add_le (by decide : 4 ≤ 9) F hrl (Nat.zero_le (F.l 2))
      omega
    exact verifyTree9PureNat_sound F hrl htree (Nat.zero_le _) hl2_le (Nat.zero_le _) hl3_le

/-! ### 4. Parallel Pure-Kernel `rfl` Certificates and Complete `n = 9` Classification -/

private lemma cert9_q2 : checkAll9PureNat 2 (exactMaxCard9 2) = true := rfl
private lemma cert9_q3 : checkAll9PureNat 3 (exactMaxCard9 3) = true := rfl
private lemma cert9_q4 : checkAll9PureNat 4 (exactMaxCard9 4) = true := rfl
private lemma cert9_q5 : checkAll9PureNat 5 (exactMaxCard9 5) = true := rfl
private lemma cert9_q6 : checkAll9PureNat 6 (exactMaxCard9 6) = true := rfl
private lemma cert9_q7 : checkAll9PureNat 7 (exactMaxCard9 7) = true := rfl
private lemma cert9_q11 : checkAll9PureNat 11 (exactMaxCard9 11) = true := rfl
private lemma cert9_q12 : checkAll9PureNat 12 (exactMaxCard9 12) = true := rfl
private lemma cert9_q13 : checkAll9PureNat 13 (exactMaxCard9 13) = true := rfl
private lemma cert9_q14 : checkAll9PureNat 14 (exactMaxCard9 14) = true := rfl
private lemma cert9_q15 : checkAll9PureNat 15 (exactMaxCard9 15) = true := rfl
private lemma cert9_q21 : checkAll9PureNat 21 (exactMaxCard9 21) = true := rfl
private lemma cert9_q22 : checkAll9PureNat 22 (exactMaxCard9 22) = true := rfl
private lemma cert9_q23 : checkAll9PureNat 23 (exactMaxCard9 23) = true := rfl

private lemma maxNonOverlappingCard_le_exactMaxCard9 {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 9 ≤ exactMaxCard9 q := by
  by_cases h24 : 24 ≤ q
  · rw [exactMaxCard9_of_ge_24 h24]
    have hth : blackburnThreshold 9 ≤ q := by
      have : blackburnThreshold 9 = 24 := by decide
      omega
    exact le_of_eq (exact_blackburn_threshold (by decide : 2 ≤ 9) hth)
  · have hlt24 : q < 24 := lt_of_not_ge h24
    interval_cases q
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q2
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q3
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q4
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q5
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q6
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q7
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 9) (b := 1) (by decide) (le_refl 1) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 9) (b := 1) (by decide) (le_refl 1) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 9) (b := 1) (by decide) (le_refl 1) (by decide) (by decide) (by decide)).2
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q11
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q12
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q13
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q14
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q15
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 9) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 9) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 9) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 9) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact le_of_eq (maxNonOverlappingCard_eq_blackburnBound_of_plateau
        (n := 9) (b := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).2
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q21
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q22
    · exact maxNonOverlappingCard_9_le_of_checkAll hq (by decide) cert9_q23

/-- **Exact All-Alphabet Classification of `S_9(q)`**:
for every alphabet size `q ≥ 2`, `maxNonOverlappingCard q 9 = exactMaxCard9 q`. -/
theorem maxNonOverlappingCard_9_eq {q : ℕ} (hq : 2 ≤ q) :
    maxNonOverlappingCard q 9 = exactMaxCard9 q :=
  le_antisymm (maxNonOverlappingCard_le_exactMaxCard9 hq)
    (exactMaxCard9_le_maxNonOverlappingCard hq)

/-- **Characterization of All Exceptional Alphabets at `n = 9`** (Chee Open Problem 2 at `n = 9`):
for every `q ≥ 2`, `B_9(q) < S_9(q)` iff `q ∈ {2, 3, 4, 5, 6, 7, 13, 14, 15, 23}`. -/
theorem maxNonOverlappingCard_9_gt_blackburnBound_iff {q : ℕ} (hq : 2 ≤ q) :
    blackburnBound 9 q < maxNonOverlappingCard q 9 ↔
      q ∈ ({2, 3, 4, 5, 6, 7, 13, 14, 15, 23} : Finset ℕ) := by
  rw [maxNonOverlappingCard_9_eq hq]
  by_cases h24 : 24 ≤ q
  · rw [exactMaxCard9_of_ge_24 h24]
    simp only [lt_self_iff_false, false_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hlt24 : q < 24 := lt_of_not_ge h24
    interval_cases q <;> decide

/-- Explicit multi-band identification of `exceptionalAlphabets 9`. -/
theorem exceptionalAlphabets_9_eq :
    exceptionalAlphabets 9 = {2, 3, 4, 5, 6, 7, 13, 14, 15, 23} := by
  ext q
  by_cases hq : 2 ≤ q
  · exact (mem_exceptionalAlphabets_iff (by decide : 2 ≤ 9) hq).trans
      (maxNonOverlappingCard_9_gt_blackburnBound_iff hq)
  · constructor
    · intro hmem
      unfold exceptionalAlphabets at hmem
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
      omega
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

end TruthMines.NonOverlappingCodes
