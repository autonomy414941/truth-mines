module

public import TruthMines.Results.ZarembaFourPowers.PairEngine


set_option autoImplicit false

/-!
# Base Continuant-Pair Certificates for Powers of `6` and `10` at Bound `4`

Kernel-verified (`rfl`) base `HalfPair4` and single-word certificates closing the dyadic shells
`TwoOddState 3 k` (`k ∈ [10, 19]`, for `6^n`) and `TwoOddState 5 k` (`k ∈ [8, 15]`, for `10^n`
and `2 · 10^n`).
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-! ### Section 1. Powers of `6` (`p = 3`, `2 p = 6`, Shell `[10, 19]`) -/

private theorem pair4_six_5_m1 : HalfPair4 (3 * 6 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 4, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 2, 2, 1, 4, 4]) rfl

private theorem pair4_six_5_0 : HalfPair4 (6 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 1, 4, 4, 3, 1]) (v := [1, 3, 4, 3, 2, 2, 1, 3, 1, 3]) rfl

private theorem pair4_six_5_p1 : HalfPair4 (2 * 6 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 2, 1, 2, 1, 3, 1, 3]) (v := [1, 3, 4, 3, 1, 2, 4, 4, 3, 1]) rfl

private theorem pair4_six_6_m1 : HalfPair4 (3 * 6 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 2, 1, 3, 1, 3, 4, 3, 1]) (v := [1, 3, 4, 4, 4, 3, 1, 3, 1, 3]) rfl

private theorem pair4_six_6_p1 : HalfPair4 (2 * 6 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 2, 3, 1, 1, 2, 1, 2, 1, 3]) (v := [1, 3, 1, 1, 4, 3, 1, 3, 1, 1, 4, 3, 3, 1]) rfl

private theorem pair4_six_7_m1 : HalfPair4 (3 * 6 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 3, 1, 1, 2, 1, 2, 4, 1, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 4, 2, 1, 2, 2, 3]) rfl

private theorem pair4_six_7_0 : HalfPair4 (6 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 1, 4, 4, 2, 4, 3, 3, 1]) (v := [1, 2, 2, 4, 3, 4, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3]) rfl

private theorem pair4_six_7_p1 : HalfPair4 (2 * 6 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 3, 1, 2, 4, 4, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 3, 1, 3, 2, 1, 2, 1, 3, 1, 3, 1, 3, 1]) rfl

private theorem pair4_six_8_m1 : HalfPair4 (3 * 6 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 4, 4, 3, 1, 4, 4, 2, 1, 3]) (v := [1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 3, 4, 1, 2, 1, 2, 3, 1]) rfl

private theorem pair4_six_8_p1 : HalfPair4 (2 * 6 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 1, 4, 4, 4, 3, 1, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 3, 3, 3, 4, 4, 4, 1, 1, 4, 2, 4]) rfl

private theorem pair4_six_9_0 : HalfPair4 (6 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 3, 1, 3, 1, 4, 1, 3, 2, 3, 4, 4, 1, 3, 1]) (v := [1, 3, 1, 4, 4, 3, 2, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 3]) rfl

private theorem pair4_six_9_p1 : HalfPair4 (2 * 6 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 2, 3, 2, 1, 2, 2, 2, 1, 3, 1, 3, 1, 4]) (v := [1, 2, 2, 3, 4, 4, 1, 3, 1, 2, 4, 1, 4, 4, 3, 2, 2, 1]) rfl

private theorem pair4_six_12_p1 : HalfPair4 (2 * 6 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 3, 4, 1, 4, 1, 1, 3, 3, 1, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1, 1, 1, 3]) (v := [1, 3, 1, 4, 3, 1, 2, 2, 2, 1, 1, 3, 1, 3, 4, 4, 3, 2, 3, 3, 4, 2, 3, 1]) rfl

private theorem pair4_six_13_m1 : HalfPair4 (3 * 6 ^ 12) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 2, 3, 1, 4, 3, 3, 1, 3, 1, 2, 1, 2, 1, 3, 1, 4, 2, 4, 4, 4]) (v := [1, 2, 1, 2, 4, 1, 3, 2, 2, 1, 2, 1, 3, 4, 4, 3, 3, 2, 2, 1, 1, 1, 2, 1, 3, 1, 2, 1]) rfl

private theorem pair4_six_16_p1 : HalfPair4 (2 * 6 ^ 16) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 4, 1, 4, 3, 1, 2, 1, 3, 3, 4, 2, 3, 2, 2, 1, 2, 3, 2, 3, 1, 3, 4, 1, 1, 4, 1, 3, 1]) (v := [1, 3, 3, 1, 4, 3, 4, 1, 3, 3, 3, 1, 2, 1, 2, 1, 1, 1, 3, 1, 4, 2, 1, 3, 1, 3, 2, 4, 3, 1, 1, 2, 2, 3]) rfl

private theorem pair4_six_17_m1 : HalfPair4 (3 * 6 ^ 16) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 4, 3, 1, 3, 1, 2, 4, 1, 1, 3, 2, 4, 3, 1, 2, 2, 3, 3, 4, 3, 4, 1, 1, 3, 3, 1, 2, 1]) (v := [1, 3, 1, 4, 1, 3, 4, 2, 3, 2, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 3, 4, 1, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 3, 1, 3, 4]) rfl

private theorem pair4_six_18_m1 : HalfPair4 (3 * 6 ^ 17) :=
  halfPair4_of_check (w := [4, 4, 1, 4, 3, 2, 1, 2, 1, 1, 1, 2, 1, 1, 3, 1, 2, 4, 1, 1, 2, 2, 3, 2, 4, 4, 1, 3, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 4, 3, 4, 1, 2, 4, 2, 4, 1, 1, 3, 2, 1, 2, 1, 1, 4, 1, 3, 1, 1, 1, 2, 1, 4, 3, 1, 1, 4, 4, 4, 2, 4]) rfl

private theorem pair4_six_18_0 : HalfPair4 (6 ^ 18) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 1, 2, 1, 4, 3, 1, 2, 1, 3, 1, 1, 3, 2, 1, 2, 1, 3, 4, 4, 4, 1, 3, 1, 2, 4, 2, 3, 1, 1, 4, 1, 4]) (v := [1, 2, 2, 2, 1, 3, 4, 4, 1, 3, 3, 3, 1, 1, 3, 1, 2, 4, 3, 1, 2, 1, 3, 1, 2, 2, 3, 2, 1, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 1]) rfl

private theorem state_six_5 : TwoOddState 3 5 :=
  ⟨pair4_six_5_m1, pair4_six_5_0, pair4_six_5_p1⟩

private theorem state_six_7 : TwoOddState 3 7 :=
  ⟨pair4_six_7_m1, pair4_six_7_0, pair4_six_7_p1⟩

private theorem state_six_10 : TwoOddState 3 10 :=
  (state_six_5.step (m := 2) (by decide) (by decide) (by decide) (by decide) (by decide) rfl).1

private theorem state_six_11 : TwoOddState 3 11 :=
  (state_six_5.step (m := 2) (by decide) (by decide) (by decide) (by decide) (by decide) rfl).2

private theorem state_six_12 : TwoOddState 3 12 :=
  ⟨(by simpa using (pair4_six_6_m1.mul_int 2 (by decide) (by decide)) : HalfPair4 (3 * 6 ^ 11)), (by simpa using (pair4_six_6_m1.mul_int 4 (by decide) (by decide)) : HalfPair4 (6 ^ 12)), pair4_six_12_p1⟩

private theorem state_six_13 : TwoOddState 3 13 :=
  ⟨pair4_six_13_m1, (pair4_six_6_p1.mul_half 2 (by decide) (by decide) (by decide)), (by simpa using (pair4_six_6_p1.mul_int 3 (by decide) (by decide)) : HalfPair4 (2 * 6 ^ 13))⟩

private theorem state_six_14 : TwoOddState 3 14 :=
  (state_six_7.step (m := 2) (by decide) (by decide) (by decide) (by decide) (by decide) rfl).1

private theorem state_six_15 : TwoOddState 3 15 :=
  (state_six_7.step (m := 2) (by decide) (by decide) (by decide) (by decide) (by decide) rfl).2

private theorem state_six_16 : TwoOddState 3 16 :=
  ⟨(by simpa using (pair4_six_8_m1.mul_int 2 (by decide) (by decide)) : HalfPair4 (3 * 6 ^ 15)), (by simpa using (pair4_six_8_m1.mul_int 4 (by decide) (by decide)) : HalfPair4 (6 ^ 16)), pair4_six_16_p1⟩

private theorem state_six_17 : TwoOddState 3 17 :=
  ⟨pair4_six_17_m1, (pair4_six_8_p1.mul_half 2 (by decide) (by decide) (by decide)), (by simpa using (pair4_six_8_p1.mul_int 3 (by decide) (by decide)) : HalfPair4 (2 * 6 ^ 17))⟩

private theorem state_six_18 : TwoOddState 3 18 :=
  ⟨pair4_six_18_m1, pair4_six_18_0, (by simpa using (pair4_six_9_0.mul_int 2 (by decide) (by decide)) : HalfPair4 (2 * 6 ^ 18))⟩

private theorem state_six_19 : TwoOddState 3 19 :=
  ⟨(by simpa using (pair4_six_9_0.mul_int 3 (by decide) (by decide)) : HalfPair4 (3 * 6 ^ 18)), (pair4_six_9_p1.mul_half 2 (by decide) (by decide) (by decide)), (by simpa using (pair4_six_9_p1.mul_int 3 (by decide) (by decide)) : HalfPair4 (2 * 6 ^ 19))⟩

theorem twoOddState_six_all {k : ℕ} (hk : 10 ≤ k) : TwoOddState 3 k := by
  refine twoOddState_of_shell (p := 3) (m := 2) (K₀ := 10) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun n hn1 hn2 => ?_) k hk
  interval_cases n
  · exact state_six_10
  · exact state_six_11
  · exact state_six_12
  · exact state_six_13
  · exact state_six_14
  · exact state_six_15
  · exact state_six_16
  · exact state_six_17
  · exact state_six_18
  · exact state_six_19

theorem zarembaBounded_six_small {n : ℕ} (hn2 : 2 ≤ n) (hn10 : n < 10) :
    ZarembaBounded (6 ^ n) 4 := by
  interval_cases n
  · exact zarembaBounded_of_checkSingle4 (w := [3, 3, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 2, 2, 4, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 1, 1, 2, 1, 2, 2, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 3, 3, 2, 1, 1, 1, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 1, 3, 1, 1, 2, 4, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 2, 1, 3, 1, 1, 3, 1, 2, 2, 1, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 3, 1, 3, 1, 3, 1, 1, 1, 1, 1, 3, 1, 4, 3, 1, 2]) rfl

/-! ### Section 2. Powers of `10` (`p = 5`, `2 p = 10`, Shell `[8, 15]`) -/

private theorem pair4_ten_5_p1 : HalfPair4 (2 * 10 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 4, 3, 2, 4, 1, 3, 1, 4, 3, 1]) (v := [1, 3, 2, 3, 4, 1, 1, 1, 2, 2, 3, 4, 1, 3]) rfl

private theorem pair4_ten_6_m1 : HalfPair4 (5 * 10 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 3, 1, 1, 4, 1, 3, 1, 2, 4]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 3, 1, 1, 2, 2, 3, 2, 1, 2, 1]) rfl

private theorem pair4_ten_6_p1 : HalfPair4 (2 * 10 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 1, 3, 4, 1, 1, 4, 1, 1, 3, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 2, 4, 3, 1, 1, 2, 1, 1, 3, 2, 3]) rfl

private theorem pair4_ten_7_0 : HalfPair4 (10 ^ 7) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 1, 3, 1, 3, 2, 4, 3, 4, 1, 3, 3, 1, 2, 1]) (v := [1, 3, 1, 3, 1, 1, 3, 2, 3, 1, 3, 4, 1, 4, 3, 1, 3, 4]) rfl

private theorem pair4_ten_7_p1 : HalfPair4 (2 * 10 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 4, 3, 1, 3, 3, 1, 1, 1, 3, 1, 1, 3, 1, 3, 1]) (v := [1, 2, 2, 2, 2, 2, 1, 3, 1, 3, 3, 1, 3, 2, 3, 1, 1, 3, 2, 3]) rfl

private theorem pair4_ten_8_m1 : HalfPair4 (5 * 10 ^ 7) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 4, 1, 3, 3, 1, 2, 4, 4, 4, 2, 1, 3, 1, 4]) (v := [1, 3, 2, 1, 4, 3, 3, 1, 3, 2, 1, 2, 1, 3, 1, 2, 1, 2, 3, 2, 2, 1]) rfl

private theorem pair4_ten_8_0 : HalfPair4 (10 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 1, 2, 1, 3, 1, 2, 2, 3, 3, 1, 3, 3, 1, 2, 1, 2, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 1, 4, 4, 4, 1, 3, 1, 3, 3, 1, 3, 4, 3, 4]) rfl

private theorem pair4_ten_8_p1 : HalfPair4 (2 * 10 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 3, 4, 4, 1, 1, 4, 1, 3, 2, 2, 1, 1, 3, 1, 4, 4]) (v := [1, 3, 1, 3, 1, 1, 1, 4, 4, 3, 1, 1, 2, 2, 3, 1, 4, 1, 1, 3, 4, 1, 2, 1]) rfl

private theorem pair4_ten_9_m1 : HalfPair4 (5 * 10 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 1, 2, 1, 2, 2, 3, 2, 1, 3, 1, 3, 1, 3, 3, 2, 3, 1, 1, 2, 1]) (v := [1, 2, 2, 4, 3, 3, 4, 1, 3, 1, 2, 3, 2, 3, 3, 1, 3, 1, 3, 1, 1, 4]) rfl

private theorem pair4_ten_9_0 : HalfPair4 (10 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 4, 3, 4, 4, 4, 3, 1, 1, 3, 2, 4, 3, 1, 3, 1, 1, 3, 1]) (v := [1, 3, 4, 3, 4, 1, 3, 1, 2, 1, 3, 1, 3, 1, 1, 3, 1, 3, 4, 2, 3, 1, 1, 3]) rfl

private theorem pair4_ten_9_p1 : HalfPair4 (2 * 10 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 3, 2, 4, 3, 3, 4, 2, 3, 1, 4, 3, 4, 1, 2, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 1, 3, 1, 3, 4, 1, 2, 1, 2, 1, 1, 1, 3, 4, 1, 4, 3, 3, 4]) rfl

private theorem pair4_ten_10_m1 : HalfPair4 (5 * 10 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 1, 1, 4, 3, 1, 3, 1, 4, 1, 1, 3, 3, 3, 1, 1, 1, 2, 1, 1, 1, 3, 4, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3, 1, 2, 1, 3, 2, 4, 2, 3, 1, 3, 1, 3]) rfl

private theorem pair4_ten_10_0 : HalfPair4 (10 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 2, 1, 2, 4, 4, 1, 2, 2, 3, 3, 4, 3, 1, 2, 1, 2, 1, 2, 1, 1, 4]) (v := [1, 2, 2, 2, 1, 2, 4, 2, 1, 2, 1, 4, 4, 1, 3, 1, 2, 1, 2, 1, 3, 4, 3, 4, 1, 1, 2, 1]) rfl

private theorem pair4_ten_10_p1 : HalfPair4 (2 * 10 ^ 10) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 3, 2, 2, 1, 1, 3, 1, 3, 3, 1, 3, 1, 2, 1, 3, 3, 1, 1, 1, 3, 3, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 1, 4, 1, 1, 3, 3, 1, 3, 4, 4, 3, 1, 3, 2, 3, 1, 3, 4]) rfl

private theorem pair4_ten_11_m1 : HalfPair4 (5 * 10 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 4, 1, 4, 2, 3, 4, 4, 1, 3, 4, 3, 4, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1]) (v := [1, 2, 2, 2, 1, 3, 1, 2, 2, 2, 1, 1, 1, 4, 4, 3, 3, 1, 2, 1, 2, 1, 2, 1, 1, 3, 1, 1, 4, 1, 1, 3]) rfl

private theorem pair4_ten_12_p1 : HalfPair4 (2 * 10 ^ 12) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 2, 2, 3, 2, 4, 2, 3, 1, 2, 4, 1, 1, 3, 1, 3, 2, 3, 1, 3, 4, 1, 3, 4, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 1, 4, 1, 3, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 1, 3, 2, 3, 1, 3, 2, 4, 3, 3, 1, 2, 1, 2, 4]) rfl

private theorem pair4_ten_13_m1 : HalfPair4 (5 * 10 ^ 12) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 1, 4, 3, 3, 3, 1, 1, 3, 4, 2, 2, 1, 4, 3, 4, 4, 1, 3, 4, 2, 4, 1, 4]) (v := [1, 2, 1, 3, 3, 1, 4, 3, 4, 1, 2, 1, 3, 1, 1, 4, 3, 1, 4, 4, 1, 4, 4, 3, 3, 1, 2, 1, 1, 1, 2, 2, 2, 1]) rfl

private theorem pair4_ten_14_m1 : HalfPair4 (5 * 10 ^ 13) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 4, 4, 2, 2, 1, 1, 1, 3, 3, 3, 1, 2, 1, 3, 1, 4, 4, 3, 1, 4, 3, 1, 1, 3, 1, 2, 3, 1, 2, 1, 2, 1]) (v := [1, 3, 4, 1, 4, 4, 3, 1, 4, 2, 3, 1, 2, 1, 3, 3, 3, 2, 2, 1, 3, 1, 3, 4, 1, 3, 1, 1, 3, 2, 1, 3, 3, 4]) rfl

private theorem pair4_ten_14_0 : HalfPair4 (10 ^ 14) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 1, 4, 4, 3, 4, 1, 3, 2, 3, 2, 1, 3, 2, 3, 1, 4, 3, 1, 4, 3, 1, 2, 1, 3, 2, 3, 1, 1, 1, 2, 1]) (v := [1, 3, 1, 4, 1, 4, 4, 1, 2, 1, 2, 1, 2, 2, 3, 1, 3, 1, 2, 3, 1, 1, 1, 3, 4, 1, 3, 4, 1, 3, 3, 3, 1, 1, 1, 3, 2, 4]) rfl

private theorem state_ten_8 : TwoOddState 5 8 :=
  ⟨pair4_ten_8_m1, pair4_ten_8_0, pair4_ten_8_p1⟩

private theorem state_ten_9 : TwoOddState 5 9 :=
  ⟨pair4_ten_9_m1, pair4_ten_9_0, pair4_ten_9_p1⟩

private theorem state_ten_10 : TwoOddState 5 10 :=
  ⟨pair4_ten_10_m1, pair4_ten_10_0, pair4_ten_10_p1⟩

private theorem state_ten_11 : TwoOddState 5 11 :=
  ⟨pair4_ten_11_m1, (pair4_ten_5_p1.mul_half 3 (by decide) (by decide) (by decide)), (by simpa using (pair4_ten_5_p1.mul_int 5 (by decide) (by decide)) : HalfPair4 (2 * 10 ^ 11))⟩

private theorem state_ten_12 : TwoOddState 5 12 :=
  ⟨(by simpa using (pair4_ten_6_m1.mul_int 2 (by decide) (by decide)) : HalfPair4 (5 * 10 ^ 11)), (by simpa using (pair4_ten_6_m1.mul_int 4 (by decide) (by decide)) : HalfPair4 (10 ^ 12)), pair4_ten_12_p1⟩

private theorem state_ten_13 : TwoOddState 5 13 :=
  ⟨pair4_ten_13_m1, (pair4_ten_6_p1.mul_half 3 (by decide) (by decide) (by decide)), (by simpa using (pair4_ten_6_p1.mul_int 5 (by decide) (by decide)) : HalfPair4 (2 * 10 ^ 13))⟩

private theorem state_ten_14 : TwoOddState 5 14 :=
  ⟨pair4_ten_14_m1, pair4_ten_14_0, (by simpa using (pair4_ten_7_0.mul_int 2 (by decide) (by decide)) : HalfPair4 (2 * 10 ^ 14))⟩

private theorem state_ten_15 : TwoOddState 5 15 :=
  ⟨(by simpa using (pair4_ten_7_0.mul_int 5 (by decide) (by decide)) : HalfPair4 (5 * 10 ^ 14)), (pair4_ten_7_p1.mul_half 3 (by decide) (by decide) (by decide)), (by simpa using (pair4_ten_7_p1.mul_int 5 (by decide) (by decide)) : HalfPair4 (2 * 10 ^ 15))⟩

theorem twoOddState_ten_all {k : ℕ} (hk : 8 ≤ k) : TwoOddState 5 k := by
  refine twoOddState_of_shell (p := 5) (m := 3) (K₀ := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun n hn1 hn2 => ?_) k hk
  interval_cases n
  · exact state_ten_8
  · exact state_ten_9
  · exact state_ten_10
  · exact state_ten_11
  · exact state_ten_12
  · exact state_ten_13
  · exact state_ten_14
  · exact state_ten_15

theorem zarembaBounded_ten_small {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n < 8) :
    ZarembaBounded (10 ^ n) 4 := by
  interval_cases n
  · exact zarembaBounded_of_checkSingle4 (w := [3, 3]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 1, 2, 2, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 1, 4, 3]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 1, 3, 1, 1, 2, 1, 4, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 2, 4, 4, 1, 1, 2, 3, 1, 1, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 3, 2, 1, 3, 2, 3, 4, 4, 3]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 3, 1, 3, 3, 1, 4, 1, 1, 4, 1, 1, 1, 2, 1, 1, 2]) rfl

theorem zarembaBounded_two_mul_ten_small {n : ℕ} (hn8 : n < 8) :
    ZarembaBounded (2 * 10 ^ n) 4 := by
  interval_cases n
  · exact zarembaBounded_of_checkSingle4 (w := [2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [2, 4, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 1, 3, 2, 2, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 2, 2, 3, 2, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 4, 1, 2, 4, 3, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 1, 2, 1, 2, 2, 3, 1, 2, 4, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 3, 2, 1, 1, 1, 2, 2, 3, 4, 4, 3]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 4, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 1, 2, 1, 3]) rfl

end TruthMines.Results.ZarembaFourPowers
