module

public import TruthMines.Results.ZarembaFourPowers.PairEngine


set_option autoImplicit false

/-!
# Base Continuant-Pair Certificates for Powers of `12`, `20`, and `18` at Bound `4`

Kernel-verified (`rfl`) base `HalfPair4` and single-word certificates closing the dyadic shells
`FourOddState 3 k` (`k ∈ [6, 11]`, for `12^n`), `FourOddState 5 k` (`k ∈ [5, 9]`, for `20^n`),
and `TwoSqState 3 k` (`k ∈ [6, 11]`, for `18^n`).
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-! ### Section 1. Powers of `12` (`p = 3`, `4 p = 12`, Shell `[6, 11]`) -/

private theorem pair4_twelve_3_m1 : HalfPair4 (2 * 3 * (4 * 3) ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 2, 1]) (v := [1, 2, 2, 2, 2, 3, 1, 4]) rfl

private theorem pair4_twelve_3_0 : HalfPair4 ((4 * 3) ^ 3) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 1, 2, 2, 3]) (v := [1, 3, 1, 3, 1, 2, 4, 1, 3, 1]) rfl

private theorem pair4_twelve_3_1 : HalfPair4 (2 * (4 * 3) ^ 3) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 3, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 3, 3, 3, 2, 3, 2, 4]) rfl

private theorem pair4_twelve_3_2 : HalfPair4 (4 * (4 * 3) ^ 3) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 1, 2, 3, 1, 2, 4]) (v := [1, 2, 1, 2, 4, 2, 1, 3, 2, 1, 2, 1]) rfl

private theorem pair4_twelve_4_m1 : HalfPair4 (2 * 3 * (4 * 3) ^ 3) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 2, 1, 2, 4]) rfl

private theorem pair4_twelve_4_0 : HalfPair4 ((4 * 3) ^ 4) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 2, 1, 3, 3, 1, 3, 1, 3]) (v := [1, 3, 4, 4, 3, 1, 3, 4, 3, 1]) rfl

private theorem pair4_twelve_5_0 : HalfPair4 ((4 * 3) ^ 5) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 1, 2, 1, 1, 1, 3, 2, 4, 2, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 1, 4, 2, 3, 1, 1, 1, 2, 1, 1, 1, 3]) rfl

private theorem pair4_twelve_5_2 : HalfPair4 (4 * (4 * 3) ^ 5) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 1, 1, 3, 1, 2, 1, 3, 4, 3, 2, 2, 1]) (v := [1, 3, 4, 1, 3, 1, 1, 3, 3, 3, 1, 3, 1, 3, 1, 4]) rfl

private theorem pair4_twelve_9_m1 : HalfPair4 (2 * 3 * (4 * 3) ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 1, 1, 1, 3, 3, 3, 1, 3, 4, 3, 3, 4, 1, 3, 3, 1, 2, 4]) (v := [1, 2, 2, 4, 3, 2, 3, 1, 2, 1, 3, 3, 1, 2, 1, 2, 1, 4, 3, 3, 1, 3, 2, 1, 2, 1]) rfl

private theorem pair4_twelve_9_0 : HalfPair4 ((4 * 3) ^ 9) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 3, 1, 1, 2, 2, 3, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 2, 3, 1, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 3, 1, 1, 4, 1, 3, 1, 2, 4, 1, 4, 1, 1, 3, 1, 4, 1, 3, 2, 2, 1]) rfl

private theorem pair4_twelve_9_1 : HalfPair4 (2 * (4 * 3) ^ 9) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 1, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 4, 4, 2, 1, 2, 1, 1, 1, 2, 1, 1, 4, 2, 3, 1]) (v := [1, 3, 3, 1, 3, 3, 4, 1, 1, 2, 1, 1, 4, 4, 1, 2, 1, 2, 4, 2, 4, 1, 1, 2, 1, 1, 1, 3]) rfl

private theorem pair4_twelve_9_2 : HalfPair4 (4 * (4 * 3) ^ 9) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 2, 3, 2, 3, 3, 1, 2, 2, 3, 1, 4, 1, 4]) (v := [1, 2, 2, 3, 1, 4, 1, 4, 3, 1, 3, 1, 4, 2, 1, 3, 1, 3, 1, 3, 4, 1, 3, 2, 2, 2, 2, 1]) rfl

private theorem pair4_twelve_10_m1 : HalfPair4 (2 * 3 * (4 * 3) ^ 9) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 4, 4, 4, 3, 2, 3, 1, 3, 3, 1, 1, 1, 2, 2, 2, 1, 2, 1, 3, 1, 1, 2, 1]) (v := [1, 3, 1, 3, 1, 3, 3, 4, 4, 4, 1, 1, 1, 3, 3, 1, 3, 2, 4, 1, 4, 3, 3, 1, 1, 4]) rfl

private theorem pair4_twelve_10_0 : HalfPair4 ((4 * 3) ^ 10) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 1, 2, 1, 1, 3, 2, 3, 1, 4, 2, 3, 1, 1, 1, 2, 2, 2, 1, 1, 1, 3, 1, 3, 1, 4, 4]) (v := [1, 3, 1, 3, 1, 2, 4, 1, 1, 3, 1, 3, 2, 2, 1, 1, 1, 3, 2, 4, 1, 4, 2, 3, 2, 3, 4, 1, 2, 1]) rfl

private theorem pair4_twelve_11_m1 : HalfPair4 (2 * 3 * (4 * 3) ^ 10) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 4, 3, 3, 1, 3, 2, 1, 3, 3, 3, 1, 1, 3, 1, 1, 3, 4, 1, 1, 1, 2, 1, 2, 4, 4, 4]) (v := [1, 3, 3, 3, 4, 1, 3, 3, 1, 2, 3, 1, 2, 1, 3, 1, 1, 3, 1, 1, 4, 3, 2, 4, 2, 1, 2, 1, 3, 1, 2, 1]) rfl

private theorem pair4_twelve_11_0 : HalfPair4 ((4 * 3) ^ 11) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 3, 3, 1, 2, 2, 3, 1, 4, 2, 1, 3, 1, 4, 1, 3, 1, 3, 4, 1, 4, 1, 3, 2, 3]) (v := [1, 2, 2, 2, 2, 3, 1, 3, 1, 3, 4, 1, 3, 2, 2, 1, 2, 3, 2, 2, 2, 3, 3, 1, 2, 2, 2, 2, 3, 1, 3, 1]) rfl

private theorem state_twelve_3 : FourOddState 3 3 :=
  ⟨pair4_twelve_3_m1, pair4_twelve_3_0, pair4_twelve_3_1, pair4_twelve_3_2⟩

private theorem state_twelve_6 : FourOddState 3 6 :=
  (state_twelve_3.step (m := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1

private theorem state_twelve_7 : FourOddState 3 7 :=
  (state_twelve_3.step (m := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2

private theorem state_twelve_8 : FourOddState 3 8 :=
  ⟨(by simpa using (pair4_twelve_4_m1.mul_int 2 (by decide) (by decide)) : HalfPair4 (2 * 3 * (4 * 3) ^ 7)),
   (by simpa using (pair4_twelve_4_m1.mul_int 4 (by decide) (by decide)) : HalfPair4 ((4 * 3) ^ 8)),
   (by simpa using (pair4_twelve_4_0.mul_int 2 (by decide) (by decide)) : HalfPair4 (2 * (4 * 3) ^ 8)),
   (by simpa using (pair4_twelve_4_0.mul_int 4 (by decide) (by decide)) : HalfPair4 (4 * (4 * 3) ^ 8))⟩

private theorem state_twelve_9 : FourOddState 3 9 :=
  ⟨pair4_twelve_9_m1, pair4_twelve_9_0, pair4_twelve_9_1, pair4_twelve_9_2⟩

private theorem state_twelve_10 : FourOddState 3 10 :=
  ⟨pair4_twelve_10_m1, pair4_twelve_10_0,
   (by simpa using (pair4_twelve_5_0.mul_int 2 (by decide) (by decide)) : HalfPair4 (2 * (4 * 3) ^ 10)),
   (by simpa using (pair4_twelve_5_0.mul_int 4 (by decide) (by decide)) : HalfPair4 (4 * (4 * 3) ^ 10))⟩

private theorem state_twelve_11 : FourOddState 3 11 :=
  ⟨pair4_twelve_11_m1, pair4_twelve_11_0,
   (pair4_twelve_5_2.mul_half 2 (by decide) (by decide) (by decide)),
   (by simpa using (pair4_twelve_5_2.mul_int 3 (by decide) (by decide)) : HalfPair4 (4 * (4 * 3) ^ 11))⟩

theorem fourOddState_twelve_all {k : ℕ} (hk : 6 ≤ k) : FourOddState 3 k := by
  refine fourOddState_of_shell (p := 3) (m := 2) (K₀ := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun n hn1 hn2 => ?_) k hk
  interval_cases n
  · exact state_twelve_6
  · exact state_twelve_7
  · exact state_twelve_8
  · exact state_twelve_9
  · exact state_twelve_10
  · exact state_twelve_11

theorem zarembaBounded_twelve_small {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n < 6) :
    ZarembaBounded (12 ^ n) 4 := by
  interval_cases n
  · exact zarembaBounded_of_checkSingle4 (w := [2, 2, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 1, 4, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 2, 1, 3, 1, 4]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 3, 1, 1, 1, 4, 1, 2, 3, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 3, 1, 2, 1, 3, 1, 1, 1, 2, 2, 3]) rfl

/-! ### Section 2. Powers of `20` (`p = 5`, `4 p = 20`, Shell `[5, 9]`) -/

private theorem pair4_twenty_3_m1 : HalfPair4 (2 * 5 * (4 * 5) ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 3, 3, 4]) (v := [1, 2, 2, 2, 1, 2, 3, 1, 2, 1, 2, 1]) rfl

private theorem pair4_twenty_3_0 : HalfPair4 ((4 * 5) ^ 3) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 4, 4, 2, 4]) (v := [1, 2, 1, 1, 1, 3, 4, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem pair4_twenty_3_1 : HalfPair4 (2 * (4 * 5) ^ 3) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 2, 1, 3, 4, 3, 4]) (v := [1, 3, 4, 4, 3, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem pair4_twenty_3_2 : HalfPair4 (4 * (4 * 5) ^ 3) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 4, 1, 3, 4, 1, 3]) (v := [1, 3, 4, 1, 2, 1, 4, 3, 1, 4, 3, 1]) rfl

private theorem pair4_twenty_4_0 : HalfPair4 ((4 * 5) ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 4, 3, 3, 3, 1, 4, 3, 1]) (v := [1, 2, 1, 1, 3, 4, 4, 1, 2, 1, 3, 4, 1, 3]) rfl

private theorem pair4_twenty_4_2 : HalfPair4 (4 * (4 * 5) ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 3, 4, 4, 1, 1, 3, 1, 3, 1, 3, 1, 3]) (v := [1, 3, 2, 3, 1, 3, 1, 2, 1, 1, 3, 2, 3, 4, 3, 1]) rfl

private theorem pair4_twenty_5_m1 : HalfPair4 (2 * 5 * (4 * 5) ^ 4) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 4, 4, 1, 2, 1, 1, 3, 1, 2, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 2, 1, 4, 4, 1, 1, 3, 3, 4]) rfl

private theorem pair4_twenty_5_0 : HalfPair4 ((4 * 5) ^ 5) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 1, 3, 1, 3, 4, 2, 3, 1, 4, 1, 4]) (v := [1, 2, 1, 1, 1, 3, 3, 3, 2, 4, 3, 1, 3, 2, 2, 2, 2, 1]) rfl

private theorem pair4_twenty_5_1 : HalfPair4 (2 * (4 * 5) ^ 5) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 2, 1, 2, 1, 1, 3, 4, 2, 3, 1, 1, 3, 2, 4]) (v := [1, 3, 1, 1, 2, 1, 2, 4, 1, 1, 4, 3, 1, 3, 1, 1, 3, 1, 1, 1, 2, 1]) rfl

private theorem pair4_twenty_5_2 : HalfPair4 (4 * (4 * 5) ^ 5) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 1, 1, 3, 3, 3, 4, 2, 2, 2, 2, 1, 2, 3, 1]) (v := [1, 2, 1, 3, 3, 1, 1, 3, 1, 2, 1, 4, 3, 1, 4, 1, 4, 2, 1, 3]) rfl

private theorem pair4_twenty_8_m1 : HalfPair4 (2 * 5 * (4 * 5) ^ 7) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 3, 3, 1, 1, 1, 3, 4, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 2, 2, 2, 2, 1]) (v := [1, 2, 1, 4, 3, 1, 2, 1, 3, 2, 3, 1, 3, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 1, 4, 1, 4]) rfl

private theorem pair4_twenty_8_0 : HalfPair4 ((4 * 5) ^ 8) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 1, 4, 2, 1, 3, 1, 1, 2, 1, 3, 1, 3, 1, 1, 2, 1, 4, 4, 4, 4, 2, 1, 3]) (v := [1, 3, 4, 3, 2, 2, 1, 2, 3, 1, 1, 4, 4, 3, 1, 1, 4, 4, 1, 2, 1, 3, 1, 2, 1, 2, 3, 1]) rfl

private theorem pair4_twenty_9_m1 : HalfPair4 (2 * 5 * (4 * 5) ^ 8) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 1, 1, 1, 2, 2, 2, 1, 4, 4, 4, 1, 2, 1, 1, 4, 2, 3, 1, 1, 3, 4, 1, 1, 4, 1, 1, 2, 1]) (v := [1, 3, 3, 1, 3, 2, 4, 1, 4, 4, 1, 2, 1, 4, 4, 1, 1, 2, 1, 1, 1, 3, 1, 1, 4, 3, 1, 1, 2, 1, 1, 4]) rfl

private theorem pair4_twenty_9_0 : HalfPair4 ((4 * 5) ^ 9) :=
  halfPair4_of_check (w := [3, 2, 4, 4, 3, 2, 1, 2, 1, 2, 1, 4, 3, 2, 4, 1, 1, 2, 1, 2, 3, 2, 3, 1, 3, 2, 2, 1, 1, 4]) (v := [1, 3, 1, 3, 4, 4, 1, 2, 4, 3, 3, 4, 1, 1, 1, 2, 1, 1, 4, 2, 1, 3, 1, 3, 2, 3, 1, 4, 1, 1, 2, 1]) rfl

private theorem state_twenty_3 : FourOddState 5 3 :=
  ⟨pair4_twenty_3_m1, pair4_twenty_3_0, pair4_twenty_3_1, pair4_twenty_3_2⟩

private theorem state_twenty_5 : FourOddState 5 5 :=
  ⟨pair4_twenty_5_m1, pair4_twenty_5_0, pair4_twenty_5_1, pair4_twenty_5_2⟩

private theorem state_twenty_6 : FourOddState 5 6 :=
  (state_twenty_3.step (m := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1

private theorem state_twenty_7 : FourOddState 5 7 :=
  (state_twenty_3.step (m := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2

private theorem state_twenty_8 : FourOddState 5 8 :=
  ⟨pair4_twenty_8_m1, pair4_twenty_8_0,
   (by simpa using (pair4_twenty_4_0.mul_int 2 (by decide) (by decide)) : HalfPair4 (2 * (4 * 5) ^ 8)),
   (by simpa using (pair4_twenty_4_0.mul_int 4 (by decide) (by decide)) : HalfPair4 (4 * (4 * 5) ^ 8))⟩

private theorem state_twenty_9 : FourOddState 5 9 :=
  ⟨pair4_twenty_9_m1, pair4_twenty_9_0,
   (pair4_twenty_4_2.mul_half 3 (by decide) (by decide) (by decide)),
   (by simpa using (pair4_twenty_4_2.mul_int 5 (by decide) (by decide)) : HalfPair4 (4 * (4 * 5) ^ 9))⟩

theorem fourOddState_twenty_all {k : ℕ} (hk : 5 ≤ k) : FourOddState 5 k := by
  refine fourOddState_of_shell (p := 5) (m := 3) (K₀ := 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun n hn1 hn2 => ?_) k hk
  interval_cases n
  · exact state_twenty_5
  · exact state_twenty_6
  · exact state_twenty_7
  · exact state_twenty_8
  · exact state_twenty_9

theorem zarembaBounded_twenty_small {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n < 5) :
    ZarembaBounded (20 ^ n) 4 := by
  interval_cases n
  · exact zarembaBounded_of_checkSingle4 (w := [2, 4, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 1, 2, 1, 4, 1, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 3, 1, 1, 2, 1, 1, 1, 4]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 2, 4, 1, 1, 2, 1, 4, 1, 1, 3]) rfl

/-! ### Section 3. Powers of `18` (`p = 3`, `2 p² = 18`, Shell `[6, 11]`) -/

private theorem pair4_eighteen_4_m1_1 : HalfPair4 (3 ^ 3 * (2 * 3 ^ 2) ^ 3) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 3, 2, 2, 1, 1, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 1, 1, 3, 1, 4, 2, 3, 1, 1, 4]) rfl

private theorem pair4_eighteen_4_0_1 : HalfPair4 (3 * (2 * 3 ^ 2) ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 2, 1, 4, 4, 1, 3, 1, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 1, 4, 4, 1, 2, 2, 3, 3, 4]) rfl

private theorem pair4_eighteen_4_1_0 : HalfPair4 (2 * (2 * 3 ^ 2) ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 1, 1, 1, 2, 1, 1, 3, 1, 1, 1, 3, 1, 1, 3]) (v := [1, 3, 1, 1, 3, 2, 4, 1, 1, 3, 2, 3, 1, 1, 3, 1]) rfl

private theorem pair4_eighteen_5_m1_0 : HalfPair4 (3 ^ 2 * (2 * 3 ^ 2) ^ 4) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 1, 1, 1, 3, 1, 4, 4, 4, 4, 4]) (v := [1, 3, 2, 1, 3, 2, 3, 2, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1]) rfl

private theorem pair4_eighteen_5_0_0 : HalfPair4 ((2 * 3 ^ 2) ^ 5) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 3, 1, 2, 4, 4, 1, 3, 4, 3, 1]) (v := [1, 3, 1, 3, 1, 3, 1, 3, 2, 1, 2, 1, 4, 3, 1, 3, 1, 3]) rfl

private theorem pair4_eighteen_5_0_1 : HalfPair4 (3 * (2 * 3 ^ 2) ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 1, 3, 4, 1, 2, 4, 2, 4, 2, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 1, 4, 3, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem pair4_eighteen_5_1_1 : HalfPair4 (2 * 3 * (2 * 3 ^ 2) ^ 5) :=
  halfPair4_of_check (w := [4, 3, 3, 4, 4, 1, 4, 3, 2, 2, 1, 2, 3, 1, 1, 4]) (v := [1, 2, 1, 2, 1, 4, 4, 3, 4, 1, 3, 1, 4, 2, 1, 3, 1, 1, 2, 1]) rfl

private theorem pair4_eighteen_6_m1_0 : HalfPair4 (3 ^ 2 * (2 * 3 ^ 2) ^ 5) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 2, 1, 1, 1, 4, 4, 3, 3, 4, 1, 3, 1, 3, 4]) (v := [1, 3, 4, 4, 2, 3, 4, 4, 1, 2, 1, 2, 2, 3, 3, 1, 2, 1]) rfl

private theorem pair4_eighteen_6_m1_1 : HalfPair4 (3 ^ 3 * (2 * 3 ^ 2) ^ 5) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 1, 3, 2, 1, 3, 1, 4, 2, 1, 3, 4, 1, 3, 1, 3, 1]) (v := [1, 3, 1, 3, 1, 4, 3, 1, 2, 3, 2, 2, 1, 2, 3, 1, 4, 3, 2, 3]) rfl

private theorem pair4_eighteen_6_0_0 : HalfPair4 ((2 * 3 ^ 2) ^ 6) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 3, 3, 1, 4, 4, 2, 3, 1, 4, 4, 1, 4]) (v := [1, 3, 1, 3, 4, 1, 2, 1, 3, 4, 1, 2, 1, 1, 1, 3, 4, 1, 2, 2, 2, 1]) rfl

private theorem pair4_eighteen_6_0_1 : HalfPair4 (3 * (2 * 3 ^ 2) ^ 6) :=
  halfPair4_of_check (w := [4, 3, 3, 4, 4, 1, 1, 4, 3, 3, 2, 2, 2, 4, 3, 1, 3, 1]) (v := [1, 2, 1, 2, 1, 4, 4, 3, 1, 1, 2, 1, 2, 1, 3, 1, 4, 1, 3, 4, 2, 3]) rfl

private theorem pair4_eighteen_6_1_0 : HalfPair4 (2 * (2 * 3 ^ 2) ^ 6) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 1, 3, 2, 1, 3, 1, 1, 2, 1, 2, 3, 1, 4, 3, 2, 3]) (v := [1, 3, 1, 3, 1, 4, 3, 1, 2, 3, 1, 1, 4, 2, 1, 3, 4, 1, 3, 1, 3, 1]) rfl

private theorem pair4_eighteen_6_1_1 : HalfPair4 (2 * 3 * (2 * 3 ^ 2) ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 1, 1, 1, 2, 1, 3, 1, 3, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1, 2, 4]) (v := [1, 2, 1, 2, 4, 2, 4, 4, 3, 1, 1, 4, 4, 4, 3, 4, 2, 1, 2, 1]) rfl

private theorem pair4_eighteen_7_m1_0 : HalfPair4 (3 ^ 2 * (2 * 3 ^ 2) ^ 6) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 3, 1, 3, 1, 3, 4, 1, 2, 1, 3, 1, 3, 3, 1, 3, 1, 4]) (v := [1, 2, 2, 3, 4, 1, 3, 4, 3, 1, 4, 4, 4, 3, 1, 3, 3, 2, 2, 1]) rfl

private theorem pair4_eighteen_7_m1_1 : HalfPair4 (3 ^ 3 * (2 * 3 ^ 2) ^ 6) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 3, 1, 4, 3, 1, 3, 1, 2, 1, 3, 1, 1, 3, 1, 3, 2, 3, 1, 1, 3]) (v := [1, 2, 1, 3, 3, 1, 3, 3, 4, 2, 3, 3, 3, 1, 1, 3, 2, 3, 1, 3, 1, 1, 3, 1]) rfl

private theorem pair4_eighteen_7_0_0 : HalfPair4 ((2 * 3 ^ 2) ^ 7) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 4, 3, 2, 4, 2, 3, 1, 2, 4, 3, 3, 2, 3, 1, 4, 1, 3, 1]) (v := [1, 3, 2, 3, 4, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 2, 1, 3, 1, 3, 2, 2, 2, 3]) rfl

private theorem pair4_eighteen_7_0_1 : HalfPair4 (3 * (2 * 3 ^ 2) ^ 7) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 4, 4, 1, 2, 1, 4, 4, 3, 3, 4, 1, 1, 3, 4, 1, 2, 4]) (v := [1, 2, 2, 3, 1, 1, 2, 1, 4, 4, 4, 1, 2, 1, 2, 1, 4, 3, 1, 1, 4, 3, 2, 1, 2, 1]) rfl

private theorem pair4_eighteen_7_1_0 : HalfPair4 (2 * (2 * 3 ^ 2) ^ 7) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 1, 4, 3, 2, 4, 3, 1, 3, 2, 3, 1, 1, 3, 4, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 2, 4, 4, 1, 3, 1, 3, 4, 2, 3, 1, 3, 1, 1, 3, 1, 4, 3, 1, 1, 4]) rfl

private theorem pair4_eighteen_7_1_1 : HalfPair4 (2 * 3 * (2 * 3 ^ 2) ^ 7) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 2, 2, 4, 3, 1, 1, 2, 1, 2, 4, 2, 1, 3, 2, 4, 4, 1, 2, 1, 3, 3, 1]) (v := [1, 3, 2, 4, 1, 3, 4, 1, 1, 4, 2, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1, 4, 4, 3, 1, 3]) rfl

private theorem pair4_eighteen_8_m1_0 : HalfPair4 (3 ^ 2 * (2 * 3 ^ 2) ^ 7) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 1, 1, 3, 1, 4, 2, 4, 3, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1, 2, 1, 2, 2, 3]) (v := [1, 3, 4, 3, 1, 1, 3, 2, 2, 1, 1, 1, 2, 1, 3, 4, 2, 1, 3, 2, 4, 3, 4, 1, 3, 1]) rfl

private theorem pair4_eighteen_8_m1_1 : HalfPair4 (3 ^ 3 * (2 * 3 ^ 2) ^ 7) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 3, 1, 1, 4, 1, 1, 3, 3, 1, 3, 2, 1, 2, 2, 4, 3, 3, 3, 4, 2, 2, 1]) (v := [1, 3, 1, 3, 2, 3, 1, 1, 2, 1, 1, 3, 1, 3, 3, 1, 2, 4, 1, 3, 4, 1, 2, 1, 4, 3, 1, 4]) rfl

private theorem pair4_eighteen_8_0_0 : HalfPair4 ((2 * 3 ^ 2) ^ 8) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 4, 4, 1, 1, 2, 1, 1, 1, 3, 2, 3, 4, 1, 1, 4, 3, 1, 2, 1, 4, 4]) (v := [1, 3, 4, 3, 1, 3, 1, 2, 1, 1, 4, 2, 3, 1, 1, 1, 4, 3, 1, 1, 2, 1, 3, 4, 4, 1, 2, 1]) rfl

private theorem pair4_eighteen_8_0_1 : HalfPair4 (3 * (2 * 3 ^ 2) ^ 8) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 3, 1, 3, 3, 1, 3, 4, 1, 1, 2, 1, 3, 1, 3, 3, 1, 2, 1, 1, 4, 2, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 3, 1, 3, 3, 1, 2, 1, 1, 4, 4, 3, 1, 3, 4, 1, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem pair4_eighteen_8_1_0 : HalfPair4 (2 * (2 * 3 ^ 2) ^ 8) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 4, 4, 1, 1, 2, 2, 2, 1, 3, 3, 1, 1, 1, 4, 4, 4, 3, 3, 3, 1]) (v := [1, 2, 2, 2, 2, 3, 4, 1, 2, 1, 1, 4, 1, 4, 3, 1, 3, 2, 3, 4, 4, 4, 1, 2, 1, 3]) rfl

private theorem pair4_eighteen_9_0_1 : HalfPair4 (3 * (2 * 3 ^ 2) ^ 9) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 2, 1, 2, 1, 1, 1, 3, 3, 4, 1, 4, 1, 4, 1, 3, 1, 1, 1, 3, 2, 1, 2, 1, 1, 1, 3, 4, 4]) (v := [1, 3, 4, 1, 2, 1, 2, 4, 2, 3, 1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3, 1, 2, 4, 2, 3, 1, 3, 1, 2, 1]) rfl

private theorem pair4_eighteen_9_1_1 : HalfPair4 (2 * 3 * (2 * 3 ^ 2) ^ 9) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 1, 1, 3, 4, 4, 2, 3, 1, 3, 4, 4, 4, 1, 3, 1, 2, 4, 1, 1, 2, 1, 1, 4, 1, 1, 3]) (v := [1, 2, 1, 4, 3, 1, 1, 3, 1, 3, 1, 2, 1, 1, 1, 3, 3, 1, 2, 1, 3, 1, 2, 2, 3, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 3, 1]) rfl

private theorem pair4_eighteen_10_1_1 : HalfPair4 (2 * 3 * (2 * 3 ^ 2) ^ 10) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 2, 2, 3, 1, 4, 2, 1, 3, 3, 1, 2, 1, 2, 1, 3, 3, 1, 2, 2, 3, 3, 3, 1, 1, 3, 1, 1, 1, 4, 3, 2, 1, 2, 1]) (v := [1, 3, 2, 4, 1, 3, 2, 2, 1, 2, 3, 1, 3, 4, 3, 3, 1, 3, 4, 1, 3, 1, 2, 1, 3, 1, 1, 3, 2, 3, 4, 1, 2, 4]) rfl

private theorem pair4_eighteen_11_m1_0 : HalfPair4 (3 ^ 2 * (2 * 3 ^ 2) ^ 10) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 4, 3, 1, 2, 1, 1, 1, 3, 1, 1, 2, 2, 3, 1, 3, 1, 3, 1, 4, 3, 3, 3, 2, 3, 4, 4, 3, 4]) (v := [1, 2, 2, 2, 1, 3, 1, 2, 1, 3, 4, 2, 3, 1, 1, 4, 1, 3, 2, 3, 4, 3, 4, 1, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem state_eighteen_6 : TwoSqState 3 6 :=
  ⟨pair4_eighteen_6_m1_0, pair4_eighteen_6_0_0, pair4_eighteen_6_1_0,
   pair4_eighteen_6_m1_1, pair4_eighteen_6_0_1, pair4_eighteen_6_1_1⟩

private theorem state_eighteen_7 : TwoSqState 3 7 :=
  ⟨pair4_eighteen_7_m1_0, pair4_eighteen_7_0_0, pair4_eighteen_7_1_0,
   pair4_eighteen_7_m1_1, pair4_eighteen_7_0_1, pair4_eighteen_7_1_1⟩

private theorem state_eighteen_8 : TwoSqState 3 8 :=
  ⟨pair4_eighteen_8_m1_0, pair4_eighteen_8_0_0, pair4_eighteen_8_1_0,
   pair4_eighteen_8_m1_1, pair4_eighteen_8_0_1,
   (pair4_eighteen_4_1_0.mul_half 2 (by decide) (by decide) (by decide))⟩

private theorem state_eighteen_9 : TwoSqState 3 9 :=
  ⟨(by simpa using (pair4_eighteen_4_m1_1.mul_int 4 (by decide) (by decide)) : HalfPair4 (3 ^ 2 * (2 * 3 ^ 2) ^ 8)),
   (by simpa using (pair4_eighteen_4_0_1.mul_int 2 (by decide) (by decide)) : HalfPair4 ((2 * 3 ^ 2) ^ 9)),
   (by simpa using (pair4_eighteen_4_0_1.mul_int 4 (by decide) (by decide)) : HalfPair4 (2 * (2 * 3 ^ 2) ^ 9)),
   (by simpa using (pair4_eighteen_4_0_1.mul_int 3 (by decide) (by decide)) : HalfPair4 (3 ^ 3 * (2 * 3 ^ 2) ^ 8)),
   pair4_eighteen_9_0_1, pair4_eighteen_9_1_1⟩

private theorem state_eighteen_10 : TwoSqState 3 10 :=
  ⟨(by simpa using (pair4_eighteen_5_m1_0.mul_int 2 (by decide) (by decide)) : HalfPair4 (3 ^ 2 * (2 * 3 ^ 2) ^ 9)),
   (by simpa using (pair4_eighteen_5_m1_0.mul_int 4 (by decide) (by decide)) : HalfPair4 ((2 * 3 ^ 2) ^ 10)),
   (by simpa using (pair4_eighteen_5_0_0.mul_int 2 (by decide) (by decide)) : HalfPair4 (2 * (2 * 3 ^ 2) ^ 10)),
   (pair4_eighteen_5_0_0.mul_half 2 (by decide) (by decide) (by decide)),
   (by simpa using (pair4_eighteen_5_0_0.mul_int 3 (by decide) (by decide)) : HalfPair4 (3 * (2 * 3 ^ 2) ^ 10)),
   pair4_eighteen_10_1_1⟩

private theorem state_eighteen_11 : TwoSqState 3 11 :=
  ⟨pair4_eighteen_11_m1_0,
   (by simpa using (pair4_eighteen_5_0_1.mul_int 2 (by decide) (by decide)) : HalfPair4 ((2 * 3 ^ 2) ^ 11)),
   (by simpa using (pair4_eighteen_5_0_1.mul_int 4 (by decide) (by decide)) : HalfPair4 (2 * (2 * 3 ^ 2) ^ 11)),
   (by simpa using (pair4_eighteen_5_0_1.mul_int 3 (by decide) (by decide)) : HalfPair4 (3 ^ 3 * (2 * 3 ^ 2) ^ 10)),
   (pair4_eighteen_5_1_1.mul_half 2 (by decide) (by decide) (by decide)),
   (by simpa using (pair4_eighteen_5_1_1.mul_int 3 (by decide) (by decide)) : HalfPair4 (2 * 3 * (2 * 3 ^ 2) ^ 11))⟩

theorem twoSqState_eighteen_all {k : ℕ} (hk : 6 ≤ k) : TwoSqState 3 k := by
  refine twoSqState_of_shell (p := 3) (m := 2) (K₀ := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun n hn1 hn2 => ?_) k hk
  interval_cases n
  · exact state_eighteen_6
  · exact state_eighteen_7
  · exact state_eighteen_8
  · exact state_eighteen_9
  · exact state_eighteen_10
  · exact state_eighteen_11

theorem zarembaBounded_eighteen_small {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n < 6) :
    ZarembaBounded (18 ^ n) 4 := by
  interval_cases n
  · exact zarembaBounded_of_checkSingle4 (w := [3, 1, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 3, 2, 4]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 4, 3, 1, 2, 4]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 3, 2, 2, 4, 2, 2, 1, 3, 1, 2]) rfl
  · exact zarembaBounded_of_checkSingle4 (w := [3, 4, 4, 2, 3, 2, 4, 1, 4, 4, 2, 3, 2]) rfl

end TruthMines.Results.ZarembaFourPowers
