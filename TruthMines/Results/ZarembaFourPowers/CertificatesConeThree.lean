module

public import TruthMines.Results.ZarembaFourPowers.ConeEngine


set_option autoImplicit false

/-!
# Kernel-Verified Two-Parameter Cone Certificates for `2^a · 3^b` (`b ≤ 2 a + 4`)

This module provides the finite dyadic shell (`20 ≤ a + b < 42`) `HalfPair4` certificates and
low-sum (`a + b < 20`) canonical word certificates proving `ZarembaBounded (2 ^ a * 3 ^ b) 4`
for every `(a, b)` in the cone `1 ≤ a + b`, `b ≤ 2 a + 4` outside the two genuine exceptions
`(1, 1)` (`q = 6`) and `(1, 3)` (`q = 54`).
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-! ### Section 1. `HalfPair4` Seeds and Derivations up to `a + b = 41` (`p = 3`) -/

private theorem hp3_3_1 : HalfPair4 (2 ^ 3 * 3 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 1]) (v := [1, 2, 2, 3]) rfl

private theorem hp3_3_2 : HalfPair4 (2 ^ 3 * 3 ^ 2) :=
  halfPair4_of_check (w := [4, 4, 3, 1]) (v := [1, 2, 1, 3, 1, 3]) rfl

private theorem hp3_4_1 : HalfPair4 (2 ^ 4 * 3 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 1, 3]) (v := [1, 2, 1, 2, 3, 1]) rfl

private theorem hp3_5_0 : HalfPair4 (2 ^ 5 * 3 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3]) (v := [1, 2, 1, 1, 3, 1]) rfl

private theorem hp3_2_4 : HalfPair4 (2 ^ 2 * 3 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 4]) (v := [1, 2, 1, 1, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp3_6_0 : HalfPair4 (2 ^ 6 * 3 ^ 0) :=
  halfPair4_of_check (w := [4, 3, 1, 3]) (v := [1, 2, 1, 3, 3, 1]) rfl

private theorem hp3_5_3 : HalfPair4 (2 ^ 5 * 3 ^ 3) :=
  hp3_3_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_3_6 : HalfPair4 (2 ^ 3 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 3, 4, 1, 3, 2, 1, 3]) rfl

private theorem hp3_4_5 : HalfPair4 (2 ^ 4 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 4, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 2, 2, 1, 4, 4]) rfl

private theorem hp3_5_4 : HalfPair4 (2 ^ 5 * 3 ^ 4) :=
  hp3_3_1.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_6_3 : HalfPair4 (2 ^ 6 * 3 ^ 3) :=
  hp3_3_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_7_2 : HalfPair4 (2 ^ 7 * 3 ^ 2) :=
  hp3_3_1.cone_mul_two rfl rfl

private theorem hp3_2_8 : HalfPair4 (2 ^ 2 * 3 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 1, 3, 4, 1, 3, 4]) (v := [1, 2, 1, 3, 3, 2, 4, 3, 3, 1, 2, 1]) rfl

private theorem hp3_5_5 : HalfPair4 (2 ^ 5 * 3 ^ 5) :=
  hp3_3_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_6_4 : HalfPair4 (2 ^ 6 * 3 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 4, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 3, 1, 4, 3, 1, 1, 3, 1]) rfl

private theorem hp3_7_3 : HalfPair4 (2 ^ 7 * 3 ^ 3) :=
  hp3_4_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_8_2 : HalfPair4 (2 ^ 8 * 3 ^ 2) :=
  hp3_3_1.cone_mul_four rfl rfl

private theorem hp3_9_1 : HalfPair4 (2 ^ 9 * 3 ^ 1) :=
  hp3_5_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_10_0 : HalfPair4 (2 ^ 10 * 3 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 1, 1, 1, 3]) (v := [1, 2, 2, 4, 3, 2, 3, 1]) rfl

private theorem hp3_5_6 : HalfPair4 (2 ^ 5 * 3 ^ 6) :=
  hp3_3_2.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_6_5 : HalfPair4 (2 ^ 6 * 3 ^ 5) :=
  hp3_3_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_7_4 : HalfPair4 (2 ^ 7 * 3 ^ 4) :=
  hp3_3_2.cone_mul_two rfl rfl

private theorem hp3_8_3 : HalfPair4 (2 ^ 8 * 3 ^ 3) :=
  hp3_4_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_9_2 : HalfPair4 (2 ^ 9 * 3 ^ 2) :=
  hp3_4_1.cone_mul_two rfl rfl

private theorem hp3_10_1 : HalfPair4 (2 ^ 10 * 3 ^ 1) :=
  hp3_5_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_11_0 : HalfPair4 (2 ^ 11 * 3 ^ 0) :=
  hp3_5_0.cone_mul_two rfl rfl

private theorem hp3_3_9 : HalfPair4 (2 ^ 3 * 3 ^ 9) :=
  hp3_2_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_8_4 : HalfPair4 (2 ^ 8 * 3 ^ 4) :=
  hp3_3_2.cone_mul_four rfl rfl

private theorem hp3_10_2 : HalfPair4 (2 ^ 10 * 3 ^ 2) :=
  hp3_4_1.cone_mul_four rfl rfl

private theorem hp3_11_1 : HalfPair4 (2 ^ 11 * 3 ^ 1) :=
  hp3_6_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_12_0 : HalfPair4 (2 ^ 12 * 3 ^ 0) :=
  hp3_5_0.cone_mul_four rfl rfl

private theorem hp3_3_10 : HalfPair4 (2 ^ 3 * 3 ^ 10) :=
  hp3_2_4.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_4_9 : HalfPair4 (2 ^ 4 * 3 ^ 9) :=
  hp3_2_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_5_8 : HalfPair4 (2 ^ 5 * 3 ^ 8) :=
  hp3_2_4.cone_mul_two rfl rfl

private theorem hp3_6_7 : HalfPair4 (2 ^ 6 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 2, 1, 1, 3, 2, 3, 2, 3, 1]) (v := [1, 2, 2, 2, 1, 2, 4, 1, 1, 3, 1, 3, 1, 1, 1, 3]) rfl

private theorem hp3_7_6 : HalfPair4 (2 ^ 7 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 3, 1, 3, 1, 1, 4, 3, 4]) (v := [1, 2, 1, 1, 3, 4, 2, 3, 1, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp3_8_5 : HalfPair4 (2 ^ 8 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 2, 4, 1, 3, 2, 3]) (v := [1, 2, 2, 2, 2, 3, 2, 1, 2, 2, 3, 1, 3, 1]) rfl

private theorem hp3_11_2 : HalfPair4 (2 ^ 11 * 3 ^ 2) :=
  hp3_6_0.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_12_1 : HalfPair4 (2 ^ 12 * 3 ^ 1) :=
  hp3_6_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_0 : HalfPair4 (2 ^ 13 * 3 ^ 0) :=
  hp3_6_0.cone_mul_two rfl rfl

private theorem hp3_4_10 : HalfPair4 (2 ^ 4 * 3 ^ 10) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 2, 3, 2, 2, 1, 3, 1, 2, 1, 3, 1, 3]) (v := [1, 2, 1, 2, 3, 1, 1, 1, 3, 1, 4, 4, 4, 4, 3, 1]) rfl

private theorem hp3_6_8 : HalfPair4 (2 ^ 6 * 3 ^ 8) :=
  hp3_2_4.cone_mul_four rfl rfl

private theorem hp3_7_7 : HalfPair4 (2 ^ 7 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 3, 2, 2, 1, 1, 1, 3, 2, 1, 2, 1]) (v := [1, 2, 2, 3, 3, 1, 3, 1, 4, 2, 3, 1, 2, 4]) rfl

private theorem hp3_8_6 : HalfPair4 (2 ^ 8 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 2, 2, 3, 3, 4, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 1, 4, 1, 3, 1, 2, 1, 2, 1, 2, 4]) rfl

private theorem hp3_14_0 : HalfPair4 (2 ^ 14 * 3 ^ 0) :=
  hp3_6_0.cone_mul_four rfl rfl

private theorem hp3_5_10 : HalfPair4 (2 ^ 5 * 3 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 2, 1, 2, 1, 4, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 3, 1, 2, 4, 4, 1, 3, 4, 4]) rfl

private theorem hp3_7_8 : HalfPair4 (2 ^ 7 * 3 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 4, 4, 3, 1, 4, 4, 2, 1, 3]) (v := [1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 3, 4, 1, 2, 1, 2, 3, 1]) rfl

private theorem hp3_8_7 : HalfPair4 (2 ^ 8 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 3, 1, 2, 4, 4, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 3, 1, 3, 2, 1, 2, 1, 3, 1, 3, 1, 3, 1]) rfl

private theorem hp3_9_6 : HalfPair4 (2 ^ 9 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 4, 3, 1, 1, 1, 4, 3, 3, 4]) (v := [1, 2, 1, 1, 4, 4, 1, 3, 2, 3, 4, 1, 2, 1, 2, 1]) rfl

private theorem hp3_10_5 : HalfPair4 (2 ^ 10 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 3, 2, 1, 2, 1, 2, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 2, 3, 1, 2, 4, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp3_12_3 : HalfPair4 (2 ^ 12 * 3 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 3, 2, 1, 2, 1, 1, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 1, 3, 1, 2, 4, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp3_4_12 : HalfPair4 (2 ^ 4 * 3 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 4, 3, 1, 1, 3, 2, 2, 1, 1, 4, 1, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 4, 4, 1, 3, 1, 1, 3, 1, 4, 1, 1, 2, 1, 1, 4, 1, 4]) rfl

private theorem hp3_5_11 : HalfPair4 (2 ^ 5 * 3 ^ 11) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 1, 1, 4, 3, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3]) (v := [1, 3, 1, 4, 1, 3, 1, 1, 3, 4, 1, 2, 4, 2, 4, 2, 3, 1]) rfl

private theorem hp3_7_9 : HalfPair4 (2 ^ 7 * 3 ^ 9) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 3, 4, 4, 4, 1, 1, 1, 2, 1, 1, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 2, 4, 4, 4, 3, 2, 4, 2, 3, 1]) rfl

private theorem hp3_9_7 : HalfPair4 (2 ^ 9 * 3 ^ 7) :=
  hp3_5_3.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_10_6 : HalfPair4 (2 ^ 10 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 1, 3, 1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 2, 4, 4, 4, 1, 3, 1, 1, 4, 4, 4]) rfl

private theorem hp3_14_2 : HalfPair4 (2 ^ 14 * 3 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 2, 3, 3, 1, 2, 2, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 1, 3, 1, 3, 4, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp3_16_0 : HalfPair4 (2 ^ 16 * 3 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 4, 3, 3, 4, 1, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 3, 4, 1, 2, 1, 2, 2, 3]) rfl

private theorem hp3_5_12 : HalfPair4 (2 ^ 5 * 3 ^ 12) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 3, 4, 4, 1, 2, 1, 2, 2, 3, 3, 1, 3]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 4, 4, 3, 3, 4, 1, 3, 1, 3, 3, 1]) rfl

private theorem hp3_6_11 : HalfPair4 (2 ^ 6 * 3 ^ 11) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 2, 2, 3, 4, 1, 4, 4, 3, 3, 4]) (v := [1, 2, 1, 1, 3, 1, 2, 4, 1, 3, 1, 4, 3, 4, 4, 1, 2, 1, 2, 1]) rfl

private theorem hp3_9_8 : HalfPair4 (2 ^ 9 * 3 ^ 8) :=
  hp3_5_3.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_10_7 : HalfPair4 (2 ^ 10 * 3 ^ 7) :=
  hp3_5_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_11_6 : HalfPair4 (2 ^ 11 * 3 ^ 6) :=
  hp3_5_3.cone_mul_two rfl rfl

private theorem hp3_12_5 : HalfPair4 (2 ^ 12 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 3, 3, 1, 1, 3, 1, 4, 3, 1]) (v := [1, 2, 2, 3, 4, 3, 1, 2, 1, 3, 1, 1, 3, 4, 1, 3]) rfl

private theorem hp3_13_4 : HalfPair4 (2 ^ 13 * 3 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 4, 2, 3, 1, 1, 1, 2, 1, 2, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 2, 4, 2, 1, 2, 1]) rfl

private theorem hp3_14_3 : HalfPair4 (2 ^ 14 * 3 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 1, 3, 2, 1, 2, 1, 3, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 3, 3, 1, 2, 4, 3, 1, 3, 1, 3, 1]) rfl

private theorem hp3_16_1 : HalfPair4 (2 ^ 16 * 3 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 4, 2, 4, 1, 4, 1, 1, 3]) (v := [1, 2, 2, 2, 1, 3, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 1]) rfl

private theorem hp3_5_13 : HalfPair4 (2 ^ 5 * 3 ^ 13) :=
  hp3_3_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_6_12 : HalfPair4 (2 ^ 6 * 3 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 4, 3, 1, 1, 1, 2, 1, 4, 3, 1, 2, 1, 4, 3, 1, 4]) (v := [1, 3, 1, 4, 4, 1, 3, 2, 4, 4, 1, 3, 3, 3, 4, 2, 2, 1]) rfl

private theorem hp3_7_11 : HalfPair4 (2 ^ 7 * 3 ^ 11) :=
  hp3_4_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_8_10 : HalfPair4 (2 ^ 8 * 3 ^ 10) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 1, 1, 4, 1, 3, 4, 1, 2, 1, 3, 3, 4]) (v := [1, 3, 1, 3, 1, 3, 4, 1, 1, 2, 2, 4, 3, 3, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp3_9_9 : HalfPair4 (2 ^ 9 * 3 ^ 9) :=
  hp3_5_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_10_8 : HalfPair4 (2 ^ 10 * 3 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 4, 4]) (v := [1, 3, 1, 4, 1, 4, 1, 3, 2, 3, 1, 1, 3, 1, 1, 3, 4, 1, 2, 1]) rfl

private theorem hp3_11_7 : HalfPair4 (2 ^ 11 * 3 ^ 7) :=
  hp3_6_3.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_12_6 : HalfPair4 (2 ^ 12 * 3 ^ 6) :=
  hp3_5_3.cone_mul_four rfl rfl

private theorem hp3_13_5 : HalfPair4 (2 ^ 13 * 3 ^ 5) :=
  hp3_7_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_4 : HalfPair4 (2 ^ 14 * 3 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 2, 1, 3, 3, 4, 4, 4]) (v := [1, 2, 2, 3, 4, 3, 1, 2, 3, 1, 2, 1, 2, 1, 3, 1, 2, 1]) rfl

private theorem hp3_16_2 : HalfPair4 (2 ^ 16 * 3 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 4, 4, 4, 3, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 2, 1, 3]) rfl

private theorem hp3_17_1 : HalfPair4 (2 ^ 17 * 3 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 3, 1, 2, 1, 2, 2, 2, 1, 4, 4]) (v := [1, 2, 1, 1, 1, 2, 2, 3, 3, 4, 1, 4, 4, 1, 2, 1]) rfl

private theorem hp3_18_0 : HalfPair4 (2 ^ 18 * 3 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 1, 3, 1, 3, 4, 1, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 1, 1, 3, 3, 1, 2, 1, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp3_5_14 : HalfPair4 (2 ^ 5 * 3 ^ 14) :=
  hp3_3_6.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_6_13 : HalfPair4 (2 ^ 6 * 3 ^ 13) :=
  hp3_3_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_7_12 : HalfPair4 (2 ^ 7 * 3 ^ 12) :=
  hp3_3_6.cone_mul_two rfl rfl

private theorem hp3_8_11 : HalfPair4 (2 ^ 8 * 3 ^ 11) :=
  hp3_4_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_9_10 : HalfPair4 (2 ^ 9 * 3 ^ 10) :=
  hp3_4_5.cone_mul_two rfl rfl

private theorem hp3_10_9 : HalfPair4 (2 ^ 10 * 3 ^ 9) :=
  hp3_5_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_11_8 : HalfPair4 (2 ^ 11 * 3 ^ 8) :=
  hp3_5_4.cone_mul_two rfl rfl

private theorem hp3_12_7 : HalfPair4 (2 ^ 12 * 3 ^ 7) :=
  hp3_6_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_6 : HalfPair4 (2 ^ 13 * 3 ^ 6) :=
  hp3_6_3.cone_mul_two rfl rfl

private theorem hp3_14_5 : HalfPair4 (2 ^ 14 * 3 ^ 5) :=
  hp3_7_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_4 : HalfPair4 (2 ^ 15 * 3 ^ 4) :=
  hp3_7_2.cone_mul_two rfl rfl

private theorem hp3_18_1 : HalfPair4 (2 ^ 18 * 3 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 4, 4, 3, 1, 3, 2, 2, 1, 1, 4]) (v := [1, 2, 2, 3, 1, 3, 4, 4, 2, 3, 1, 4, 1, 1, 2, 1]) rfl

private theorem hp3_19_0 : HalfPair4 (2 ^ 19 * 3 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 3, 1, 3, 4, 1, 3, 1, 2, 1, 2, 1]) (v := [1, 2, 2, 3, 3, 1, 3, 3, 1, 2, 2, 3, 3, 4]) rfl

private theorem hp3_6_14 : HalfPair4 (2 ^ 6 * 3 ^ 14) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 3, 1, 3, 1, 2, 1, 4, 3, 1, 3, 1, 3, 4, 1, 3, 1, 4]) (v := [1, 2, 2, 3, 3, 1, 3, 4, 4, 4, 1, 3, 4, 3, 1, 4, 3, 2, 2, 1]) rfl

private theorem hp3_7_13 : HalfPair4 (2 ^ 7 * 3 ^ 13) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 4, 3, 2, 3, 3, 3, 1, 2, 3, 4, 4, 2, 2, 1]) (v := [1, 3, 1, 3, 4, 1, 3, 1, 3, 1, 3, 1, 2, 1, 3, 2, 1, 4, 4, 3, 1, 4]) rfl

private theorem hp3_8_12 : HalfPair4 (2 ^ 8 * 3 ^ 12) :=
  hp3_3_6.cone_mul_four rfl rfl

private theorem hp3_9_11 : HalfPair4 (2 ^ 9 * 3 ^ 11) :=
  hp3_5_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_10_10 : HalfPair4 (2 ^ 10 * 3 ^ 10) :=
  hp3_4_5.cone_mul_four rfl rfl

private theorem hp3_11_9 : HalfPair4 (2 ^ 11 * 3 ^ 9) :=
  hp3_6_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_12_8 : HalfPair4 (2 ^ 12 * 3 ^ 8) :=
  hp3_5_4.cone_mul_four rfl rfl

private theorem hp3_13_7 : HalfPair4 (2 ^ 13 * 3 ^ 7) :=
  hp3_7_3.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_6 : HalfPair4 (2 ^ 14 * 3 ^ 6) :=
  hp3_6_3.cone_mul_four rfl rfl

private theorem hp3_15_5 : HalfPair4 (2 ^ 15 * 3 ^ 5) :=
  hp3_8_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_4 : HalfPair4 (2 ^ 16 * 3 ^ 4) :=
  hp3_7_2.cone_mul_four rfl rfl

private theorem hp3_17_3 : HalfPair4 (2 ^ 17 * 3 ^ 3) :=
  hp3_9_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_18_2 : HalfPair4 (2 ^ 18 * 3 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 4, 4, 1, 1, 1, 4, 3, 1, 3, 1, 1, 4]) (v := [1, 3, 3, 1, 4, 4, 3, 2, 3, 4, 2, 3, 1, 1, 2, 1]) rfl

private theorem hp3_19_1 : HalfPair4 (2 ^ 19 * 3 ^ 1) :=
  hp3_10_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_0 : HalfPair4 (2 ^ 20 * 3 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 3, 1, 3, 4, 3, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 3, 1, 3, 3, 1, 2, 1, 3, 3, 1, 1, 3, 1]) rfl

private theorem hp3_6_15 : HalfPair4 (2 ^ 6 * 3 ^ 15) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 1, 3, 1, 1, 3, 1, 2, 1, 3, 1, 3, 4, 1, 3, 3, 1, 3, 4]) (v := [1, 3, 1, 1, 3, 1, 3, 2, 3, 1, 1, 3, 3, 3, 2, 4, 3, 3, 1, 3, 3, 1, 2, 1]) rfl

private theorem hp3_7_14 : HalfPair4 (2 ^ 7 * 3 ^ 14) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 2, 1, 3, 1, 3, 2, 2, 2, 2, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 2, 4, 2, 3, 1, 2, 4, 3, 3, 2, 3, 1, 4, 1, 4]) rfl

private theorem hp3_8_13 : HalfPair4 (2 ^ 8 * 3 ^ 13) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 3, 1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1, 3, 1, 4, 1, 1, 2, 1]) (v := [1, 3, 1, 4, 1, 4, 1, 3, 2, 3, 3, 3, 1, 2, 4, 2, 3, 2, 2, 1, 1, 4]) rfl

private theorem hp3_9_12 : HalfPair4 (2 ^ 9 * 3 ^ 12) :=
  hp3_5_5.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_10_11 : HalfPair4 (2 ^ 10 * 3 ^ 11) :=
  hp3_5_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_11_10 : HalfPair4 (2 ^ 11 * 3 ^ 10) :=
  hp3_5_5.cone_mul_two rfl rfl

private theorem hp3_12_9 : HalfPair4 (2 ^ 12 * 3 ^ 9) :=
  hp3_6_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_8 : HalfPair4 (2 ^ 13 * 3 ^ 8) :=
  hp3_6_4.cone_mul_two rfl rfl

private theorem hp3_14_7 : HalfPair4 (2 ^ 14 * 3 ^ 7) :=
  hp3_7_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_6 : HalfPair4 (2 ^ 15 * 3 ^ 6) :=
  hp3_7_3.cone_mul_two rfl rfl

private theorem hp3_16_5 : HalfPair4 (2 ^ 16 * 3 ^ 5) :=
  hp3_8_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_4 : HalfPair4 (2 ^ 17 * 3 ^ 4) :=
  hp3_8_2.cone_mul_two rfl rfl

private theorem hp3_18_3 : HalfPair4 (2 ^ 18 * 3 ^ 3) :=
  hp3_9_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_19_2 : HalfPair4 (2 ^ 19 * 3 ^ 2) :=
  hp3_9_1.cone_mul_two rfl rfl

private theorem hp3_20_1 : HalfPair4 (2 ^ 20 * 3 ^ 1) :=
  hp3_10_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_0 : HalfPair4 (2 ^ 21 * 3 ^ 0) :=
  hp3_10_0.cone_mul_two rfl rfl

private theorem hp3_6_16 : HalfPair4 (2 ^ 6 * 3 ^ 16) :=
  hp3_2_8.cone_mul_four rfl rfl

private theorem hp3_7_15 : HalfPair4 (2 ^ 7 * 3 ^ 15) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 1, 2, 2, 4, 3, 1, 3, 1, 3, 3, 1, 2, 4, 3, 3, 1, 3, 1, 3]) (v := [1, 2, 2, 3, 2, 4, 1, 3, 4, 2, 3, 3, 1, 3, 2, 1, 2, 1, 2, 1, 3, 4, 3, 1]) rfl

private theorem hp3_8_14 : HalfPair4 (2 ^ 8 * 3 ^ 14) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 4, 1, 4, 1, 1, 3, 2, 1, 2, 1, 1, 4, 1, 3, 1, 2, 4, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 2, 2, 2, 2, 1, 1, 3, 1, 2, 4, 1, 1, 2, 2, 3, 2, 1, 2, 1, 4, 4]) rfl

private theorem hp3_9_13 : HalfPair4 (2 ^ 9 * 3 ^ 13) :=
  hp3_5_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_10_12 : HalfPair4 (2 ^ 10 * 3 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 1, 3, 1, 2, 4, 3, 4, 4, 3, 1, 1, 3, 4, 2, 3]) (v := [1, 3, 1, 3, 2, 2, 2, 3, 2, 1, 2, 1, 2, 1, 2, 1, 3, 1, 3, 1, 1, 4, 3, 1, 3, 1]) rfl

private theorem hp3_11_11 : HalfPair4 (2 ^ 11 * 3 ^ 11) :=
  hp3_6_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_12_10 : HalfPair4 (2 ^ 12 * 3 ^ 10) :=
  hp3_5_5.cone_mul_four rfl rfl

private theorem hp3_13_9 : HalfPair4 (2 ^ 13 * 3 ^ 9) :=
  hp3_7_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_8 : HalfPair4 (2 ^ 14 * 3 ^ 8) :=
  hp3_6_4.cone_mul_four rfl rfl

private theorem hp3_15_7 : HalfPair4 (2 ^ 15 * 3 ^ 7) :=
  hp3_8_3.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_6 : HalfPair4 (2 ^ 16 * 3 ^ 6) :=
  hp3_7_3.cone_mul_four rfl rfl

private theorem hp3_17_5 : HalfPair4 (2 ^ 17 * 3 ^ 5) :=
  hp3_9_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_18_4 : HalfPair4 (2 ^ 18 * 3 ^ 4) :=
  hp3_8_2.cone_mul_four rfl rfl

private theorem hp3_19_3 : HalfPair4 (2 ^ 19 * 3 ^ 3) :=
  hp3_10_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_2 : HalfPair4 (2 ^ 20 * 3 ^ 2) :=
  hp3_9_1.cone_mul_four rfl rfl

private theorem hp3_21_1 : HalfPair4 (2 ^ 21 * 3 ^ 1) :=
  hp3_11_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_22_0 : HalfPair4 (2 ^ 22 * 3 ^ 0) :=
  hp3_10_0.cone_mul_four rfl rfl

private theorem hp3_7_16 : HalfPair4 (2 ^ 7 * 3 ^ 16) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 3, 1, 1, 3, 1, 1, 1, 3, 3, 1, 3, 1, 1, 3, 1, 1, 2, 1, 3, 4, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 4, 3, 1, 3, 1, 1, 3, 2, 3, 1, 3, 3, 1, 1, 3, 1, 1, 4, 3, 1, 2, 1, 1, 4]) rfl

private theorem hp3_8_15 : HalfPair4 (2 ^ 8 * 3 ^ 15) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 4, 4, 2, 3, 1, 2, 4, 2, 1, 2, 1, 1, 3, 4, 2, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 4, 4, 1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 2, 4, 1, 1, 4, 3, 1, 4, 2, 4]) rfl

private theorem hp3_9_14 : HalfPair4 (2 ^ 9 * 3 ^ 14) :=
  hp3_5_6.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_10_13 : HalfPair4 (2 ^ 10 * 3 ^ 13) :=
  hp3_5_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_11_12 : HalfPair4 (2 ^ 11 * 3 ^ 12) :=
  hp3_5_6.cone_mul_two rfl rfl

private theorem hp3_12_11 : HalfPair4 (2 ^ 12 * 3 ^ 11) :=
  hp3_6_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_10 : HalfPair4 (2 ^ 13 * 3 ^ 10) :=
  hp3_6_5.cone_mul_two rfl rfl

private theorem hp3_14_9 : HalfPair4 (2 ^ 14 * 3 ^ 9) :=
  hp3_7_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_8 : HalfPair4 (2 ^ 15 * 3 ^ 8) :=
  hp3_7_4.cone_mul_two rfl rfl

private theorem hp3_16_7 : HalfPair4 (2 ^ 16 * 3 ^ 7) :=
  hp3_8_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_6 : HalfPair4 (2 ^ 17 * 3 ^ 6) :=
  hp3_8_3.cone_mul_two rfl rfl

private theorem hp3_18_5 : HalfPair4 (2 ^ 18 * 3 ^ 5) :=
  hp3_9_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_19_4 : HalfPair4 (2 ^ 19 * 3 ^ 4) :=
  hp3_9_2.cone_mul_two rfl rfl

private theorem hp3_20_3 : HalfPair4 (2 ^ 20 * 3 ^ 3) :=
  hp3_10_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_2 : HalfPair4 (2 ^ 21 * 3 ^ 2) :=
  hp3_10_1.cone_mul_two rfl rfl

private theorem hp3_22_1 : HalfPair4 (2 ^ 22 * 3 ^ 1) :=
  hp3_11_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_23_0 : HalfPair4 (2 ^ 23 * 3 ^ 0) :=
  hp3_11_0.cone_mul_two rfl rfl

private theorem hp3_7_17 : HalfPair4 (2 ^ 7 * 3 ^ 17) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 2, 3, 4, 1, 3, 3, 4, 3, 3, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3, 3, 1, 3]) (v := [1, 2, 1, 1, 4, 1, 3, 1, 4, 3, 1, 2, 1, 2, 1, 2, 1, 3, 2, 4, 2, 4, 3, 3, 1, 3, 3, 1]) rfl

private theorem hp3_8_16 : HalfPair4 (2 ^ 8 * 3 ^ 16) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 1, 1, 4, 4, 1, 2, 1, 1, 4, 3, 1, 2, 1, 1, 4, 4, 3, 1, 1, 1, 2, 1]) (v := [1, 3, 1, 3, 1, 3, 4, 1, 1, 2, 1, 4, 4, 1, 1, 2, 1, 3, 4, 1, 1, 2, 1, 3, 1, 3, 2, 4]) rfl

private theorem hp3_9_15 : HalfPair4 (2 ^ 9 * 3 ^ 15) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 1, 3, 1, 3, 1, 4, 4, 2, 3, 4, 1, 1, 1, 2, 1, 3, 1, 3, 3, 4]) (v := [1, 2, 1, 1, 4, 4, 3, 2, 3, 4, 1, 2, 1, 1, 1, 4, 3, 2, 4, 4, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp3_10_14 : HalfPair4 (2 ^ 10 * 3 ^ 14) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 1, 4, 2, 1, 3, 1, 1, 3, 4, 1, 3, 1, 1, 2, 1, 2, 3, 1, 1, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 2, 3, 1, 1, 3, 1, 4, 3, 1, 1, 4, 2, 1, 3, 1, 1, 3, 2, 3, 1]) rfl

private theorem hp3_11_13 : HalfPair4 (2 ^ 11 * 3 ^ 13) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 2, 4, 1, 4, 1, 1, 3, 3, 3, 1, 3, 4, 2, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 1, 2, 1, 3, 3, 1, 2, 1, 2, 4, 1, 4]) rfl

private theorem hp3_12_12 : HalfPair4 (2 ^ 12 * 3 ^ 12) :=
  hp3_5_6.cone_mul_four rfl rfl

private theorem hp3_13_11 : HalfPair4 (2 ^ 13 * 3 ^ 11) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 2, 4, 3, 2, 4, 2, 4, 1, 4, 1, 1, 3, 4, 3, 1, 2, 1, 3]) (v := [1, 3, 2, 1, 3, 1, 3, 4, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 1, 3, 1, 3, 3, 3, 1]) rfl

private theorem hp3_14_10 : HalfPair4 (2 ^ 14 * 3 ^ 10) :=
  hp3_6_5.cone_mul_four rfl rfl

private theorem hp3_15_9 : HalfPair4 (2 ^ 15 * 3 ^ 9) :=
  hp3_8_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_8 : HalfPair4 (2 ^ 16 * 3 ^ 8) :=
  hp3_7_4.cone_mul_four rfl rfl

private theorem hp3_17_7 : HalfPair4 (2 ^ 17 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 4, 4, 3, 1, 1, 3, 1, 3, 1, 2, 1, 3, 1, 4, 2, 4]) (v := [1, 2, 1, 1, 3, 1, 2, 3, 4, 4, 1, 1, 3, 2, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp3_18_6 : HalfPair4 (2 ^ 18 * 3 ^ 6) :=
  hp3_8_3.cone_mul_four rfl rfl

private theorem hp3_19_5 : HalfPair4 (2 ^ 19 * 3 ^ 5) :=
  hp3_10_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_4 : HalfPair4 (2 ^ 20 * 3 ^ 4) :=
  hp3_9_2.cone_mul_four rfl rfl

private theorem hp3_21_3 : HalfPair4 (2 ^ 21 * 3 ^ 3) :=
  hp3_11_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_22_2 : HalfPair4 (2 ^ 22 * 3 ^ 2) :=
  hp3_10_1.cone_mul_four rfl rfl

private theorem hp3_23_1 : HalfPair4 (2 ^ 23 * 3 ^ 1) :=
  hp3_12_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_24_0 : HalfPair4 (2 ^ 24 * 3 ^ 0) :=
  hp3_11_0.cone_mul_four rfl rfl

private theorem hp3_7_18 : HalfPair4 (2 ^ 7 * 3 ^ 18) :=
  hp3_3_9.cone_mul_two rfl rfl

private theorem hp3_8_17 : HalfPair4 (2 ^ 8 * 3 ^ 17) :=
  halfPair4_of_check (w := [4, 3, 3, 2, 2, 2, 3, 4, 3, 1, 2, 1, 3, 1, 3, 2, 4, 4, 3, 1, 4, 3, 1, 3]) (v := [1, 2, 1, 2, 1, 3, 1, 4, 1, 3, 1, 3, 1, 3, 3, 3, 2, 3, 1, 3, 4, 4, 2, 2, 1, 3, 3, 1]) rfl

private theorem hp3_9_16 : HalfPair4 (2 ^ 9 * 3 ^ 16) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 4, 3, 2, 4, 1, 1, 2, 1, 3, 1, 3, 3, 1, 4, 3, 1, 1, 2, 1, 1, 3, 1]) (v := [1, 2, 2, 2, 2, 3, 1, 3, 4, 1, 1, 1, 2, 1, 1, 4, 4, 3, 1, 3, 3, 4, 1, 1, 4, 1, 1, 3]) rfl

private theorem hp3_10_15 : HalfPair4 (2 ^ 10 * 3 ^ 15) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 2, 3, 1, 2, 1, 2, 1, 4, 4, 3, 4, 1, 1, 2, 1, 3, 4, 1, 1, 2, 1, 2, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 1, 1, 3, 3, 4, 4, 1, 2, 1, 2, 1, 2, 1, 1, 4, 3, 1, 2, 1, 1, 4, 2, 1, 3]) rfl

private theorem hp3_11_14 : HalfPair4 (2 ^ 11 * 3 ^ 14) :=
  halfPair4_of_check (w := [4, 4, 1, 4, 3, 3, 1, 3, 2, 1, 2, 1, 1, 4, 3, 1, 3, 2, 3, 1, 2, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 4, 3, 4, 1, 3, 3, 1, 2, 4, 1, 1, 2, 1, 3, 3, 1, 1, 1, 3, 2, 1, 3, 2, 3, 1]) rfl

private theorem hp3_12_13 : HalfPair4 (2 ^ 12 * 3 ^ 13) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 1, 3, 2, 2, 1, 2, 1, 3, 4, 4, 3, 3, 2, 2, 1, 1, 1, 2, 1, 3, 1, 3]) (v := [1, 3, 2, 1, 2, 2, 3, 1, 4, 3, 3, 1, 3, 1, 2, 1, 2, 1, 3, 1, 4, 2, 4, 4, 3, 1]) rfl

private theorem hp3_13_12 : HalfPair4 (2 ^ 13 * 3 ^ 12) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1, 1, 3, 1, 3, 1, 2, 3, 1, 1, 3, 1, 1, 3, 1, 2, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 4, 4, 3, 1, 1, 3, 2, 3, 2, 1, 3, 1, 1, 3, 1, 1, 3, 3, 4]) rfl

private theorem hp3_14_11 : HalfPair4 (2 ^ 14 * 3 ^ 11) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 2, 2, 3, 1, 3, 1, 2, 4, 1, 3, 2, 2, 2, 2, 2, 3, 1, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 4, 1, 3, 2, 3, 2, 1, 2, 2, 3, 1, 4, 1, 4, 1, 3, 2, 2, 1]) rfl

private theorem hp3_15_10 : HalfPair4 (2 ^ 15 * 3 ^ 10) :=
  hp3_8_4.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_16_9 : HalfPair4 (2 ^ 16 * 3 ^ 9) :=
  hp3_8_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_8 : HalfPair4 (2 ^ 17 * 3 ^ 8) :=
  hp3_8_4.cone_mul_two rfl rfl

private theorem hp3_18_7 : HalfPair4 (2 ^ 18 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 2, 1, 3, 1, 2, 1, 3, 4, 1, 4, 1, 1, 2, 2, 2, 1, 2, 3, 1]) (v := [1, 2, 2, 4, 3, 1, 4, 4, 4, 3, 1, 2, 2, 2, 1, 1, 4, 1, 4, 2, 1, 3]) rfl

private theorem hp3_19_6 : HalfPair4 (2 ^ 19 * 3 ^ 6) :=
  hp3_10_2.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_20_5 : HalfPair4 (2 ^ 20 * 3 ^ 5) :=
  hp3_10_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_4 : HalfPair4 (2 ^ 21 * 3 ^ 4) :=
  hp3_10_2.cone_mul_two rfl rfl

private theorem hp3_22_3 : HalfPair4 (2 ^ 22 * 3 ^ 3) :=
  hp3_11_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_23_2 : HalfPair4 (2 ^ 23 * 3 ^ 2) :=
  hp3_11_1.cone_mul_two rfl rfl

private theorem hp3_24_1 : HalfPair4 (2 ^ 24 * 3 ^ 1) :=
  hp3_12_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_25_0 : HalfPair4 (2 ^ 25 * 3 ^ 0) :=
  hp3_12_0.cone_mul_two rfl rfl

private theorem hp3_8_18 : HalfPair4 (2 ^ 8 * 3 ^ 18) :=
  hp3_3_9.cone_mul_four rfl rfl

private theorem hp3_9_17 : HalfPair4 (2 ^ 9 * 3 ^ 17) :=
  hp3_5_8.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_10_16 : HalfPair4 (2 ^ 10 * 3 ^ 16) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 1, 4, 3, 1, 1, 3, 1, 3, 1, 1, 4, 4, 3, 2, 3, 1, 1, 3, 2, 3, 2, 3]) (v := [1, 3, 1, 3, 1, 4, 3, 4, 1, 1, 3, 2, 3, 1, 1, 2, 1, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp3_11_15 : HalfPair4 (2 ^ 11 * 3 ^ 15) :=
  hp3_6_7.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_12_14 : HalfPair4 (2 ^ 12 * 3 ^ 14) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 4, 4, 2, 1, 2, 2, 3, 4, 4, 1, 3, 1, 3, 1, 3]) (v := [1, 2, 2, 3, 4, 4, 4, 3, 1, 3, 1, 2, 1, 2, 4, 1, 3, 1, 3, 1, 2, 2, 3, 4, 3, 1]) rfl

private theorem hp3_13_13 : HalfPair4 (2 ^ 13 * 3 ^ 13) :=
  hp3_7_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_12 : HalfPair4 (2 ^ 14 * 3 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 1, 2, 3, 1, 1, 1, 3, 3, 1, 2, 1, 2, 3, 1, 1, 1, 3, 1, 1, 2, 1, 2, 3, 1]) (v := [1, 3, 1, 3, 1, 3, 4, 2, 1, 3, 2, 3, 1, 3, 4, 2, 1, 3, 2, 3, 1, 1, 4, 2, 1, 3]) rfl

private theorem hp3_15_11 : HalfPair4 (2 ^ 15 * 3 ^ 11) :=
  hp3_8_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_10 : HalfPair4 (2 ^ 16 * 3 ^ 10) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 3, 1, 4, 2, 1, 3, 4, 1, 2, 1, 4, 3, 1, 1, 3, 1, 4, 4]) (v := [1, 3, 1, 4, 1, 4, 1, 3, 2, 2, 1, 2, 3, 1, 4, 4, 4, 1, 3, 1, 1, 3, 4, 1, 2, 1]) rfl

private theorem hp3_17_9 : HalfPair4 (2 ^ 17 * 3 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 1, 4, 1, 1, 2, 1, 2, 4, 4, 1, 2, 2, 3, 2, 1, 2, 1, 3, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 2, 2, 1, 1, 4, 2, 1, 2, 1, 4, 4, 1, 3, 1, 2, 4, 3, 1, 3]) rfl

private theorem hp3_18_8 : HalfPair4 (2 ^ 18 * 3 ^ 8) :=
  hp3_8_4.cone_mul_four rfl rfl

private theorem hp3_19_7 : HalfPair4 (2 ^ 19 * 3 ^ 7) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 3, 1, 2, 2, 2, 1, 1, 4, 1, 3, 2, 3, 3, 4, 4, 1, 2, 1]) (v := [1, 3, 1, 1, 4, 3, 4, 4, 1, 4, 1, 1, 2, 2, 3, 1, 3, 1, 2, 1, 2, 1, 4, 4]) rfl

private theorem hp3_20_6 : HalfPair4 (2 ^ 20 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 4, 3, 2, 4, 1, 1, 3, 1, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 3, 4, 1, 4, 2, 4, 2, 3, 4, 1, 1, 1, 2, 1, 1, 3, 2, 3, 2, 3, 1]) rfl

private theorem hp3_21_5 : HalfPair4 (2 ^ 21 * 3 ^ 5) :=
  hp3_11_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_22_4 : HalfPair4 (2 ^ 22 * 3 ^ 4) :=
  hp3_10_2.cone_mul_four rfl rfl

private theorem hp3_23_3 : HalfPair4 (2 ^ 23 * 3 ^ 3) :=
  hp3_12_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_24_2 : HalfPair4 (2 ^ 24 * 3 ^ 2) :=
  hp3_11_1.cone_mul_four rfl rfl

private theorem hp3_25_1 : HalfPair4 (2 ^ 25 * 3 ^ 1) :=
  hp3_13_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_26_0 : HalfPair4 (2 ^ 26 * 3 ^ 0) :=
  hp3_12_0.cone_mul_four rfl rfl

private theorem hp3_8_19 : HalfPair4 (2 ^ 8 * 3 ^ 19) :=
  hp3_4_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_9_18 : HalfPair4 (2 ^ 9 * 3 ^ 18) :=
  hp3_4_9.cone_mul_two rfl rfl

private theorem hp3_10_17 : HalfPair4 (2 ^ 10 * 3 ^ 17) :=
  hp3_5_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_11_16 : HalfPair4 (2 ^ 11 * 3 ^ 16) :=
  hp3_5_8.cone_mul_two rfl rfl

private theorem hp3_12_15 : HalfPair4 (2 ^ 12 * 3 ^ 15) :=
  hp3_6_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_14 : HalfPair4 (2 ^ 13 * 3 ^ 14) :=
  hp3_6_7.cone_mul_two rfl rfl

private theorem hp3_14_13 : HalfPair4 (2 ^ 14 * 3 ^ 13) :=
  hp3_7_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_12 : HalfPair4 (2 ^ 15 * 3 ^ 12) :=
  hp3_7_6.cone_mul_two rfl rfl

private theorem hp3_16_11 : HalfPair4 (2 ^ 16 * 3 ^ 11) :=
  hp3_8_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_10 : HalfPair4 (2 ^ 17 * 3 ^ 10) :=
  hp3_8_5.cone_mul_two rfl rfl

private theorem hp3_18_9 : HalfPair4 (2 ^ 18 * 3 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 2, 1, 1, 3, 2, 3, 2, 1, 2, 2, 3, 1, 1, 2, 2, 2, 2, 3, 1, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 4, 1, 1, 3, 1, 3, 1, 2, 4, 1, 3, 1, 1, 4, 1, 4, 1, 3, 2, 2, 1]) rfl

private theorem hp3_19_8 : HalfPair4 (2 ^ 19 * 3 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 1, 3, 1, 1, 2, 1, 2, 3, 1, 3, 4, 1, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 3, 1, 1, 4, 1, 1, 3, 2, 3, 1, 1, 4, 2, 1, 3, 3, 1, 2, 1, 1, 4]) rfl

private theorem hp3_20_7 : HalfPair4 (2 ^ 20 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 4, 3, 1, 1, 2, 2, 2, 2, 3, 1, 1, 2, 2, 4, 3, 2, 1, 2, 2, 3]) (v := [1, 2, 1, 1, 3, 4, 4, 1, 1, 4, 1, 4, 1, 3, 1, 1, 4, 1, 3, 4, 1, 2, 4, 1, 3, 1]) rfl

private theorem hp3_21_6 : HalfPair4 (2 ^ 21 * 3 ^ 6) :=
  hp3_11_2.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_22_5 : HalfPair4 (2 ^ 22 * 3 ^ 5) :=
  hp3_11_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_23_4 : HalfPair4 (2 ^ 23 * 3 ^ 4) :=
  hp3_11_2.cone_mul_two rfl rfl

private theorem hp3_24_3 : HalfPair4 (2 ^ 24 * 3 ^ 3) :=
  hp3_12_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_25_2 : HalfPair4 (2 ^ 25 * 3 ^ 2) :=
  hp3_12_1.cone_mul_two rfl rfl

private theorem hp3_26_1 : HalfPair4 (2 ^ 26 * 3 ^ 1) :=
  hp3_13_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_27_0 : HalfPair4 (2 ^ 27 * 3 ^ 0) :=
  hp3_13_0.cone_mul_two rfl rfl

private theorem hp3_8_20 : HalfPair4 (2 ^ 8 * 3 ^ 20) :=
  hp3_3_10.cone_mul_four rfl rfl

private theorem hp3_9_19 : HalfPair4 (2 ^ 9 * 3 ^ 19) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 3, 4, 1, 2, 3, 1, 3, 4, 1, 1, 3, 3, 3, 1, 3, 1, 3, 2, 4, 1, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 2, 4, 3, 2, 1, 3, 3, 1, 2, 1, 1, 3, 1, 2, 1, 3, 4, 3, 1, 1, 1, 2, 2, 3, 4, 4]) rfl

private theorem hp3_10_18 : HalfPair4 (2 ^ 10 * 3 ^ 18) :=
  hp3_4_9.cone_mul_four rfl rfl

private theorem hp3_11_17 : HalfPair4 (2 ^ 11 * 3 ^ 17) :=
  hp3_6_8.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_12_16 : HalfPair4 (2 ^ 12 * 3 ^ 16) :=
  hp3_5_8.cone_mul_four rfl rfl

private theorem hp3_13_15 : HalfPair4 (2 ^ 13 * 3 ^ 15) :=
  hp3_7_7.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_14 : HalfPair4 (2 ^ 14 * 3 ^ 14) :=
  hp3_6_7.cone_mul_four rfl rfl

private theorem hp3_15_13 : HalfPair4 (2 ^ 15 * 3 ^ 13) :=
  hp3_8_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_12 : HalfPair4 (2 ^ 16 * 3 ^ 12) :=
  hp3_7_6.cone_mul_four rfl rfl

private theorem hp3_17_11 : HalfPair4 (2 ^ 17 * 3 ^ 11) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 2, 3, 1, 1, 3, 1, 2, 1, 2, 1, 3, 1, 2, 1, 2, 4, 4, 3, 1, 3, 1, 3, 2, 4]) (v := [1, 2, 2, 3, 2, 1, 3, 1, 1, 3, 3, 4, 4, 4, 2, 1, 2, 1, 3, 1, 3, 4, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp3_18_10 : HalfPair4 (2 ^ 18 * 3 ^ 10) :=
  hp3_8_5.cone_mul_four rfl rfl

private theorem hp3_19_9 : HalfPair4 (2 ^ 19 * 3 ^ 9) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1, 4, 3, 1, 1, 1, 3, 1, 3, 1, 3, 1, 2, 2, 3, 2, 4]) (v := [1, 2, 1, 3, 4, 2, 1, 3, 2, 4, 4, 1, 3, 2, 3, 2, 3, 4, 4, 1, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp3_20_8 : HalfPair4 (2 ^ 20 * 3 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 3, 1, 1, 3, 3, 1, 3, 4, 3, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 1, 4, 1, 4, 1, 3, 1, 1, 3, 1, 3, 3, 1, 3, 1, 3]) rfl

private theorem hp3_21_7 : HalfPair4 (2 ^ 21 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 2, 2, 3, 1, 3, 1, 3, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 3, 4, 3, 3, 1]) (v := [1, 2, 1, 1, 3, 1, 2, 4, 1, 3, 2, 3, 4, 4, 1, 1, 3, 2, 4, 3, 1, 2, 1, 2, 1, 3]) rfl

private theorem hp3_22_6 : HalfPair4 (2 ^ 22 * 3 ^ 6) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 1, 4, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3, 2, 1, 3, 4, 4, 2, 3, 1]) (v := [1, 3, 1, 3, 2, 2, 2, 2, 1, 2, 4, 2, 4, 3, 3, 1, 2, 3, 1, 3, 1, 2, 1, 1, 1, 3]) rfl

private theorem hp3_23_5 : HalfPair4 (2 ^ 23 * 3 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 1, 4, 3, 2, 4, 4, 3, 4, 1, 2, 1, 2, 3, 1, 1, 3, 1, 1, 1, 3]) (v := [1, 3, 2, 1, 3, 4, 1, 3, 1, 3, 4, 4, 1, 4, 4, 2, 1, 3, 1, 1, 3, 2, 3, 1]) rfl

private theorem hp3_24_4 : HalfPair4 (2 ^ 24 * 3 ^ 4) :=
  hp3_11_2.cone_mul_four rfl rfl

private theorem hp3_25_3 : HalfPair4 (2 ^ 25 * 3 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 1, 1, 3, 1, 4, 2, 4, 1, 1, 2, 1, 3, 1, 2, 2, 3, 2, 1, 2, 1]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 2, 2, 1, 1, 1, 2, 1, 1, 4, 4, 4, 1, 3, 1, 2, 4]) rfl

private theorem hp3_26_2 : HalfPair4 (2 ^ 26 * 3 ^ 2) :=
  hp3_12_1.cone_mul_four rfl rfl

private theorem hp3_27_1 : HalfPair4 (2 ^ 27 * 3 ^ 1) :=
  hp3_14_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_28_0 : HalfPair4 (2 ^ 28 * 3 ^ 0) :=
  hp3_13_0.cone_mul_four rfl rfl

private theorem hp3_9_20 : HalfPair4 (2 ^ 9 * 3 ^ 20) :=
  hp3_4_10.cone_mul_two rfl rfl

private theorem hp3_10_19 : HalfPair4 (2 ^ 10 * 3 ^ 19) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 3, 3, 1, 3, 3, 1, 1, 4, 1, 4, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 3, 3, 1, 2, 1, 2, 1, 3, 3, 1]) (v := [1, 2, 1, 3, 3, 1, 2, 1, 3, 3, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 2, 3, 2, 4, 3, 1, 3, 3, 4, 3, 1, 3]) rfl

private theorem hp3_11_18 : HalfPair4 (2 ^ 11 * 3 ^ 18) :=
  hp3_6_8.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_12_17 : HalfPair4 (2 ^ 12 * 3 ^ 17) :=
  hp3_6_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_16 : HalfPair4 (2 ^ 13 * 3 ^ 16) :=
  hp3_6_8.cone_mul_two rfl rfl

private theorem hp3_14_15 : HalfPair4 (2 ^ 14 * 3 ^ 15) :=
  hp3_7_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_14 : HalfPair4 (2 ^ 15 * 3 ^ 14) :=
  hp3_7_7.cone_mul_two rfl rfl

private theorem hp3_16_13 : HalfPair4 (2 ^ 16 * 3 ^ 13) :=
  hp3_8_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_12 : HalfPair4 (2 ^ 17 * 3 ^ 12) :=
  hp3_8_6.cone_mul_two rfl rfl

private theorem hp3_18_11 : HalfPair4 (2 ^ 18 * 3 ^ 11) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 1, 3, 1, 2, 3, 1, 1, 3, 1, 3, 3, 1, 3, 1, 3, 3, 3, 1, 3, 4, 3, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 3, 1, 1, 3, 2, 1, 3, 1, 1, 3, 3, 1, 3, 4, 3, 1, 2, 1, 3, 3, 1, 2, 1, 3, 4]) rfl

private theorem hp3_19_10 : HalfPair4 (2 ^ 19 * 3 ^ 10) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 1, 3, 1, 3, 3, 4, 2, 2, 1, 3, 1, 2, 2, 2, 1, 1, 3, 1, 2, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 1, 4, 3, 1, 1, 3, 3, 1, 4, 3, 1, 4, 4, 4, 1, 4, 1, 1, 3, 3, 4, 1, 4]) rfl

private theorem hp3_20_9 : HalfPair4 (2 ^ 20 * 3 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 2, 1, 3, 3, 2, 3, 2, 1, 2, 2, 3, 3, 1, 2, 2, 2, 2, 3, 1, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 4, 3, 1, 3, 1, 3, 1, 2, 4, 1, 3, 1, 3, 4, 1, 4, 1, 3, 2, 2, 1]) rfl

private theorem hp3_21_8 : HalfPair4 (2 ^ 21 * 3 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 2, 2, 2, 2, 2, 1, 2, 1, 3, 1, 1, 2, 1, 2, 3, 2, 3, 2, 4, 1, 1, 2, 1]) (v := [1, 2, 2, 4, 3, 1, 4, 1, 4, 1, 4, 3, 3, 1, 1, 4, 2, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 4]) rfl

private theorem hp3_22_7 : HalfPair4 (2 ^ 22 * 3 ^ 7) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 3, 2, 1, 3, 1, 3, 4, 1, 1, 1, 3, 1, 3, 1, 1, 4, 1, 3, 1, 2, 3, 1]) (v := [1, 3, 1, 4, 1, 4, 1, 3, 1, 2, 3, 2, 4, 3, 2, 3, 2, 3, 1, 1, 2, 2, 3, 2, 1, 3]) rfl

private theorem hp3_23_6 : HalfPair4 (2 ^ 23 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 2, 4, 2, 1, 4, 3, 1, 4, 3, 1, 3, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1]) (v := [1, 2, 1, 3, 4, 2, 1, 2, 1, 2, 3, 4, 2, 2, 1, 3, 3, 1, 2, 4, 2, 4, 3, 4]) rfl

private theorem hp3_24_5 : HalfPair4 (2 ^ 24 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 3, 1, 1, 1, 4, 3, 4, 1, 4, 3, 3, 3, 1, 2, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 3, 2, 3, 4, 1, 4, 3, 4, 1, 2, 1, 3, 2, 1, 3, 1, 1, 3]) rfl

private theorem hp3_25_4 : HalfPair4 (2 ^ 25 * 3 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 1, 2, 1, 2, 3, 1, 2, 4, 3, 3, 4, 1, 1, 4, 1, 3, 1, 2, 4]) (v := [1, 2, 1, 1, 1, 3, 3, 4, 2, 1, 3, 2, 1, 2, 1, 2, 1, 4, 3, 1, 1, 2, 2, 3, 2, 1, 2, 1]) rfl

private theorem hp3_26_3 : HalfPair4 (2 ^ 26 * 3 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 1, 3, 2, 3, 1, 4, 3, 1, 2, 1, 3, 3, 2, 2, 1, 2, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 2, 3, 1, 3, 2, 2, 1, 3, 4, 3, 1, 3, 1, 4, 2, 1, 3]) rfl

private theorem hp3_27_2 : HalfPair4 (2 ^ 27 * 3 ^ 2) :=
  hp3_14_0.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_28_1 : HalfPair4 (2 ^ 28 * 3 ^ 1) :=
  hp3_14_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_29_0 : HalfPair4 (2 ^ 29 * 3 ^ 0) :=
  hp3_14_0.cone_mul_two rfl rfl

private theorem hp3_9_21 : HalfPair4 (2 ^ 9 * 3 ^ 21) :=
  hp3_5_10.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_10_20 : HalfPair4 (2 ^ 10 * 3 ^ 20) :=
  hp3_4_10.cone_mul_four rfl rfl

private theorem hp3_11_19 : HalfPair4 (2 ^ 11 * 3 ^ 19) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 4, 2, 2, 1, 1, 1, 2, 2, 3, 1, 3, 1, 4, 4, 2, 1, 2, 1, 2, 4, 1, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 2, 2, 2, 4, 3, 1, 4, 2, 4, 1, 3, 2, 3, 4, 1, 2, 1, 2, 4, 2, 1, 2, 1, 1, 3, 1, 1, 4, 2, 4]) rfl

private theorem hp3_12_18 : HalfPair4 (2 ^ 12 * 3 ^ 18) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 4, 3, 2, 2, 1, 1, 1, 3, 1, 3, 1, 3, 1, 2, 2, 2, 1, 1, 3, 4, 2, 3, 1, 4, 4, 4]) (v := [1, 3, 1, 3, 4, 1, 3, 1, 3, 1, 4, 2, 3, 2, 3, 4, 4, 1, 4, 1, 1, 4, 3, 1, 3, 2, 2, 1, 3, 1, 2, 1]) rfl

private theorem hp3_13_17 : HalfPair4 (2 ^ 13 * 3 ^ 17) :=
  hp3_7_8.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_16 : HalfPair4 (2 ^ 14 * 3 ^ 16) :=
  hp3_6_8.cone_mul_four rfl rfl

private theorem hp3_15_15 : HalfPair4 (2 ^ 15 * 3 ^ 15) :=
  hp3_8_7.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_14 : HalfPair4 (2 ^ 16 * 3 ^ 14) :=
  hp3_7_7.cone_mul_four rfl rfl

private theorem hp3_17_13 : HalfPair4 (2 ^ 17 * 3 ^ 13) :=
  hp3_9_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_18_12 : HalfPair4 (2 ^ 18 * 3 ^ 12) :=
  hp3_8_6.cone_mul_four rfl rfl

private theorem hp3_19_11 : HalfPair4 (2 ^ 19 * 3 ^ 11) :=
  hp3_10_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_10 : HalfPair4 (2 ^ 20 * 3 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 2, 3, 1, 1, 1, 3, 2, 4, 1, 1, 2, 1, 2, 4, 1, 1, 2, 2, 3, 1, 4, 1, 1, 2, 1, 1, 1, 3]) (v := [1, 2, 2, 3, 2, 1, 3, 2, 3, 1, 1, 1, 2, 1, 1, 4, 2, 1, 2, 1, 1, 4, 1, 3, 2, 2, 1, 1, 4, 2, 3, 1]) rfl

private theorem hp3_21_9 : HalfPair4 (2 ^ 21 * 3 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 2, 3, 1, 3, 1, 1, 3, 1, 3, 1, 2, 1, 1, 3, 4, 2, 3, 3, 1, 2, 2, 3]) (v := [1, 3, 1, 3, 1, 3, 4, 1, 3, 2, 3, 1, 1, 3, 4, 4, 1, 1, 4, 3, 1, 3, 1, 3, 4, 1, 3, 1]) rfl

private theorem hp3_22_8 : HalfPair4 (2 ^ 22 * 3 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 1, 1, 3, 2, 1, 2, 1, 2, 1, 3, 1, 1, 4, 3, 1, 1, 3, 1, 3, 1, 2, 4, 1, 4]) (v := [1, 3, 1, 1, 4, 3, 2, 3, 1, 2, 4, 3, 3, 1, 1, 3, 4, 1, 1, 3, 2, 3, 2, 1, 2, 2, 2, 1]) rfl

private theorem hp3_23_7 : HalfPair4 (2 ^ 23 * 3 ^ 7) :=
  hp3_12_3.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_24_6 : HalfPair4 (2 ^ 24 * 3 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 1, 2, 3, 1, 1, 1, 3, 2, 1, 3, 1, 4, 1, 3, 1, 1, 4, 4, 3, 1, 4, 4]) (v := [1, 3, 4, 1, 3, 2, 1, 3, 2, 3, 1, 2, 3, 2, 2, 2, 3, 1, 1, 2, 1, 3, 1, 3, 4, 1, 2, 1]) rfl

private theorem hp3_25_5 : HalfPair4 (2 ^ 25 * 3 ^ 5) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 1, 3, 1, 1, 4, 1, 3, 2, 3, 1, 3, 1, 2, 4]) (v := [1, 3, 1, 4, 1, 4, 1, 4, 1, 4, 2, 4, 1, 1, 3, 1, 1, 2, 2, 3, 1, 3, 2, 3, 2, 1, 2, 1]) rfl

private theorem hp3_26_4 : HalfPair4 (2 ^ 26 * 3 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 1, 2, 1, 2, 1, 2, 3, 2, 3, 2, 4, 2, 1, 3, 2, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 4, 3, 4, 2, 1, 3, 1, 3, 1, 1, 1, 2, 1, 2, 3, 1, 1, 1, 3, 2, 4]) rfl

private theorem hp3_27_3 : HalfPair4 (2 ^ 27 * 3 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 1, 1, 3, 3, 1, 3, 1, 1, 2, 1, 1, 1, 3, 1, 1, 3, 1, 3, 1, 3, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 3, 1, 3, 3, 1, 1, 4, 2, 3, 1, 1, 3, 2, 3, 3, 1, 3]) rfl

private theorem hp3_28_2 : HalfPair4 (2 ^ 28 * 3 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 3, 2, 2, 1, 1, 1, 2, 1, 2, 4, 1, 4, 1, 1, 3, 1, 4, 3, 4]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 3, 1, 4, 2, 4, 2, 1, 2, 2, 2, 1, 1, 3, 2, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp3_29_1 : HalfPair4 (2 ^ 29 * 3 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 2, 1, 2, 3, 1, 2, 1, 3, 1, 1, 3, 4, 1, 3, 3, 1, 2, 2, 3]) (v := [1, 2, 2, 4, 3, 1, 4, 2, 1, 3, 3, 3, 1, 1, 3, 1, 4, 3, 1, 3, 4, 1, 3, 1]) rfl

private theorem hp3_30_0 : HalfPair4 (2 ^ 30 * 3 ^ 0) :=
  hp3_14_0.cone_mul_four rfl rfl

private theorem hp3_9_22 : HalfPair4 (2 ^ 9 * 3 ^ 22) :=
  hp3_5_10.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_10_21 : HalfPair4 (2 ^ 10 * 3 ^ 21) :=
  hp3_5_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_11_20 : HalfPair4 (2 ^ 11 * 3 ^ 20) :=
  hp3_5_10.cone_mul_two rfl rfl

private theorem hp3_12_19 : HalfPair4 (2 ^ 12 * 3 ^ 19) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 2, 3, 2, 3, 4, 1, 3, 2, 1, 4, 4, 3, 2, 3, 2, 2, 1, 1, 1, 2, 1, 1, 3, 2, 2, 1, 1, 4]) (v := [1, 3, 4, 1, 2, 1, 1, 1, 3, 1, 3, 1, 4, 3, 1, 2, 3, 4, 4, 1, 1, 1, 3, 1, 4, 2, 4, 1, 1, 3, 1, 4, 1, 1, 2, 1]) rfl

private theorem hp3_13_18 : HalfPair4 (2 ^ 13 * 3 ^ 18) :=
  hp3_7_8.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_14_17 : HalfPair4 (2 ^ 14 * 3 ^ 17) :=
  hp3_7_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_16 : HalfPair4 (2 ^ 15 * 3 ^ 16) :=
  hp3_7_8.cone_mul_two rfl rfl

private theorem hp3_16_15 : HalfPair4 (2 ^ 16 * 3 ^ 15) :=
  hp3_8_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_14 : HalfPair4 (2 ^ 17 * 3 ^ 14) :=
  hp3_8_7.cone_mul_two rfl rfl

private theorem hp3_18_13 : HalfPair4 (2 ^ 18 * 3 ^ 13) :=
  hp3_9_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_19_12 : HalfPair4 (2 ^ 19 * 3 ^ 12) :=
  hp3_9_6.cone_mul_two rfl rfl

private theorem hp3_20_11 : HalfPair4 (2 ^ 20 * 3 ^ 11) :=
  hp3_10_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_10 : HalfPair4 (2 ^ 21 * 3 ^ 10) :=
  hp3_10_5.cone_mul_two rfl rfl

private theorem hp3_22_9 : HalfPair4 (2 ^ 22 * 3 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 2, 3, 1, 2, 4, 2, 1, 4, 3, 1, 1, 4, 3, 2, 4, 4, 4, 3, 3, 1]) (v := [1, 3, 1, 1, 4, 3, 2, 1, 3, 2, 1, 2, 1, 2, 3, 4, 1, 1, 3, 4, 1, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 3]) rfl

private theorem hp3_23_8 : HalfPair4 (2 ^ 23 * 3 ^ 8) :=
  hp3_12_3.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_24_7 : HalfPair4 (2 ^ 24 * 3 ^ 7) :=
  hp3_12_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_25_6 : HalfPair4 (2 ^ 25 * 3 ^ 6) :=
  hp3_12_3.cone_mul_two rfl rfl

private theorem hp3_26_5 : HalfPair4 (2 ^ 26 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 4, 3, 1, 3, 2, 3, 1, 4, 3, 2, 3, 2, 3, 1, 2, 1, 3, 2, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 3, 3, 1, 1, 1, 3, 4, 1, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 2, 4]) rfl

private theorem hp3_27_4 : HalfPair4 (2 ^ 27 * 3 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 2, 4, 4, 1, 2, 2, 2, 1, 1, 1, 3, 3, 4, 1, 1, 2, 1, 1, 4, 3, 4]) (v := [1, 2, 1, 3, 4, 2, 1, 2, 1, 4, 4, 1, 4, 2, 3, 1, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp3_28_3 : HalfPair4 (2 ^ 28 * 3 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 2, 1, 2, 1, 1, 1, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1, 2, 3, 1, 3, 4, 2, 1, 3]) (v := [1, 3, 1, 1, 2, 1, 2, 4, 2, 3, 1, 2, 1, 3, 1, 4, 2, 4, 2, 1, 3, 3, 1, 2, 1, 2, 3, 1]) rfl

private theorem hp3_29_2 : HalfPair4 (2 ^ 29 * 3 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 3, 2, 3, 2, 4, 3, 1, 3, 1, 4, 1, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 3, 1, 3, 1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 4, 2, 1, 3, 2, 4]) rfl

private theorem hp3_30_1 : HalfPair4 (2 ^ 30 * 3 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 1, 3, 4, 1, 2, 4, 4, 3, 1, 3, 3, 1, 2, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 2, 4, 3, 2, 1, 2, 1, 3, 1, 3, 3, 1, 3, 3, 4, 1, 4]) rfl

private theorem hp3_31_0 : HalfPair4 (2 ^ 31 * 3 ^ 0) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 1, 1, 2, 1, 2, 3, 2, 3, 3, 1, 2, 1, 4, 4, 2, 3, 1, 1, 4]) (v := [1, 3, 1, 4, 1, 3, 1, 1, 4, 2, 1, 3, 1, 3, 1, 3, 4, 4, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp3_10_22 : HalfPair4 (2 ^ 10 * 3 ^ 22) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 4, 2, 3, 2, 3, 1, 1, 3, 4, 1, 2, 2, 3, 3, 4, 3, 1, 2, 1, 1, 4, 2, 4, 3, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 2, 2, 1, 1, 1, 3, 1, 3, 1, 1, 3, 1, 4, 4, 1, 3, 1, 2, 1, 2, 1, 3, 4, 1, 1, 2, 1, 1, 1, 2, 1, 3, 4, 2, 4]) rfl

private theorem hp3_11_21 : HalfPair4 (2 ^ 11 * 3 ^ 21) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 2, 3, 2, 2, 2, 3, 3, 1, 3, 3, 3, 4, 1, 2, 4, 1, 1, 2, 2, 2, 1, 2, 1, 3, 1, 1, 2, 1, 3, 4]) (v := [1, 2, 1, 3, 3, 1, 1, 1, 3, 1, 4, 1, 3, 1, 3, 3, 1, 2, 1, 4, 3, 2, 1, 2, 1, 1, 4, 1, 4, 3, 3, 1, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp3_12_20 : HalfPair4 (2 ^ 12 * 3 ^ 20) :=
  hp3_5_10.cone_mul_four rfl rfl

private theorem hp3_13_19 : HalfPair4 (2 ^ 13 * 3 ^ 19) :=
  hp3_7_9.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_18 : HalfPair4 (2 ^ 14 * 3 ^ 18) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 4, 1, 2, 3, 2, 2, 1, 1, 4, 3, 1, 3, 3, 1, 3, 2, 4, 1, 1, 3, 1, 3, 4, 1, 1, 1, 2, 1, 1, 4]) (v := [1, 3, 3, 1, 4, 3, 2, 1, 3, 1, 4, 1, 1, 2, 1, 3, 3, 1, 3, 3, 1, 1, 1, 2, 1, 1, 3, 2, 4, 3, 2, 4, 1, 1, 2, 1]) rfl

private theorem hp3_15_17 : HalfPair4 (2 ^ 15 * 3 ^ 17) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 1, 4, 3, 2, 1, 2, 2, 2, 2, 3, 3, 1, 3, 1, 1, 3, 1, 3, 4, 1, 3, 4, 3, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 3, 1, 4, 3, 4, 1, 2, 4, 1, 4, 1, 3, 1, 3, 3, 1, 1, 3, 2, 4, 3, 3, 1, 2, 1, 3, 4, 1, 4]) rfl

private theorem hp3_16_16 : HalfPair4 (2 ^ 16 * 3 ^ 16) :=
  hp3_7_8.cone_mul_four rfl rfl

private theorem hp3_17_15 : HalfPair4 (2 ^ 17 * 3 ^ 15) :=
  hp3_9_7.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_18_14 : HalfPair4 (2 ^ 18 * 3 ^ 14) :=
  hp3_8_7.cone_mul_four rfl rfl

private theorem hp3_19_13 : HalfPair4 (2 ^ 19 * 3 ^ 13) :=
  hp3_10_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_12 : HalfPair4 (2 ^ 20 * 3 ^ 12) :=
  hp3_9_6.cone_mul_four rfl rfl

private theorem hp3_21_11 : HalfPair4 (2 ^ 21 * 3 ^ 11) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 1, 2, 1, 1, 1, 4, 3, 3, 4, 4, 1, 2, 1, 2, 4, 4, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 2, 4, 2, 3, 4, 1, 2, 1, 2, 1, 4, 4, 2, 1, 2, 1, 4, 4, 2, 3, 1, 1, 4]) rfl

private theorem hp3_22_10 : HalfPair4 (2 ^ 22 * 3 ^ 10) :=
  hp3_10_5.cone_mul_four rfl rfl

private theorem hp3_23_9 : HalfPair4 (2 ^ 23 * 3 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 1, 1, 3, 2, 3, 1, 2, 1, 2, 1, 2, 3, 2, 4, 4, 3, 1, 3, 1, 2, 1, 3, 3, 1, 2, 1]) (v := [1, 3, 4, 1, 2, 1, 1, 3, 1, 1, 1, 3, 3, 4, 2, 1, 3, 1, 3, 4, 4, 2, 3, 3, 3, 1, 3, 4]) rfl

private theorem hp3_24_8 : HalfPair4 (2 ^ 24 * 3 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 2, 3, 1, 3, 4, 2, 4, 1, 3, 2, 3, 3, 3, 1, 2, 3, 2, 2, 1, 1, 1, 3]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 1, 1, 3, 3, 1, 2, 1, 1, 1, 2, 2, 3, 1, 3, 1, 2, 1, 3, 2, 1, 3, 1, 4, 2, 3, 1]) rfl

private theorem hp3_25_7 : HalfPair4 (2 ^ 25 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 2, 4, 4, 4, 2, 1, 3, 3, 4, 2, 4, 2, 4, 4, 4, 3, 1, 3]) (v := [1, 2, 1, 3, 1, 3, 2, 1, 2, 1, 3, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp3_26_6 : HalfPair4 (2 ^ 26 * 3 ^ 6) :=
  hp3_12_3.cone_mul_four rfl rfl

private theorem hp3_27_5 : HalfPair4 (2 ^ 27 * 3 ^ 5) :=
  hp3_14_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_28_4 : HalfPair4 (2 ^ 28 * 3 ^ 4) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 2, 1, 2, 4, 1, 3, 2, 4, 3, 1, 3, 1, 2, 1, 3, 3, 4, 2, 1, 3]) (v := [1, 3, 1, 4, 1, 4, 1, 4, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 3, 3, 1, 2, 1, 2, 1, 2, 3, 1]) rfl

private theorem hp3_29_3 : HalfPair4 (2 ^ 29 * 3 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 3, 4, 2, 3, 1, 2, 1, 4, 3, 1, 3, 1, 1, 3, 2, 3, 1, 3, 2, 3]) (v := [1, 3, 1, 1, 4, 3, 3, 1, 2, 1, 1, 1, 3, 3, 3, 4, 2, 3, 1, 1, 3, 1, 3, 2, 3, 1, 3, 1]) rfl

private theorem hp3_30_2 : HalfPair4 (2 ^ 30 * 3 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 2, 3, 2, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 3, 1, 4, 4]) (v := [1, 2, 1, 3, 3, 1, 1, 1, 3, 1, 4, 4, 4, 3, 4, 1, 1, 2, 1, 1, 4, 1, 1, 3, 4, 1, 2, 1]) rfl

private theorem hp3_31_1 : HalfPair4 (2 ^ 31 * 3 ^ 1) :=
  hp3_16_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_32_0 : HalfPair4 (2 ^ 32 * 3 ^ 0) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 3, 2, 4, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 1, 4, 3, 1, 2, 1, 3, 1, 2, 1, 1, 4]) (v := [1, 3, 2, 3, 1, 1, 1, 2, 1, 1, 4, 2, 4, 2, 3, 2, 2, 1, 3, 4, 4, 4, 1, 1, 2, 1]) rfl

private theorem hp3_10_23 : HalfPair4 (2 ^ 10 * 3 ^ 23) :=
  hp3_5_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_11_22 : HalfPair4 (2 ^ 11 * 3 ^ 22) :=
  hp3_5_11.cone_mul_two rfl rfl

private theorem hp3_12_21 : HalfPair4 (2 ^ 12 * 3 ^ 21) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 1, 2, 3, 2, 2, 1, 2, 1, 2, 1, 2, 3, 1, 3, 4, 1, 3, 2, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 4, 2, 4, 2, 1, 3]) (v := [1, 2, 1, 2, 4, 2, 1, 3, 1, 4, 3, 4, 2, 1, 3, 3, 1, 2, 2, 3, 1, 4, 4, 4, 2, 3, 2, 2, 1, 1, 1, 2, 1, 2, 3, 1]) rfl

private theorem hp3_13_20 : HalfPair4 (2 ^ 13 * 3 ^ 20) :=
  hp3_7_9.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_14_19 : HalfPair4 (2 ^ 14 * 3 ^ 19) :=
  hp3_7_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_18 : HalfPair4 (2 ^ 15 * 3 ^ 18) :=
  hp3_7_9.cone_mul_two rfl rfl

private theorem hp3_16_17 : HalfPair4 (2 ^ 16 * 3 ^ 17) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 2, 2, 2, 3, 1, 4, 4, 3, 1, 2, 4, 4, 3, 2, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 3]) (v := [1, 2, 2, 3, 4, 4, 1, 4, 1, 3, 2, 2, 1, 3, 1, 3, 2, 1, 2, 1, 3, 1, 3, 1, 4, 1, 3, 2, 3, 4, 4, 1, 3, 1]) rfl

private theorem hp3_17_16 : HalfPair4 (2 ^ 17 * 3 ^ 16) :=
  hp3_9_7.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_18_15 : HalfPair4 (2 ^ 18 * 3 ^ 15) :=
  hp3_9_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_19_14 : HalfPair4 (2 ^ 19 * 3 ^ 14) :=
  hp3_9_7.cone_mul_two rfl rfl

private theorem hp3_20_13 : HalfPair4 (2 ^ 20 * 3 ^ 13) :=
  hp3_10_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_12 : HalfPair4 (2 ^ 21 * 3 ^ 12) :=
  hp3_10_6.cone_mul_two rfl rfl

private theorem hp3_22_11 : HalfPair4 (2 ^ 22 * 3 ^ 11) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 2, 3, 4, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 4, 1, 1, 2, 1, 3, 3, 1, 3, 1, 3]) (v := [1, 2, 2, 3, 4, 4, 1, 3, 1, 4, 4, 1, 1, 3, 2, 4, 2, 4, 1, 1, 2, 1, 1, 4, 3, 1, 3, 4, 3, 1]) rfl

private theorem hp3_23_10 : HalfPair4 (2 ^ 23 * 3 ^ 10) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 4, 3, 1, 4, 4, 3, 4, 1, 2, 1, 2, 1, 2, 4, 3, 4]) (v := [1, 3, 4, 1, 2, 1, 1, 4, 4, 4, 2, 3, 4, 2, 2, 1, 3, 1, 4, 3, 3, 4, 2, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp3_24_9 : HalfPair4 (2 ^ 24 * 3 ^ 9) :=
  halfPair4_of_check (w := [4, 4, 1, 4, 3, 3, 1, 4, 3, 4, 1, 2, 1, 1, 3, 2, 2, 1, 2, 1, 3, 1, 1, 3, 3, 4, 2, 4]) (v := [1, 2, 1, 4, 3, 4, 1, 3, 3, 4, 1, 4, 4, 1, 1, 3, 1, 4, 3, 3, 1, 1, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp3_25_8 : HalfPair4 (2 ^ 25 * 3 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 4, 3, 1, 3, 4, 1, 2, 4, 1, 3, 4, 4, 1, 1, 1, 2, 2, 2, 1, 1, 1, 3, 4, 4]) (v := [1, 2, 2, 3, 1, 3, 4, 2, 4, 3, 2, 1, 2, 2, 4, 4, 3, 2, 4, 1, 4, 2, 3, 1, 3, 1, 2, 1]) rfl

private theorem hp3_26_7 : HalfPair4 (2 ^ 26 * 3 ^ 7) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 1, 2, 1, 3, 2, 4, 1, 1, 2, 1, 3, 4, 2, 4, 2, 1, 4, 3, 1, 3, 4, 1, 1, 4]) (v := [1, 3, 4, 1, 3, 3, 3, 1, 1, 1, 2, 1, 1, 4, 3, 1, 2, 1, 1, 1, 2, 1, 2, 3, 4, 2, 4, 3, 1, 1, 2, 1]) rfl

private theorem hp3_27_6 : HalfPair4 (2 ^ 27 * 3 ^ 6) :=
  hp3_14_2.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_28_5 : HalfPair4 (2 ^ 28 * 3 ^ 5) :=
  hp3_14_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_29_4 : HalfPair4 (2 ^ 29 * 3 ^ 4) :=
  hp3_14_2.cone_mul_two rfl rfl

private theorem hp3_30_3 : HalfPair4 (2 ^ 30 * 3 ^ 3) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 1, 4, 3, 2, 3, 1, 1, 1, 2, 1, 2, 1, 4, 3, 2, 1, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1]) (v := [1, 3, 1, 3, 1, 2, 3, 4, 1, 1, 1, 3, 2, 4, 3, 3, 4, 1, 2, 4, 1, 4, 1, 4, 2, 4]) rfl

private theorem hp3_31_2 : HalfPair4 (2 ^ 31 * 3 ^ 2) :=
  hp3_16_0.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_32_1 : HalfPair4 (2 ^ 32 * 3 ^ 1) :=
  hp3_16_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_33_0 : HalfPair4 (2 ^ 33 * 3 ^ 0) :=
  hp3_16_0.cone_mul_two rfl rfl

private theorem hp3_10_24 : HalfPair4 (2 ^ 10 * 3 ^ 24) :=
  hp3_4_12.cone_mul_four rfl rfl

private theorem hp3_11_23 : HalfPair4 (2 ^ 11 * 3 ^ 23) :=
  hp3_6_11.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_12_22 : HalfPair4 (2 ^ 12 * 3 ^ 22) :=
  hp3_5_11.cone_mul_four rfl rfl

private theorem hp3_13_21 : HalfPair4 (2 ^ 13 * 3 ^ 21) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 3, 1, 2, 3, 2, 2, 1, 2, 3, 4, 2, 2, 2, 2, 1, 2, 3, 1, 2, 1, 3, 1, 3, 4, 1, 1, 1, 2, 2, 2, 1, 1, 3, 1]) (v := [1, 2, 2, 2, 1, 2, 1, 3, 2, 1, 3, 1, 4, 2, 1, 4, 3, 1, 4, 1, 4, 2, 1, 3, 3, 3, 2, 4, 3, 2, 4, 1, 4, 1, 1, 3]) rfl

private theorem hp3_14_20 : HalfPair4 (2 ^ 14 * 3 ^ 20) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 1, 4, 3, 2, 3, 1, 3, 4, 4, 1, 2, 1, 2, 3, 1, 1, 1, 3, 1, 1, 3, 2, 1, 2, 2, 2, 1, 3, 3, 1, 1, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 3, 4, 1, 1, 1, 3, 3, 1, 2, 1, 4, 4, 2, 1, 3, 2, 3, 1, 1, 3, 1, 2, 4, 1, 4, 3, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp3_15_19 : HalfPair4 (2 ^ 15 * 3 ^ 19) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 4, 2, 3, 2, 3, 2, 4, 4, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 3, 1, 1, 1, 3, 4, 1, 2, 1, 4, 4]) (v := [1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 4, 4, 1, 4, 1, 4, 1, 4, 1, 1, 3, 2, 3, 1, 4, 4, 4, 1, 2, 1]) rfl

private theorem hp3_16_18 : HalfPair4 (2 ^ 16 * 3 ^ 18) :=
  hp3_7_9.cone_mul_four rfl rfl

private theorem hp3_17_17 : HalfPair4 (2 ^ 17 * 3 ^ 17) :=
  hp3_9_8.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_18_16 : HalfPair4 (2 ^ 18 * 3 ^ 16) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 3, 1, 2, 3, 2, 4, 3, 1, 1, 2, 1, 3, 3, 2, 3, 2, 3, 2, 2, 1, 3, 1, 2, 2, 2, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 3, 1, 3, 4, 1, 1, 4, 3, 1, 3, 1, 3, 1, 1, 1, 3, 1, 4, 4, 4, 1, 4, 4, 4]) rfl

private theorem hp3_19_15 : HalfPair4 (2 ^ 19 * 3 ^ 15) :=
  hp3_10_7.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_14 : HalfPair4 (2 ^ 20 * 3 ^ 14) :=
  hp3_9_7.cone_mul_four rfl rfl

private theorem hp3_21_13 : HalfPair4 (2 ^ 21 * 3 ^ 13) :=
  hp3_11_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_22_12 : HalfPair4 (2 ^ 22 * 3 ^ 12) :=
  hp3_10_6.cone_mul_four rfl rfl

private theorem hp3_23_11 : HalfPair4 (2 ^ 23 * 3 ^ 11) :=
  hp3_12_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_24_10 : HalfPair4 (2 ^ 24 * 3 ^ 10) :=
  halfPair4_of_check (w := [4, 4, 1, 2, 1, 4, 3, 1, 1, 4, 1, 1, 2, 1, 3, 4, 3, 4, 2, 3, 1, 1, 4, 1, 4, 2, 1, 2, 1, 1, 3, 1]) (v := [1, 2, 1, 4, 4, 4, 1, 3, 1, 1, 2, 1, 1, 4, 3, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 1, 2, 4, 1, 1, 3]) rfl

private theorem hp3_25_9 : HalfPair4 (2 ^ 25 * 3 ^ 9) :=
  hp3_13_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_26_8 : HalfPair4 (2 ^ 26 * 3 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 2, 3, 1, 3, 4, 1, 1, 2, 1, 2, 1, 2, 2, 2, 1, 1, 3, 2, 3, 3, 1, 3, 1, 4, 3, 4]) (v := [1, 2, 1, 3, 3, 1, 1, 1, 3, 3, 1, 2, 1, 1, 4, 3, 4, 1, 4, 1, 1, 3, 1, 3, 1, 3, 3, 2, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp3_27_7 : HalfPair4 (2 ^ 27 * 3 ^ 7) :=
  hp3_14_3.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_28_6 : HalfPair4 (2 ^ 28 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 2, 1, 3, 1, 3, 2, 1, 2, 2, 3, 4, 1, 3, 2, 1, 2, 2, 3, 2, 1, 3, 3, 4]) (v := [1, 2, 2, 4, 3, 1, 4, 4, 3, 1, 2, 4, 1, 3, 1, 4, 3, 1, 2, 4, 1, 3, 1, 2, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp3_29_5 : HalfPair4 (2 ^ 29 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 4, 1, 4, 3, 3, 4, 4, 3, 4, 1, 3, 3, 2, 2, 1, 1, 4, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 4, 3, 4, 1, 2, 1, 2, 1, 3, 1, 4, 3, 3, 1, 3, 1, 4, 1, 1, 2, 1, 1, 4, 1, 1, 3, 1, 1, 3]) rfl

private theorem hp3_30_4 : HalfPair4 (2 ^ 30 * 3 ^ 4) :=
  hp3_14_2.cone_mul_four rfl rfl

private theorem hp3_31_3 : HalfPair4 (2 ^ 31 * 3 ^ 3) :=
  hp3_16_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_32_2 : HalfPair4 (2 ^ 32 * 3 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 2, 1, 1, 3, 2, 3, 2, 4, 1, 1, 2, 1, 1, 4, 2, 4, 4, 1, 2, 1, 1, 4]) (v := [1, 3, 1, 4, 1, 4, 1, 4, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 1, 2, 1, 4, 4, 1, 1, 2, 1]) rfl

private theorem hp3_33_1 : HalfPair4 (2 ^ 33 * 3 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 1, 1, 3, 2, 3, 1, 1, 4, 4, 3, 4, 4, 1, 1, 4, 1, 3, 1, 3, 1, 3]) (v := [1, 3, 1, 3, 2, 2, 1, 1, 3, 1, 1, 1, 3, 1, 1, 2, 1, 3, 1, 4, 4, 3, 1, 1, 2, 2, 3, 4, 3, 1]) rfl

private theorem hp3_34_0 : HalfPair4 (2 ^ 34 * 3 ^ 0) :=
  hp3_16_0.cone_mul_four rfl rfl

private theorem hp3_11_24 : HalfPair4 (2 ^ 11 * 3 ^ 24) :=
  hp3_5_12.cone_mul_two rfl rfl

private theorem hp3_12_23 : HalfPair4 (2 ^ 12 * 3 ^ 23) :=
  hp3_6_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_22 : HalfPair4 (2 ^ 13 * 3 ^ 22) :=
  hp3_6_11.cone_mul_two rfl rfl

private theorem hp3_14_21 : HalfPair4 (2 ^ 14 * 3 ^ 21) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 4, 3, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 3, 1, 3, 4, 1, 4, 4, 4, 2, 4, 2, 4, 1, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 3, 3, 1, 2, 4, 1, 1, 3, 3, 1, 2, 2, 2, 1, 3, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2, 4]) rfl

private theorem hp3_15_20 : HalfPair4 (2 ^ 15 * 3 ^ 20) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 2, 4, 3, 2, 3, 1, 3, 4, 1, 4, 4, 3, 4, 1, 1, 1, 4, 3, 4, 3, 2, 2, 2, 3, 1, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 2, 4, 1, 3, 4, 1, 1, 1, 3, 3, 1, 2, 2, 2, 1, 3, 1, 4, 3, 2, 3, 4, 1, 3, 1, 3, 1, 4, 1, 3, 2, 3, 1, 1, 3]) rfl

private theorem hp3_16_19 : HalfPair4 (2 ^ 16 * 3 ^ 19) :=
  halfPair4_of_check (w := [4, 4, 3, 2, 3, 1, 3, 2, 3, 2, 4, 2, 3, 2, 3, 1, 3, 4, 1, 1, 3, 2, 3, 1, 1, 2, 1, 1, 1, 2, 2, 3, 2, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 3, 1, 3, 2, 3, 1, 3, 1, 1, 1, 2, 1, 1, 1, 3, 1, 3, 2, 4, 3, 1, 1, 3, 1, 3, 1, 1, 4, 2, 4, 1, 3, 1, 2, 4]) rfl

private theorem hp3_17_18 : HalfPair4 (2 ^ 17 * 3 ^ 18) :=
  hp3_9_8.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_18_17 : HalfPair4 (2 ^ 18 * 3 ^ 17) :=
  hp3_9_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_19_16 : HalfPair4 (2 ^ 19 * 3 ^ 16) :=
  hp3_9_8.cone_mul_two rfl rfl

private theorem hp3_20_15 : HalfPair4 (2 ^ 20 * 3 ^ 15) :=
  hp3_10_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_14 : HalfPair4 (2 ^ 21 * 3 ^ 14) :=
  hp3_10_7.cone_mul_two rfl rfl

private theorem hp3_22_13 : HalfPair4 (2 ^ 22 * 3 ^ 13) :=
  hp3_11_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_23_12 : HalfPair4 (2 ^ 23 * 3 ^ 12) :=
  hp3_11_6.cone_mul_two rfl rfl

private theorem hp3_24_11 : HalfPair4 (2 ^ 24 * 3 ^ 11) :=
  hp3_12_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_25_10 : HalfPair4 (2 ^ 25 * 3 ^ 10) :=
  hp3_12_5.cone_mul_two rfl rfl

private theorem hp3_26_9 : HalfPair4 (2 ^ 26 * 3 ^ 9) :=
  hp3_13_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_27_8 : HalfPair4 (2 ^ 27 * 3 ^ 8) :=
  hp3_13_4.cone_mul_two rfl rfl

private theorem hp3_28_7 : HalfPair4 (2 ^ 28 * 3 ^ 7) :=
  hp3_14_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_29_6 : HalfPair4 (2 ^ 29 * 3 ^ 6) :=
  hp3_14_3.cone_mul_two rfl rfl

private theorem hp3_30_5 : HalfPair4 (2 ^ 30 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 4, 3, 4, 3, 4, 1, 1, 3, 1, 2, 3, 2, 4, 3, 1, 4, 1, 1, 2, 1, 1, 4, 1, 4]) (v := [1, 2, 2, 3, 1, 3, 4, 1, 3, 1, 4, 3, 1, 1, 3, 2, 1, 3, 1, 3, 4, 2, 2, 1, 1, 4, 1, 1, 2, 2, 2, 1]) rfl

private theorem hp3_31_4 : HalfPair4 (2 ^ 31 * 3 ^ 4) :=
  hp3_16_1.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_32_3 : HalfPair4 (2 ^ 32 * 3 ^ 3) :=
  hp3_16_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_33_2 : HalfPair4 (2 ^ 33 * 3 ^ 2) :=
  hp3_16_1.cone_mul_two rfl rfl

private theorem hp3_34_1 : HalfPair4 (2 ^ 34 * 3 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 4, 4, 3, 1, 4, 3, 1, 4, 3, 1, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 4]) (v := [1, 3, 4, 3, 4, 4, 2, 2, 1, 3, 3, 4, 1, 1, 4, 1, 1, 3, 2, 4, 2, 4, 3, 1, 2, 1]) rfl

private theorem hp3_35_0 : HalfPair4 (2 ^ 35 * 3 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 2, 1, 2, 4, 1, 1, 4, 3, 1, 3, 1, 1, 4, 1, 4, 1, 1, 3, 1, 4, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 2, 4, 2, 1, 2, 1, 1, 3, 4, 2, 3, 1, 1, 2, 2, 2, 1, 1, 3, 2, 2, 1, 3, 4]) rfl

private theorem hp3_11_25 : HalfPair4 (2 ^ 11 * 3 ^ 25) :=
  hp3_6_12.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_12_24 : HalfPair4 (2 ^ 12 * 3 ^ 24) :=
  hp3_5_12.cone_mul_four rfl rfl

private theorem hp3_13_23 : HalfPair4 (2 ^ 13 * 3 ^ 23) :=
  hp3_7_11.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_22 : HalfPair4 (2 ^ 14 * 3 ^ 22) :=
  hp3_6_11.cone_mul_four rfl rfl

private theorem hp3_15_21 : HalfPair4 (2 ^ 15 * 3 ^ 21) :=
  hp3_8_10.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_20 : HalfPair4 (2 ^ 16 * 3 ^ 20) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 3, 3, 3, 2, 2, 2, 3, 2, 3, 2, 2, 1, 1, 1, 2, 1, 3, 4, 1, 3, 1, 2, 4, 1, 4, 2, 3, 4, 2, 2, 1, 1, 3, 1]) (v := [1, 3, 3, 3, 1, 2, 1, 3, 1, 4, 1, 3, 1, 1, 1, 3, 1, 4, 2, 4, 3, 1, 2, 2, 3, 2, 1, 2, 2, 2, 1, 1, 1, 4, 3, 1, 4, 1, 1, 3]) rfl

private theorem hp3_17_19 : HalfPair4 (2 ^ 17 * 3 ^ 19) :=
  hp3_9_9.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_18_18 : HalfPair4 (2 ^ 18 * 3 ^ 18) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 1, 2, 3, 2, 2, 1, 1, 1, 3, 3, 3, 4, 1, 3, 3, 1, 2, 3, 2, 3, 3, 1, 2, 1, 1, 1, 2, 1, 4, 3, 1, 1, 3, 1]) (v := [1, 3, 4, 1, 3, 2, 1, 3, 1, 4, 2, 3, 1, 2, 1, 4, 3, 3, 1, 3, 2, 1, 3, 1, 3, 1, 3, 4, 2, 4, 4, 1, 3, 1, 1, 3]) rfl

private theorem hp3_19_17 : HalfPair4 (2 ^ 19 * 3 ^ 17) :=
  hp3_10_8.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_16 : HalfPair4 (2 ^ 20 * 3 ^ 16) :=
  hp3_9_8.cone_mul_four rfl rfl

private theorem hp3_21_15 : HalfPair4 (2 ^ 21 * 3 ^ 15) :=
  hp3_11_7.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_22_14 : HalfPair4 (2 ^ 22 * 3 ^ 14) :=
  hp3_10_7.cone_mul_four rfl rfl

private theorem hp3_23_13 : HalfPair4 (2 ^ 23 * 3 ^ 13) :=
  hp3_12_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_24_12 : HalfPair4 (2 ^ 24 * 3 ^ 12) :=
  hp3_11_6.cone_mul_four rfl rfl

private theorem hp3_25_11 : HalfPair4 (2 ^ 25 * 3 ^ 11) :=
  hp3_13_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_26_10 : HalfPair4 (2 ^ 26 * 3 ^ 10) :=
  hp3_12_5.cone_mul_four rfl rfl

private theorem hp3_27_9 : HalfPair4 (2 ^ 27 * 3 ^ 9) :=
  hp3_14_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_28_8 : HalfPair4 (2 ^ 28 * 3 ^ 8) :=
  hp3_13_4.cone_mul_four rfl rfl

private theorem hp3_29_7 : HalfPair4 (2 ^ 29 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 4, 3, 2, 3, 3, 3, 1, 3, 3, 4, 1, 4, 4, 2, 1, 3, 2, 1, 3, 4, 1, 4, 3, 2, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 3, 3, 1, 4, 3, 4, 1, 2, 1, 2, 3, 1, 2, 3, 1, 4, 3, 4, 1, 2, 4]) rfl

private theorem hp3_30_6 : HalfPair4 (2 ^ 30 * 3 ^ 6) :=
  hp3_14_3.cone_mul_four rfl rfl

private theorem hp3_31_5 : HalfPair4 (2 ^ 31 * 3 ^ 5) :=
  hp3_16_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_32_4 : HalfPair4 (2 ^ 32 * 3 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 2, 1, 2, 1, 2, 3, 1, 3, 1, 2, 2, 3, 3, 1, 2, 2, 3, 2, 1, 3, 3, 1, 3, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 2, 4, 2, 1, 3, 4, 4, 1, 3, 1, 3, 4, 1, 3, 1, 2, 3, 1, 3, 3, 2, 3]) rfl

private theorem hp3_33_3 : HalfPair4 (2 ^ 33 * 3 ^ 3) :=
  hp3_17_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_34_2 : HalfPair4 (2 ^ 34 * 3 ^ 2) :=
  hp3_16_1.cone_mul_four rfl rfl

private theorem hp3_35_1 : HalfPair4 (2 ^ 35 * 3 ^ 1) :=
  hp3_18_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_36_0 : HalfPair4 (2 ^ 36 * 3 ^ 0) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 2, 3, 4, 4, 1, 1, 3, 1, 4, 3, 1, 2, 1, 4, 3, 3, 1, 2, 1, 3, 3, 1]) (v := [1, 3, 1, 1, 4, 3, 2, 1, 4, 4, 3, 1, 1, 3, 4, 1, 3, 3, 3, 4, 1, 3, 4, 3, 1, 3]) rfl

private theorem hp3_11_26 : HalfPair4 (2 ^ 11 * 3 ^ 26) :=
  hp3_5_13.cone_mul_two rfl rfl

private theorem hp3_12_25 : HalfPair4 (2 ^ 12 * 3 ^ 25) :=
  hp3_6_12.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_24 : HalfPair4 (2 ^ 13 * 3 ^ 24) :=
  hp3_6_12.cone_mul_two rfl rfl

private theorem hp3_14_23 : HalfPair4 (2 ^ 14 * 3 ^ 23) :=
  hp3_7_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_22 : HalfPair4 (2 ^ 15 * 3 ^ 22) :=
  hp3_7_11.cone_mul_two rfl rfl

private theorem hp3_16_21 : HalfPair4 (2 ^ 16 * 3 ^ 21) :=
  hp3_8_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_20 : HalfPair4 (2 ^ 17 * 3 ^ 20) :=
  hp3_8_10.cone_mul_two rfl rfl

private theorem hp3_18_19 : HalfPair4 (2 ^ 18 * 3 ^ 19) :=
  hp3_9_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_19_18 : HalfPair4 (2 ^ 19 * 3 ^ 18) :=
  hp3_9_9.cone_mul_two rfl rfl

private theorem hp3_20_17 : HalfPair4 (2 ^ 20 * 3 ^ 17) :=
  hp3_10_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_16 : HalfPair4 (2 ^ 21 * 3 ^ 16) :=
  hp3_10_8.cone_mul_two rfl rfl

private theorem hp3_22_15 : HalfPair4 (2 ^ 22 * 3 ^ 15) :=
  hp3_11_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_23_14 : HalfPair4 (2 ^ 23 * 3 ^ 14) :=
  hp3_11_7.cone_mul_two rfl rfl

private theorem hp3_24_13 : HalfPair4 (2 ^ 24 * 3 ^ 13) :=
  hp3_12_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_25_12 : HalfPair4 (2 ^ 25 * 3 ^ 12) :=
  hp3_12_6.cone_mul_two rfl rfl

private theorem hp3_26_11 : HalfPair4 (2 ^ 26 * 3 ^ 11) :=
  hp3_13_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_27_10 : HalfPair4 (2 ^ 27 * 3 ^ 10) :=
  hp3_13_5.cone_mul_two rfl rfl

private theorem hp3_28_9 : HalfPair4 (2 ^ 28 * 3 ^ 9) :=
  hp3_14_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_29_8 : HalfPair4 (2 ^ 29 * 3 ^ 8) :=
  hp3_14_4.cone_mul_two rfl rfl

private theorem hp3_30_7 : HalfPair4 (2 ^ 30 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 1, 3, 2, 3, 2, 3, 1, 1, 1, 2, 2, 3, 1, 1, 2, 1, 1, 3, 1, 2, 1, 4, 3, 1, 3, 2, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 3, 1, 1, 3, 1, 3, 1, 1, 1, 3, 2, 4, 1, 3, 1, 1, 4, 1, 1, 3, 3, 3, 4, 2, 3, 1, 4, 2, 4]) rfl

private theorem hp3_31_6 : HalfPair4 (2 ^ 31 * 3 ^ 6) :=
  hp3_16_2.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_32_5 : HalfPair4 (2 ^ 32 * 3 ^ 5) :=
  hp3_16_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_33_4 : HalfPair4 (2 ^ 33 * 3 ^ 4) :=
  hp3_16_2.cone_mul_two rfl rfl

private theorem hp3_34_3 : HalfPair4 (2 ^ 34 * 3 ^ 3) :=
  hp3_17_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_35_2 : HalfPair4 (2 ^ 35 * 3 ^ 2) :=
  hp3_17_1.cone_mul_two rfl rfl

private theorem hp3_36_1 : HalfPair4 (2 ^ 36 * 3 ^ 1) :=
  hp3_18_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_37_0 : HalfPair4 (2 ^ 37 * 3 ^ 0) :=
  hp3_18_0.cone_mul_two rfl rfl

private theorem hp3_12_26 : HalfPair4 (2 ^ 12 * 3 ^ 26) :=
  hp3_5_13.cone_mul_four rfl rfl

private theorem hp3_13_25 : HalfPair4 (2 ^ 13 * 3 ^ 25) :=
  hp3_7_12.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_24 : HalfPair4 (2 ^ 14 * 3 ^ 24) :=
  hp3_6_12.cone_mul_four rfl rfl

private theorem hp3_15_23 : HalfPair4 (2 ^ 15 * 3 ^ 23) :=
  hp3_8_11.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_22 : HalfPair4 (2 ^ 16 * 3 ^ 22) :=
  hp3_7_11.cone_mul_four rfl rfl

private theorem hp3_17_21 : HalfPair4 (2 ^ 17 * 3 ^ 21) :=
  hp3_9_10.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_18_20 : HalfPair4 (2 ^ 18 * 3 ^ 20) :=
  hp3_8_10.cone_mul_four rfl rfl

private theorem hp3_19_19 : HalfPair4 (2 ^ 19 * 3 ^ 19) :=
  hp3_10_9.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_18 : HalfPair4 (2 ^ 20 * 3 ^ 18) :=
  hp3_9_9.cone_mul_four rfl rfl

private theorem hp3_21_17 : HalfPair4 (2 ^ 21 * 3 ^ 17) :=
  hp3_11_8.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_22_16 : HalfPair4 (2 ^ 22 * 3 ^ 16) :=
  hp3_10_8.cone_mul_four rfl rfl

private theorem hp3_23_15 : HalfPair4 (2 ^ 23 * 3 ^ 15) :=
  hp3_12_7.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_24_14 : HalfPair4 (2 ^ 24 * 3 ^ 14) :=
  hp3_11_7.cone_mul_four rfl rfl

private theorem hp3_25_13 : HalfPair4 (2 ^ 25 * 3 ^ 13) :=
  hp3_13_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_26_12 : HalfPair4 (2 ^ 26 * 3 ^ 12) :=
  hp3_12_6.cone_mul_four rfl rfl

private theorem hp3_27_11 : HalfPair4 (2 ^ 27 * 3 ^ 11) :=
  hp3_14_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_28_10 : HalfPair4 (2 ^ 28 * 3 ^ 10) :=
  hp3_13_5.cone_mul_four rfl rfl

private theorem hp3_29_9 : HalfPair4 (2 ^ 29 * 3 ^ 9) :=
  hp3_15_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_30_8 : HalfPair4 (2 ^ 30 * 3 ^ 8) :=
  hp3_14_4.cone_mul_four rfl rfl

private theorem hp3_31_7 : HalfPair4 (2 ^ 31 * 3 ^ 7) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 2, 3, 1, 3, 1, 3, 3, 1, 2, 1, 2, 1, 3, 2, 4, 2, 3, 1, 2, 3, 1, 3, 1, 3, 2, 1, 2, 1]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 4, 3, 1, 3, 4, 3, 3, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 3, 4, 3, 1, 2, 4]) rfl

private theorem hp3_32_6 : HalfPair4 (2 ^ 32 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 3, 1, 3, 1, 1, 1, 3, 2, 1, 2, 1, 3, 3, 1, 2, 3, 1, 4, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 1, 4, 2, 3, 2, 3, 2, 3, 1, 2, 4, 3, 1, 3, 2, 1, 3, 4, 1, 3, 4, 4]) rfl

private theorem hp3_33_5 : HalfPair4 (2 ^ 33 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 1, 1, 3, 2, 3, 2, 4, 1, 1, 3, 1, 4, 2, 4, 3, 3, 4, 4, 1, 3, 3, 2, 2, 1, 1, 4]) (v := [1, 2, 1, 2, 4, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 3, 2, 2, 1, 1, 1, 2, 1, 2, 1, 4, 4, 3, 3, 1, 3, 1, 4, 1, 1, 2, 1]) rfl

private theorem hp3_34_4 : HalfPair4 (2 ^ 34 * 3 ^ 4) :=
  hp3_16_2.cone_mul_four rfl rfl

private theorem hp3_35_3 : HalfPair4 (2 ^ 35 * 3 ^ 3) :=
  hp3_18_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_36_2 : HalfPair4 (2 ^ 36 * 3 ^ 2) :=
  hp3_17_1.cone_mul_four rfl rfl

private theorem hp3_37_1 : HalfPair4 (2 ^ 37 * 3 ^ 1) :=
  hp3_19_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_38_0 : HalfPair4 (2 ^ 38 * 3 ^ 0) :=
  hp3_18_0.cone_mul_four rfl rfl

private theorem hp3_12_27 : HalfPair4 (2 ^ 12 * 3 ^ 27) :=
  hp3_6_13.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_13_26 : HalfPair4 (2 ^ 13 * 3 ^ 26) :=
  hp3_6_13.cone_mul_two rfl rfl

private theorem hp3_14_25 : HalfPair4 (2 ^ 14 * 3 ^ 25) :=
  hp3_7_12.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_24 : HalfPair4 (2 ^ 15 * 3 ^ 24) :=
  hp3_7_12.cone_mul_two rfl rfl

private theorem hp3_16_23 : HalfPair4 (2 ^ 16 * 3 ^ 23) :=
  hp3_8_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_22 : HalfPair4 (2 ^ 17 * 3 ^ 22) :=
  hp3_8_11.cone_mul_two rfl rfl

private theorem hp3_18_21 : HalfPair4 (2 ^ 18 * 3 ^ 21) :=
  hp3_9_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_19_20 : HalfPair4 (2 ^ 19 * 3 ^ 20) :=
  hp3_9_10.cone_mul_two rfl rfl

private theorem hp3_20_19 : HalfPair4 (2 ^ 20 * 3 ^ 19) :=
  hp3_10_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_18 : HalfPair4 (2 ^ 21 * 3 ^ 18) :=
  hp3_10_9.cone_mul_two rfl rfl

private theorem hp3_22_17 : HalfPair4 (2 ^ 22 * 3 ^ 17) :=
  hp3_11_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_23_16 : HalfPair4 (2 ^ 23 * 3 ^ 16) :=
  hp3_11_8.cone_mul_two rfl rfl

private theorem hp3_24_15 : HalfPair4 (2 ^ 24 * 3 ^ 15) :=
  hp3_12_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_25_14 : HalfPair4 (2 ^ 25 * 3 ^ 14) :=
  hp3_12_7.cone_mul_two rfl rfl

private theorem hp3_26_13 : HalfPair4 (2 ^ 26 * 3 ^ 13) :=
  hp3_13_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_27_12 : HalfPair4 (2 ^ 27 * 3 ^ 12) :=
  hp3_13_6.cone_mul_two rfl rfl

private theorem hp3_28_11 : HalfPair4 (2 ^ 28 * 3 ^ 11) :=
  hp3_14_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_29_10 : HalfPair4 (2 ^ 29 * 3 ^ 10) :=
  hp3_14_5.cone_mul_two rfl rfl

private theorem hp3_30_9 : HalfPair4 (2 ^ 30 * 3 ^ 9) :=
  hp3_15_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_31_8 : HalfPair4 (2 ^ 31 * 3 ^ 8) :=
  hp3_15_4.cone_mul_two rfl rfl

private theorem hp3_32_7 : HalfPair4 (2 ^ 32 * 3 ^ 7) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 3, 3, 3, 1, 3, 4, 1, 4, 1, 1, 3, 1, 1, 3, 3, 3, 1, 3, 3, 4, 4, 1, 1, 4, 3, 4]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 1, 3, 3, 1, 2, 2, 2, 1, 1, 3, 1, 1, 3, 1, 2, 1, 3, 3, 1, 4, 4, 3, 1, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp3_33_6 : HalfPair4 (2 ^ 33 * 3 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 2, 3, 2, 2, 2, 2, 1, 1, 4, 2, 1, 3, 4, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 3, 1, 1, 4, 1, 3, 1]) (v := [1, 2, 2, 3, 2, 1, 3, 1, 4, 1, 4, 1, 1, 2, 1, 2, 3, 1, 4, 4, 1, 4, 2, 4, 1, 4, 4, 1, 3, 1, 1, 2, 2, 3]) rfl

private theorem hp3_34_5 : HalfPair4 (2 ^ 34 * 3 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 1, 3, 2, 2, 2, 3, 4, 3, 2, 3, 3, 1, 3, 1, 4, 4, 3, 2, 2, 2, 3, 1, 3, 2, 2, 1]) (v := [1, 2, 1, 2, 1, 3, 1, 1, 3, 1, 4, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 2, 2, 1, 3, 1, 3, 1, 4, 1, 3, 2, 3, 1, 4]) rfl

private theorem hp3_35_4 : HalfPair4 (2 ^ 35 * 3 ^ 4) :=
  hp3_18_1.cone_mul_nine_halves (by decide) rfl rfl

private theorem hp3_36_3 : HalfPair4 (2 ^ 36 * 3 ^ 3) :=
  hp3_18_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_37_2 : HalfPair4 (2 ^ 37 * 3 ^ 2) :=
  hp3_18_1.cone_mul_two rfl rfl

private theorem hp3_38_1 : HalfPair4 (2 ^ 38 * 3 ^ 1) :=
  hp3_19_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_39_0 : HalfPair4 (2 ^ 39 * 3 ^ 0) :=
  hp3_19_0.cone_mul_two rfl rfl

private theorem hp3_12_28 : HalfPair4 (2 ^ 12 * 3 ^ 28) :=
  hp3_5_14.cone_mul_four rfl rfl

private theorem hp3_13_27 : HalfPair4 (2 ^ 13 * 3 ^ 27) :=
  hp3_7_13.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_14_26 : HalfPair4 (2 ^ 14 * 3 ^ 26) :=
  hp3_6_13.cone_mul_four rfl rfl

private theorem hp3_15_25 : HalfPair4 (2 ^ 15 * 3 ^ 25) :=
  hp3_8_12.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_16_24 : HalfPair4 (2 ^ 16 * 3 ^ 24) :=
  hp3_7_12.cone_mul_four rfl rfl

private theorem hp3_17_23 : HalfPair4 (2 ^ 17 * 3 ^ 23) :=
  hp3_9_11.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_18_22 : HalfPair4 (2 ^ 18 * 3 ^ 22) :=
  hp3_8_11.cone_mul_four rfl rfl

private theorem hp3_19_21 : HalfPair4 (2 ^ 19 * 3 ^ 21) :=
  hp3_10_10.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_20_20 : HalfPair4 (2 ^ 20 * 3 ^ 20) :=
  hp3_9_10.cone_mul_four rfl rfl

private theorem hp3_21_19 : HalfPair4 (2 ^ 21 * 3 ^ 19) :=
  hp3_11_9.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_22_18 : HalfPair4 (2 ^ 22 * 3 ^ 18) :=
  hp3_10_9.cone_mul_four rfl rfl

private theorem hp3_23_17 : HalfPair4 (2 ^ 23 * 3 ^ 17) :=
  hp3_12_8.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_24_16 : HalfPair4 (2 ^ 24 * 3 ^ 16) :=
  hp3_11_8.cone_mul_four rfl rfl

private theorem hp3_25_15 : HalfPair4 (2 ^ 25 * 3 ^ 15) :=
  hp3_13_7.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_26_14 : HalfPair4 (2 ^ 26 * 3 ^ 14) :=
  hp3_12_7.cone_mul_four rfl rfl

private theorem hp3_27_13 : HalfPair4 (2 ^ 27 * 3 ^ 13) :=
  hp3_14_6.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_28_12 : HalfPair4 (2 ^ 28 * 3 ^ 12) :=
  hp3_13_6.cone_mul_four rfl rfl

private theorem hp3_29_11 : HalfPair4 (2 ^ 29 * 3 ^ 11) :=
  hp3_15_5.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_30_10 : HalfPair4 (2 ^ 30 * 3 ^ 10) :=
  hp3_14_5.cone_mul_four rfl rfl

private theorem hp3_31_9 : HalfPair4 (2 ^ 31 * 3 ^ 9) :=
  hp3_16_4.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_32_8 : HalfPair4 (2 ^ 32 * 3 ^ 8) :=
  hp3_15_4.cone_mul_four rfl rfl

private theorem hp3_33_7 : HalfPair4 (2 ^ 33 * 3 ^ 7) :=
  hp3_17_3.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_34_6 : HalfPair4 (2 ^ 34 * 3 ^ 6) :=
  halfPair4_of_check (w := [3, 2, 4, 4, 3, 3, 3, 2, 2, 1, 2, 4, 3, 3, 1, 3, 3, 1, 1, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 4, 3, 1, 1, 4]) (v := [1, 3, 1, 3, 4, 4, 1, 2, 1, 3, 1, 4, 2, 1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 4, 2, 3, 1, 1, 4, 4, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp3_35_5 : HalfPair4 (2 ^ 35 * 3 ^ 5) :=
  hp3_18_2.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_36_4 : HalfPair4 (2 ^ 36 * 3 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 2, 3, 2, 3, 2, 3, 1, 4, 4, 1, 1, 2, 2, 3, 2, 1, 3, 1, 1, 3, 1, 4, 1, 3, 2, 3]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 1, 3, 4, 1, 2, 1, 1, 4, 1, 3, 1, 2, 3, 1, 1, 3, 2, 2, 2, 3, 1, 3, 1]) rfl

private theorem hp3_37_3 : HalfPair4 (2 ^ 37 * 3 ^ 3) :=
  hp3_19_1.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_38_2 : HalfPair4 (2 ^ 38 * 3 ^ 2) :=
  hp3_18_1.cone_mul_four rfl rfl

private theorem hp3_39_1 : HalfPair4 (2 ^ 39 * 3 ^ 1) :=
  hp3_20_0.cone_mul_half_p (m := 2) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp3_40_0 : HalfPair4 (2 ^ 40 * 3 ^ 0) :=
  hp3_19_0.cone_mul_four rfl rfl

private theorem hp3_13_28 : HalfPair4 (2 ^ 13 * 3 ^ 28) :=
  hp3_6_14.cone_mul_two rfl rfl

private theorem hp3_14_27 : HalfPair4 (2 ^ 14 * 3 ^ 27) :=
  hp3_7_13.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_15_26 : HalfPair4 (2 ^ 15 * 3 ^ 26) :=
  hp3_7_13.cone_mul_two rfl rfl

private theorem hp3_16_25 : HalfPair4 (2 ^ 16 * 3 ^ 25) :=
  hp3_8_12.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_17_24 : HalfPair4 (2 ^ 17 * 3 ^ 24) :=
  hp3_8_12.cone_mul_two rfl rfl

private theorem hp3_18_23 : HalfPair4 (2 ^ 18 * 3 ^ 23) :=
  hp3_9_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_19_22 : HalfPair4 (2 ^ 19 * 3 ^ 22) :=
  hp3_9_11.cone_mul_two rfl rfl

private theorem hp3_20_21 : HalfPair4 (2 ^ 20 * 3 ^ 21) :=
  hp3_10_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_21_20 : HalfPair4 (2 ^ 21 * 3 ^ 20) :=
  hp3_10_10.cone_mul_two rfl rfl

private theorem hp3_22_19 : HalfPair4 (2 ^ 22 * 3 ^ 19) :=
  hp3_11_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_23_18 : HalfPair4 (2 ^ 23 * 3 ^ 18) :=
  hp3_11_9.cone_mul_two rfl rfl

private theorem hp3_24_17 : HalfPair4 (2 ^ 24 * 3 ^ 17) :=
  hp3_12_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_25_16 : HalfPair4 (2 ^ 25 * 3 ^ 16) :=
  hp3_12_8.cone_mul_two rfl rfl

private theorem hp3_26_15 : HalfPair4 (2 ^ 26 * 3 ^ 15) :=
  hp3_13_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_27_14 : HalfPair4 (2 ^ 27 * 3 ^ 14) :=
  hp3_13_7.cone_mul_two rfl rfl

private theorem hp3_28_13 : HalfPair4 (2 ^ 28 * 3 ^ 13) :=
  hp3_14_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_29_12 : HalfPair4 (2 ^ 29 * 3 ^ 12) :=
  hp3_14_6.cone_mul_two rfl rfl

private theorem hp3_30_11 : HalfPair4 (2 ^ 30 * 3 ^ 11) :=
  hp3_15_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_31_10 : HalfPair4 (2 ^ 31 * 3 ^ 10) :=
  hp3_15_5.cone_mul_two rfl rfl

private theorem hp3_32_9 : HalfPair4 (2 ^ 32 * 3 ^ 9) :=
  hp3_16_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_33_8 : HalfPair4 (2 ^ 33 * 3 ^ 8) :=
  hp3_16_4.cone_mul_two rfl rfl

private theorem hp3_34_7 : HalfPair4 (2 ^ 34 * 3 ^ 7) :=
  hp3_17_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_35_6 : HalfPair4 (2 ^ 35 * 3 ^ 6) :=
  hp3_17_3.cone_mul_two rfl rfl

private theorem hp3_36_5 : HalfPair4 (2 ^ 36 * 3 ^ 5) :=
  hp3_18_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_37_4 : HalfPair4 (2 ^ 37 * 3 ^ 4) :=
  hp3_18_2.cone_mul_two rfl rfl

private theorem hp3_38_3 : HalfPair4 (2 ^ 38 * 3 ^ 3) :=
  hp3_19_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_39_2 : HalfPair4 (2 ^ 39 * 3 ^ 2) :=
  hp3_19_1.cone_mul_two rfl rfl

private theorem hp3_40_1 : HalfPair4 (2 ^ 40 * 3 ^ 1) :=
  hp3_20_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp3_41_0 : HalfPair4 (2 ^ 41 * 3 ^ 0) :=
  hp3_20_0.cone_mul_two rfl rfl

/-! ### Section 2. Finite Dyadic Shell `20 ≤ a + b < 42` and Infinite Cone Closure (`p = 3`) -/

private theorem shell3_s20 {a b : ℕ} (hab : a + b = 20) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 20 - a := by omega
  rw [hb_eq]
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 20 := by omega
  interval_cases a
  · exact hp3_6_14
  · exact hp3_7_13
  · exact hp3_8_12
  · exact hp3_9_11
  · exact hp3_10_10
  · exact hp3_11_9
  · exact hp3_12_8
  · exact hp3_13_7
  · exact hp3_14_6
  · exact hp3_15_5
  · exact hp3_16_4
  · exact hp3_17_3
  · exact hp3_18_2
  · exact hp3_19_1
  · exact hp3_20_0

private theorem shell3_s21 {a b : ℕ} (hab : a + b = 21) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 21 - a := by omega
  rw [hb_eq]
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 21 := by omega
  interval_cases a
  · exact hp3_6_15
  · exact hp3_7_14
  · exact hp3_8_13
  · exact hp3_9_12
  · exact hp3_10_11
  · exact hp3_11_10
  · exact hp3_12_9
  · exact hp3_13_8
  · exact hp3_14_7
  · exact hp3_15_6
  · exact hp3_16_5
  · exact hp3_17_4
  · exact hp3_18_3
  · exact hp3_19_2
  · exact hp3_20_1
  · exact hp3_21_0

private theorem shell3_s22 {a b : ℕ} (hab : a + b = 22) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 22 - a := by omega
  rw [hb_eq]
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 22 := by omega
  interval_cases a
  · exact hp3_6_16
  · exact hp3_7_15
  · exact hp3_8_14
  · exact hp3_9_13
  · exact hp3_10_12
  · exact hp3_11_11
  · exact hp3_12_10
  · exact hp3_13_9
  · exact hp3_14_8
  · exact hp3_15_7
  · exact hp3_16_6
  · exact hp3_17_5
  · exact hp3_18_4
  · exact hp3_19_3
  · exact hp3_20_2
  · exact hp3_21_1
  · exact hp3_22_0

private theorem shell3_s23 {a b : ℕ} (hab : a + b = 23) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 23 - a := by omega
  rw [hb_eq]
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 23 := by omega
  interval_cases a
  · exact hp3_7_16
  · exact hp3_8_15
  · exact hp3_9_14
  · exact hp3_10_13
  · exact hp3_11_12
  · exact hp3_12_11
  · exact hp3_13_10
  · exact hp3_14_9
  · exact hp3_15_8
  · exact hp3_16_7
  · exact hp3_17_6
  · exact hp3_18_5
  · exact hp3_19_4
  · exact hp3_20_3
  · exact hp3_21_2
  · exact hp3_22_1
  · exact hp3_23_0

private theorem shell3_s24 {a b : ℕ} (hab : a + b = 24) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 24 - a := by omega
  rw [hb_eq]
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 24 := by omega
  interval_cases a
  · exact hp3_7_17
  · exact hp3_8_16
  · exact hp3_9_15
  · exact hp3_10_14
  · exact hp3_11_13
  · exact hp3_12_12
  · exact hp3_13_11
  · exact hp3_14_10
  · exact hp3_15_9
  · exact hp3_16_8
  · exact hp3_17_7
  · exact hp3_18_6
  · exact hp3_19_5
  · exact hp3_20_4
  · exact hp3_21_3
  · exact hp3_22_2
  · exact hp3_23_1
  · exact hp3_24_0

private theorem shell3_s25 {a b : ℕ} (hab : a + b = 25) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 25 - a := by omega
  rw [hb_eq]
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 25 := by omega
  interval_cases a
  · exact hp3_7_18
  · exact hp3_8_17
  · exact hp3_9_16
  · exact hp3_10_15
  · exact hp3_11_14
  · exact hp3_12_13
  · exact hp3_13_12
  · exact hp3_14_11
  · exact hp3_15_10
  · exact hp3_16_9
  · exact hp3_17_8
  · exact hp3_18_7
  · exact hp3_19_6
  · exact hp3_20_5
  · exact hp3_21_4
  · exact hp3_22_3
  · exact hp3_23_2
  · exact hp3_24_1
  · exact hp3_25_0

private theorem shell3_s26 {a b : ℕ} (hab : a + b = 26) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 26 - a := by omega
  rw [hb_eq]
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 26 := by omega
  interval_cases a
  · exact hp3_8_18
  · exact hp3_9_17
  · exact hp3_10_16
  · exact hp3_11_15
  · exact hp3_12_14
  · exact hp3_13_13
  · exact hp3_14_12
  · exact hp3_15_11
  · exact hp3_16_10
  · exact hp3_17_9
  · exact hp3_18_8
  · exact hp3_19_7
  · exact hp3_20_6
  · exact hp3_21_5
  · exact hp3_22_4
  · exact hp3_23_3
  · exact hp3_24_2
  · exact hp3_25_1
  · exact hp3_26_0

private theorem shell3_s27 {a b : ℕ} (hab : a + b = 27) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 27 - a := by omega
  rw [hb_eq]
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 27 := by omega
  interval_cases a
  · exact hp3_8_19
  · exact hp3_9_18
  · exact hp3_10_17
  · exact hp3_11_16
  · exact hp3_12_15
  · exact hp3_13_14
  · exact hp3_14_13
  · exact hp3_15_12
  · exact hp3_16_11
  · exact hp3_17_10
  · exact hp3_18_9
  · exact hp3_19_8
  · exact hp3_20_7
  · exact hp3_21_6
  · exact hp3_22_5
  · exact hp3_23_4
  · exact hp3_24_3
  · exact hp3_25_2
  · exact hp3_26_1
  · exact hp3_27_0

private theorem shell3_s28 {a b : ℕ} (hab : a + b = 28) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 28 - a := by omega
  rw [hb_eq]
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 28 := by omega
  interval_cases a
  · exact hp3_8_20
  · exact hp3_9_19
  · exact hp3_10_18
  · exact hp3_11_17
  · exact hp3_12_16
  · exact hp3_13_15
  · exact hp3_14_14
  · exact hp3_15_13
  · exact hp3_16_12
  · exact hp3_17_11
  · exact hp3_18_10
  · exact hp3_19_9
  · exact hp3_20_8
  · exact hp3_21_7
  · exact hp3_22_6
  · exact hp3_23_5
  · exact hp3_24_4
  · exact hp3_25_3
  · exact hp3_26_2
  · exact hp3_27_1
  · exact hp3_28_0

private theorem shell3_s29 {a b : ℕ} (hab : a + b = 29) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 29 - a := by omega
  rw [hb_eq]
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 29 := by omega
  interval_cases a
  · exact hp3_9_20
  · exact hp3_10_19
  · exact hp3_11_18
  · exact hp3_12_17
  · exact hp3_13_16
  · exact hp3_14_15
  · exact hp3_15_14
  · exact hp3_16_13
  · exact hp3_17_12
  · exact hp3_18_11
  · exact hp3_19_10
  · exact hp3_20_9
  · exact hp3_21_8
  · exact hp3_22_7
  · exact hp3_23_6
  · exact hp3_24_5
  · exact hp3_25_4
  · exact hp3_26_3
  · exact hp3_27_2
  · exact hp3_28_1
  · exact hp3_29_0

private theorem shell3_s30 {a b : ℕ} (hab : a + b = 30) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 30 - a := by omega
  rw [hb_eq]
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 30 := by omega
  interval_cases a
  · exact hp3_9_21
  · exact hp3_10_20
  · exact hp3_11_19
  · exact hp3_12_18
  · exact hp3_13_17
  · exact hp3_14_16
  · exact hp3_15_15
  · exact hp3_16_14
  · exact hp3_17_13
  · exact hp3_18_12
  · exact hp3_19_11
  · exact hp3_20_10
  · exact hp3_21_9
  · exact hp3_22_8
  · exact hp3_23_7
  · exact hp3_24_6
  · exact hp3_25_5
  · exact hp3_26_4
  · exact hp3_27_3
  · exact hp3_28_2
  · exact hp3_29_1
  · exact hp3_30_0

private theorem shell3_s31 {a b : ℕ} (hab : a + b = 31) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 31 - a := by omega
  rw [hb_eq]
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 31 := by omega
  interval_cases a
  · exact hp3_9_22
  · exact hp3_10_21
  · exact hp3_11_20
  · exact hp3_12_19
  · exact hp3_13_18
  · exact hp3_14_17
  · exact hp3_15_16
  · exact hp3_16_15
  · exact hp3_17_14
  · exact hp3_18_13
  · exact hp3_19_12
  · exact hp3_20_11
  · exact hp3_21_10
  · exact hp3_22_9
  · exact hp3_23_8
  · exact hp3_24_7
  · exact hp3_25_6
  · exact hp3_26_5
  · exact hp3_27_4
  · exact hp3_28_3
  · exact hp3_29_2
  · exact hp3_30_1
  · exact hp3_31_0

private theorem shell3_s32 {a b : ℕ} (hab : a + b = 32) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 32 - a := by omega
  rw [hb_eq]
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 32 := by omega
  interval_cases a
  · exact hp3_10_22
  · exact hp3_11_21
  · exact hp3_12_20
  · exact hp3_13_19
  · exact hp3_14_18
  · exact hp3_15_17
  · exact hp3_16_16
  · exact hp3_17_15
  · exact hp3_18_14
  · exact hp3_19_13
  · exact hp3_20_12
  · exact hp3_21_11
  · exact hp3_22_10
  · exact hp3_23_9
  · exact hp3_24_8
  · exact hp3_25_7
  · exact hp3_26_6
  · exact hp3_27_5
  · exact hp3_28_4
  · exact hp3_29_3
  · exact hp3_30_2
  · exact hp3_31_1
  · exact hp3_32_0

private theorem shell3_s33 {a b : ℕ} (hab : a + b = 33) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 33 - a := by omega
  rw [hb_eq]
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 33 := by omega
  interval_cases a
  · exact hp3_10_23
  · exact hp3_11_22
  · exact hp3_12_21
  · exact hp3_13_20
  · exact hp3_14_19
  · exact hp3_15_18
  · exact hp3_16_17
  · exact hp3_17_16
  · exact hp3_18_15
  · exact hp3_19_14
  · exact hp3_20_13
  · exact hp3_21_12
  · exact hp3_22_11
  · exact hp3_23_10
  · exact hp3_24_9
  · exact hp3_25_8
  · exact hp3_26_7
  · exact hp3_27_6
  · exact hp3_28_5
  · exact hp3_29_4
  · exact hp3_30_3
  · exact hp3_31_2
  · exact hp3_32_1
  · exact hp3_33_0

private theorem shell3_s34 {a b : ℕ} (hab : a + b = 34) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 34 - a := by omega
  rw [hb_eq]
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 34 := by omega
  interval_cases a
  · exact hp3_10_24
  · exact hp3_11_23
  · exact hp3_12_22
  · exact hp3_13_21
  · exact hp3_14_20
  · exact hp3_15_19
  · exact hp3_16_18
  · exact hp3_17_17
  · exact hp3_18_16
  · exact hp3_19_15
  · exact hp3_20_14
  · exact hp3_21_13
  · exact hp3_22_12
  · exact hp3_23_11
  · exact hp3_24_10
  · exact hp3_25_9
  · exact hp3_26_8
  · exact hp3_27_7
  · exact hp3_28_6
  · exact hp3_29_5
  · exact hp3_30_4
  · exact hp3_31_3
  · exact hp3_32_2
  · exact hp3_33_1
  · exact hp3_34_0

private theorem shell3_s35 {a b : ℕ} (hab : a + b = 35) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 35 - a := by omega
  rw [hb_eq]
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 35 := by omega
  interval_cases a
  · exact hp3_11_24
  · exact hp3_12_23
  · exact hp3_13_22
  · exact hp3_14_21
  · exact hp3_15_20
  · exact hp3_16_19
  · exact hp3_17_18
  · exact hp3_18_17
  · exact hp3_19_16
  · exact hp3_20_15
  · exact hp3_21_14
  · exact hp3_22_13
  · exact hp3_23_12
  · exact hp3_24_11
  · exact hp3_25_10
  · exact hp3_26_9
  · exact hp3_27_8
  · exact hp3_28_7
  · exact hp3_29_6
  · exact hp3_30_5
  · exact hp3_31_4
  · exact hp3_32_3
  · exact hp3_33_2
  · exact hp3_34_1
  · exact hp3_35_0

private theorem shell3_s36 {a b : ℕ} (hab : a + b = 36) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 36 - a := by omega
  rw [hb_eq]
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 36 := by omega
  interval_cases a
  · exact hp3_11_25
  · exact hp3_12_24
  · exact hp3_13_23
  · exact hp3_14_22
  · exact hp3_15_21
  · exact hp3_16_20
  · exact hp3_17_19
  · exact hp3_18_18
  · exact hp3_19_17
  · exact hp3_20_16
  · exact hp3_21_15
  · exact hp3_22_14
  · exact hp3_23_13
  · exact hp3_24_12
  · exact hp3_25_11
  · exact hp3_26_10
  · exact hp3_27_9
  · exact hp3_28_8
  · exact hp3_29_7
  · exact hp3_30_6
  · exact hp3_31_5
  · exact hp3_32_4
  · exact hp3_33_3
  · exact hp3_34_2
  · exact hp3_35_1
  · exact hp3_36_0

private theorem shell3_s37 {a b : ℕ} (hab : a + b = 37) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 37 - a := by omega
  rw [hb_eq]
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 37 := by omega
  interval_cases a
  · exact hp3_11_26
  · exact hp3_12_25
  · exact hp3_13_24
  · exact hp3_14_23
  · exact hp3_15_22
  · exact hp3_16_21
  · exact hp3_17_20
  · exact hp3_18_19
  · exact hp3_19_18
  · exact hp3_20_17
  · exact hp3_21_16
  · exact hp3_22_15
  · exact hp3_23_14
  · exact hp3_24_13
  · exact hp3_25_12
  · exact hp3_26_11
  · exact hp3_27_10
  · exact hp3_28_9
  · exact hp3_29_8
  · exact hp3_30_7
  · exact hp3_31_6
  · exact hp3_32_5
  · exact hp3_33_4
  · exact hp3_34_3
  · exact hp3_35_2
  · exact hp3_36_1
  · exact hp3_37_0

private theorem shell3_s38 {a b : ℕ} (hab : a + b = 38) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 38 - a := by omega
  rw [hb_eq]
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 38 := by omega
  interval_cases a
  · exact hp3_12_26
  · exact hp3_13_25
  · exact hp3_14_24
  · exact hp3_15_23
  · exact hp3_16_22
  · exact hp3_17_21
  · exact hp3_18_20
  · exact hp3_19_19
  · exact hp3_20_18
  · exact hp3_21_17
  · exact hp3_22_16
  · exact hp3_23_15
  · exact hp3_24_14
  · exact hp3_25_13
  · exact hp3_26_12
  · exact hp3_27_11
  · exact hp3_28_10
  · exact hp3_29_9
  · exact hp3_30_8
  · exact hp3_31_7
  · exact hp3_32_6
  · exact hp3_33_5
  · exact hp3_34_4
  · exact hp3_35_3
  · exact hp3_36_2
  · exact hp3_37_1
  · exact hp3_38_0

private theorem shell3_s39 {a b : ℕ} (hab : a + b = 39) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 39 - a := by omega
  rw [hb_eq]
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 39 := by omega
  interval_cases a
  · exact hp3_12_27
  · exact hp3_13_26
  · exact hp3_14_25
  · exact hp3_15_24
  · exact hp3_16_23
  · exact hp3_17_22
  · exact hp3_18_21
  · exact hp3_19_20
  · exact hp3_20_19
  · exact hp3_21_18
  · exact hp3_22_17
  · exact hp3_23_16
  · exact hp3_24_15
  · exact hp3_25_14
  · exact hp3_26_13
  · exact hp3_27_12
  · exact hp3_28_11
  · exact hp3_29_10
  · exact hp3_30_9
  · exact hp3_31_8
  · exact hp3_32_7
  · exact hp3_33_6
  · exact hp3_34_5
  · exact hp3_35_4
  · exact hp3_36_3
  · exact hp3_37_2
  · exact hp3_38_1
  · exact hp3_39_0

private theorem shell3_s40 {a b : ℕ} (hab : a + b = 40) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 40 - a := by omega
  rw [hb_eq]
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 40 := by omega
  interval_cases a
  · exact hp3_12_28
  · exact hp3_13_27
  · exact hp3_14_26
  · exact hp3_15_25
  · exact hp3_16_24
  · exact hp3_17_23
  · exact hp3_18_22
  · exact hp3_19_21
  · exact hp3_20_20
  · exact hp3_21_19
  · exact hp3_22_18
  · exact hp3_23_17
  · exact hp3_24_16
  · exact hp3_25_15
  · exact hp3_26_14
  · exact hp3_27_13
  · exact hp3_28_12
  · exact hp3_29_11
  · exact hp3_30_10
  · exact hp3_31_9
  · exact hp3_32_8
  · exact hp3_33_7
  · exact hp3_34_6
  · exact hp3_35_5
  · exact hp3_36_4
  · exact hp3_37_3
  · exact hp3_38_2
  · exact hp3_39_1
  · exact hp3_40_0

private theorem shell3_s41 {a b : ℕ} (hab : a + b = 41) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  have hb_eq : b = 41 - a := by omega
  rw [hb_eq]
  have hlo : 13 ≤ a := by omega
  have hhi : a ≤ 41 := by omega
  interval_cases a
  · exact hp3_13_28
  · exact hp3_14_27
  · exact hp3_15_26
  · exact hp3_16_25
  · exact hp3_17_24
  · exact hp3_18_23
  · exact hp3_19_22
  · exact hp3_20_21
  · exact hp3_21_20
  · exact hp3_22_19
  · exact hp3_23_18
  · exact hp3_24_17
  · exact hp3_25_16
  · exact hp3_26_15
  · exact hp3_27_14
  · exact hp3_28_13
  · exact hp3_29_12
  · exact hp3_30_11
  · exact hp3_31_10
  · exact hp3_32_9
  · exact hp3_33_8
  · exact hp3_34_7
  · exact hp3_35_6
  · exact hp3_36_5
  · exact hp3_37_4
  · exact hp3_38_3
  · exact hp3_39_2
  · exact hp3_40_1
  · exact hp3_41_0

theorem halfPair4_cone3_ge20 {a b : ℕ}
    (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) (hs : 20 ≤ a + b) :
    HalfPair4 (2 ^ a * 3 ^ b) := by
  refine coneHalfPair4_of_shell (p := 3) (m := 2) (by decide) (by decide) (by decide) (by decide) rfl
    (fun x y hx2 hxy hlo hhi => ?_) a b ha2 hcone hs
  set s : ℕ := x + y with hs_def
  interval_cases s
  · exact shell3_s20 hs_def.symm hx2 hxy
  · exact shell3_s21 hs_def.symm hx2 hxy
  · exact shell3_s22 hs_def.symm hx2 hxy
  · exact shell3_s23 hs_def.symm hx2 hxy
  · exact shell3_s24 hs_def.symm hx2 hxy
  · exact shell3_s25 hs_def.symm hx2 hxy
  · exact shell3_s26 hs_def.symm hx2 hxy
  · exact shell3_s27 hs_def.symm hx2 hxy
  · exact shell3_s28 hs_def.symm hx2 hxy
  · exact shell3_s29 hs_def.symm hx2 hxy
  · exact shell3_s30 hs_def.symm hx2 hxy
  · exact shell3_s31 hs_def.symm hx2 hxy
  · exact shell3_s32 hs_def.symm hx2 hxy
  · exact shell3_s33 hs_def.symm hx2 hxy
  · exact shell3_s34 hs_def.symm hx2 hxy
  · exact shell3_s35 hs_def.symm hx2 hxy
  · exact shell3_s36 hs_def.symm hx2 hxy
  · exact shell3_s37 hs_def.symm hx2 hxy
  · exact shell3_s38 hs_def.symm hx2 hxy
  · exact shell3_s39 hs_def.symm hx2 hxy
  · exact shell3_s40 hs_def.symm hx2 hxy
  · exact shell3_s41 hs_def.symm hx2 hxy

/-! ### Section 3. Low-Sum Single-Word Certificates (`a + b < 20`) and Full Cone Theorem (`p = 3`) -/

private theorem sg3_1_2 : ZarembaBounded (2 ^ 1 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 1, 1, 2]) rfl

private theorem sg3_2_1 : ZarembaBounded (2 ^ 2 * 3 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2]) rfl

private theorem sg3_2_2 : ZarembaBounded (2 ^ 2 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 3, 1, 2]) rfl

private theorem sg3_1_4 : ZarembaBounded (2 ^ 1 * 3 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 1, 2, 4]) rfl

private theorem sg3_2_3 : ZarembaBounded (2 ^ 2 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 3, 2]) rfl

private theorem sg3_1_5 : ZarembaBounded (2 ^ 1 * 3 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 1, 4, 3]) rfl

private theorem sg3_3_3 : ZarembaBounded (2 ^ 3 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 2, 2, 4, 2]) rfl

private theorem sg3_4_2 : ZarembaBounded (2 ^ 4 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 1, 4, 2]) rfl

private theorem sg3_5_1 : ZarembaBounded (2 ^ 5 * 3 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 3, 4, 2]) rfl

private theorem sg3_1_6 : ZarembaBounded (2 ^ 1 * 3 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 4, 3, 2]) rfl

private theorem sg3_2_5 : ZarembaBounded (2 ^ 2 * 3 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 2, 1, 1, 2, 2]) rfl

private theorem sg3_3_4 : ZarembaBounded (2 ^ 3 * 3 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 2, 2, 1, 3]) rfl

private theorem sg3_4_3 : ZarembaBounded (2 ^ 4 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 4, 1, 3, 2]) rfl

private theorem sg3_5_2 : ZarembaBounded (2 ^ 5 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 1, 2, 3]) rfl

private theorem sg3_6_1 : ZarembaBounded (2 ^ 6 * 3 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 1, 2, 2, 1, 1, 1, 2]) rfl

private theorem sg3_2_6 : ZarembaBounded (2 ^ 2 * 3 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 4, 1, 1, 2, 2, 1, 3]) rfl

private theorem sg3_3_5 : ZarembaBounded (2 ^ 3 * 3 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 2, 2, 2, 1, 1, 1, 2]) rfl

private theorem sg3_4_4 : ZarembaBounded (2 ^ 4 * 3 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 1, 1, 2, 1, 2, 2, 2]) rfl

private theorem sg3_6_2 : ZarembaBounded (2 ^ 6 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 1, 1, 4, 2, 2]) rfl

private theorem sg3_7_1 : ZarembaBounded (2 ^ 7 * 3 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 4, 1, 1, 4, 2]) rfl

private theorem sg3_2_7 : ZarembaBounded (2 ^ 2 * 3 ^ 7) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 2, 1, 1, 4, 4, 1, 2]) rfl

private theorem sg3_8_1 : ZarembaBounded (2 ^ 8 * 3 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 2, 3, 1, 1, 1, 1, 1, 2]) rfl

private theorem sg3_3_7 : ZarembaBounded (2 ^ 3 * 3 ^ 7) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 2, 1, 1, 1, 4, 1, 1, 1, 2]) rfl

private theorem sg3_4_6 : ZarembaBounded (2 ^ 4 * 3 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 1, 2, 1, 3, 1, 3, 2, 2]) rfl

private theorem sg3_3_8 : ZarembaBounded (2 ^ 3 * 3 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 4, 1, 1, 1, 3, 1, 1, 2, 1, 3]) rfl

private theorem sg3_4_7 : ZarembaBounded (2 ^ 4 * 3 ^ 7) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 3, 2, 1, 2, 1, 4, 1, 1, 3]) rfl

private theorem sg3_4_8 : ZarembaBounded (2 ^ 4 * 3 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 4, 2, 2, 3, 4, 4, 2]) rfl

private theorem sg3_5_7 : ZarembaBounded (2 ^ 5 * 3 ^ 7) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2]) rfl

private theorem sg3_6_6 : ZarembaBounded (2 ^ 6 * 3 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 1, 3, 1, 1, 2, 4, 1, 2]) rfl

private theorem sg3_7_5 : ZarembaBounded (2 ^ 7 * 3 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 4, 3, 2, 3, 1, 1, 2, 3]) rfl

private theorem sg3_9_3 : ZarembaBounded (2 ^ 9 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 4, 1, 1, 2, 4, 2, 2]) rfl

private theorem sg3_9_4 : ZarembaBounded (2 ^ 9 * 3 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 2, 1, 4, 3, 2, 1, 1, 2]) rfl

private theorem sg3_10_3 : ZarembaBounded (2 ^ 10 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 3, 2, 1, 1, 2, 2, 1, 3]) rfl

private theorem sg3_5_9 : ZarembaBounded (2 ^ 5 * 3 ^ 9) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 2, 1, 3, 2, 2, 1, 1, 3, 1, 1, 1, 2, 3]) rfl

private theorem sg3_9_5 : ZarembaBounded (2 ^ 9 * 3 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 2, 3, 1, 2, 2, 1, 2, 2, 2, 2]) rfl

private theorem sg3_10_4 : ZarembaBounded (2 ^ 10 * 3 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 4, 1, 1, 4, 2, 4, 1, 2]) rfl

private theorem sg3_11_3 : ZarembaBounded (2 ^ 11 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 2, 1, 2, 2]) rfl

private theorem sg3_12_2 : ZarembaBounded (2 ^ 12 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 2, 2, 2, 4, 2, 2, 2]) rfl

private theorem sg3_13_1 : ZarembaBounded (2 ^ 13 * 3 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 1, 2, 1, 1, 4, 1, 2, 1, 2]) rfl

private theorem sg3_4_11 : ZarembaBounded (2 ^ 4 * 3 ^ 11) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 4, 1, 4, 2, 1, 1, 2, 1, 3, 1, 1, 1, 2, 1, 3]) rfl

private theorem sg3_6_9 : ZarembaBounded (2 ^ 6 * 3 ^ 9) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 3, 1, 4, 1, 1, 2, 4, 1, 1, 2, 3, 2]) rfl

private theorem sg3_11_4 : ZarembaBounded (2 ^ 11 * 3 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 1, 3, 1, 3, 2, 1, 3, 4, 2]) rfl

private theorem sg3_13_2 : ZarembaBounded (2 ^ 13 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 2, 1, 3, 2, 1, 1, 1, 2, 2]) rfl

private theorem sg3_14_1 : ZarembaBounded (2 ^ 14 * 3 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 2, 1, 2, 1, 3, 1, 1, 2, 1, 1, 3]) rfl

private theorem sg3_6_10 : ZarembaBounded (2 ^ 6 * 3 ^ 10) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 2, 3, 4, 1, 3, 2, 1, 1, 2, 4, 1, 2]) rfl

private theorem sg3_8_8 : ZarembaBounded (2 ^ 8 * 3 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 4, 1, 2, 4, 1, 2, 1, 3, 1, 4, 2]) rfl

private theorem sg3_11_5 : ZarembaBounded (2 ^ 11 * 3 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 2, 3, 1, 1, 4, 2, 1, 2, 1, 4, 1, 3]) rfl

private theorem sg3_12_4 : ZarembaBounded (2 ^ 12 * 3 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 2, 3, 1, 3, 1, 3, 1, 2, 1, 4, 1, 2]) rfl

private theorem sg3_13_3 : ZarembaBounded (2 ^ 13 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 1, 1, 1, 4, 1, 1, 1, 4, 2, 3]) rfl

private theorem sg3_15_1 : ZarembaBounded (2 ^ 15 * 3 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 2, 4, 2, 1, 2, 1, 2, 1, 1, 3]) rfl

private theorem sg3_7_10 : ZarembaBounded (2 ^ 7 * 3 ^ 10) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 4, 2, 1, 3, 1, 1, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2]) rfl

private theorem sg3_8_9 : ZarembaBounded (2 ^ 8 * 3 ^ 9) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 4, 1, 1, 4, 1, 3, 1, 2, 2, 1, 2, 1, 1, 4, 2]) rfl

private theorem sg3_15_2 : ZarembaBounded (2 ^ 15 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 4, 1, 1, 2, 3, 1, 2, 1, 1, 1, 3, 2]) rfl

private theorem sg3_15_3 : ZarembaBounded (2 ^ 15 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 1, 3, 1, 1, 1, 1, 4, 2, 3, 1, 1, 3]) rfl

private theorem sg3_16_3 : ZarembaBounded (2 ^ 16 * 3 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 1, 1, 3, 1, 1, 4, 1, 2, 2, 1, 2, 1, 1, 2]) rfl

private theorem sg3_17_2 : ZarembaBounded (2 ^ 17 * 3 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 1, 1, 1, 1, 2, 1, 1, 4, 1, 2, 3, 2, 2]) rfl

private theorem small3_s2 {a b : ℕ} (hab : a + b = 2) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne13
  have hb_eq : b = 2 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 1 := by omega
  interval_cases a
  · exfalso; exact hne11 ⟨rfl, by omega⟩

private theorem small3_s3 {a b : ℕ} (hab : a + b = 3) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 3 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 2 := by omega
  interval_cases a
  · exact sg3_1_2
  · exact sg3_2_1

private theorem small3_s4 {a b : ℕ} (hab : a + b = 4) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have hb_eq : b = 4 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 3 := by omega
  interval_cases a
  · exfalso; exact hne13 ⟨rfl, by omega⟩
  · exact sg3_2_2
  · exact hp3_3_1.zarembaBounded

private theorem small3_s5 {a b : ℕ} (hab : a + b = 5) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 5 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 4 := by omega
  interval_cases a
  · exact sg3_1_4
  · exact sg3_2_3
  · exact hp3_3_2.zarembaBounded
  · exact hp3_4_1.zarembaBounded

private theorem small3_s6 {a b : ℕ} (hab : a + b = 6) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 6 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 5 := by omega
  interval_cases a
  · exact sg3_1_5
  · exact hp3_2_4.zarembaBounded
  · exact sg3_3_3
  · exact sg3_4_2
  · exact sg3_5_1

private theorem small3_s7 {a b : ℕ} (hab : a + b = 7) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 7 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 6 := by omega
  interval_cases a
  · exact sg3_1_6
  · exact sg3_2_5
  · exact sg3_3_4
  · exact sg3_4_3
  · exact sg3_5_2
  · exact sg3_6_1

private theorem small3_s8 {a b : ℕ} (hab : a + b = 8) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 8 - a := by omega
  rw [hb_eq]
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 7 := by omega
  interval_cases a
  · exact sg3_2_6
  · exact sg3_3_5
  · exact sg3_4_4
  · exact hp3_5_3.zarembaBounded
  · exact sg3_6_2
  · exact sg3_7_1

private theorem small3_s9 {a b : ℕ} (hab : a + b = 9) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 9 - a := by omega
  rw [hb_eq]
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 8 := by omega
  interval_cases a
  · exact sg3_2_7
  · exact hp3_3_6.zarembaBounded
  · exact hp3_4_5.zarembaBounded
  · exact hp3_5_4.zarembaBounded
  · exact hp3_6_3.zarembaBounded
  · exact hp3_7_2.zarembaBounded
  · exact sg3_8_1

private theorem small3_s10 {a b : ℕ} (hab : a + b = 10) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 10 - a := by omega
  rw [hb_eq]
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 9 := by omega
  interval_cases a
  · exact hp3_2_8.zarembaBounded
  · exact sg3_3_7
  · exact sg3_4_6
  · exact hp3_5_5.zarembaBounded
  · exact hp3_6_4.zarembaBounded
  · exact hp3_7_3.zarembaBounded
  · exact hp3_8_2.zarembaBounded
  · exact hp3_9_1.zarembaBounded

private theorem small3_s11 {a b : ℕ} (hab : a + b = 11) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 11 - a := by omega
  rw [hb_eq]
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 10 := by omega
  interval_cases a
  · exact sg3_3_8
  · exact sg3_4_7
  · exact hp3_5_6.zarembaBounded
  · exact hp3_6_5.zarembaBounded
  · exact hp3_7_4.zarembaBounded
  · exact hp3_8_3.zarembaBounded
  · exact hp3_9_2.zarembaBounded
  · exact hp3_10_1.zarembaBounded

private theorem small3_s12 {a b : ℕ} (hab : a + b = 12) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 12 - a := by omega
  rw [hb_eq]
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 11 := by omega
  interval_cases a
  · exact hp3_3_9.zarembaBounded
  · exact sg3_4_8
  · exact sg3_5_7
  · exact sg3_6_6
  · exact sg3_7_5
  · exact hp3_8_4.zarembaBounded
  · exact sg3_9_3
  · exact hp3_10_2.zarembaBounded
  · exact hp3_11_1.zarembaBounded

private theorem small3_s13 {a b : ℕ} (hab : a + b = 13) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 13 - a := by omega
  rw [hb_eq]
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 12 := by omega
  interval_cases a
  · exact hp3_3_10.zarembaBounded
  · exact hp3_4_9.zarembaBounded
  · exact hp3_5_8.zarembaBounded
  · exact hp3_6_7.zarembaBounded
  · exact hp3_7_6.zarembaBounded
  · exact hp3_8_5.zarembaBounded
  · exact sg3_9_4
  · exact sg3_10_3
  · exact hp3_11_2.zarembaBounded
  · exact hp3_12_1.zarembaBounded

private theorem small3_s14 {a b : ℕ} (hab : a + b = 14) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 14 - a := by omega
  rw [hb_eq]
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 13 := by omega
  interval_cases a
  · exact hp3_4_10.zarembaBounded
  · exact sg3_5_9
  · exact hp3_6_8.zarembaBounded
  · exact hp3_7_7.zarembaBounded
  · exact hp3_8_6.zarembaBounded
  · exact sg3_9_5
  · exact sg3_10_4
  · exact sg3_11_3
  · exact sg3_12_2
  · exact sg3_13_1

private theorem small3_s15 {a b : ℕ} (hab : a + b = 15) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 15 - a := by omega
  rw [hb_eq]
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 14 := by omega
  interval_cases a
  · exact sg3_4_11
  · exact hp3_5_10.zarembaBounded
  · exact sg3_6_9
  · exact hp3_7_8.zarembaBounded
  · exact hp3_8_7.zarembaBounded
  · exact hp3_9_6.zarembaBounded
  · exact hp3_10_5.zarembaBounded
  · exact sg3_11_4
  · exact hp3_12_3.zarembaBounded
  · exact sg3_13_2
  · exact sg3_14_1

private theorem small3_s16 {a b : ℕ} (hab : a + b = 16) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 16 - a := by omega
  rw [hb_eq]
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 15 := by omega
  interval_cases a
  · exact hp3_4_12.zarembaBounded
  · exact hp3_5_11.zarembaBounded
  · exact sg3_6_10
  · exact hp3_7_9.zarembaBounded
  · exact sg3_8_8
  · exact hp3_9_7.zarembaBounded
  · exact hp3_10_6.zarembaBounded
  · exact sg3_11_5
  · exact sg3_12_4
  · exact sg3_13_3
  · exact hp3_14_2.zarembaBounded
  · exact sg3_15_1

private theorem small3_s17 {a b : ℕ} (hab : a + b = 17) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 17 - a := by omega
  rw [hb_eq]
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 16 := by omega
  interval_cases a
  · exact hp3_5_12.zarembaBounded
  · exact hp3_6_11.zarembaBounded
  · exact sg3_7_10
  · exact sg3_8_9
  · exact hp3_9_8.zarembaBounded
  · exact hp3_10_7.zarembaBounded
  · exact hp3_11_6.zarembaBounded
  · exact hp3_12_5.zarembaBounded
  · exact hp3_13_4.zarembaBounded
  · exact hp3_14_3.zarembaBounded
  · exact sg3_15_2
  · exact hp3_16_1.zarembaBounded

private theorem small3_s18 {a b : ℕ} (hab : a + b = 18) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 18 - a := by omega
  rw [hb_eq]
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 17 := by omega
  interval_cases a
  · exact hp3_5_13.zarembaBounded
  · exact hp3_6_12.zarembaBounded
  · exact hp3_7_11.zarembaBounded
  · exact hp3_8_10.zarembaBounded
  · exact hp3_9_9.zarembaBounded
  · exact hp3_10_8.zarembaBounded
  · exact hp3_11_7.zarembaBounded
  · exact hp3_12_6.zarembaBounded
  · exact hp3_13_5.zarembaBounded
  · exact hp3_14_4.zarembaBounded
  · exact sg3_15_3
  · exact hp3_16_2.zarembaBounded
  · exact hp3_17_1.zarembaBounded

private theorem small3_s19 {a b : ℕ} (hab : a + b = 19) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  have _ := hne11
  have _ := hne13
  have hb_eq : b = 19 - a := by omega
  rw [hb_eq]
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 18 := by omega
  interval_cases a
  · exact hp3_5_14.zarembaBounded
  · exact hp3_6_13.zarembaBounded
  · exact hp3_7_12.zarembaBounded
  · exact hp3_8_11.zarembaBounded
  · exact hp3_9_10.zarembaBounded
  · exact hp3_10_9.zarembaBounded
  · exact hp3_11_8.zarembaBounded
  · exact hp3_12_7.zarembaBounded
  · exact hp3_13_6.zarembaBounded
  · exact hp3_14_5.zarembaBounded
  · exact hp3_15_4.zarembaBounded
  · exact sg3_16_3
  · exact sg3_17_2
  · exact hp3_18_1.zarembaBounded

/-- **Unconditional Two-Parameter Cone `4`-Zaremba Theorem for `2^a · 3^b`**: for all `a, b : ℕ`
with `1 ≤ a + b`, `b ≤ 2 * a + 4`, `(a, b) ≠ (1, 1)`, and `(a, b) ≠ (1, 3)`,
`ZarembaBounded (2 ^ a * 3 ^ b) 4` holds (improving Shulga *Bull. London Math. Soc.* 2024,
Corollary 1.4 from bound `5` to Hensley's optimal bound `4` across the cone `b ≤ 2 a + 4`). -/
theorem zarembaBounded_two_pow_mul_three_pow_four_cone {a b : ℕ}
    (hab : 1 ≤ a + b) (hcone : b ≤ 2 * a + 4)
    (hne11 : ¬ (a = 1 ∧ b = 1)) (hne13 : ¬ (a = 1 ∧ b = 3)) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using zarembaBounded_three_pow_four (by omega)
  · by_cases hb0 : b = 0
    · subst hb0; simpa using zarembaBounded_two_pow_four (by omega)
    · by_cases ha1_eq : a = 1
      · have hs_le : a + b ≤ 7 := by omega
        have hs_ge : 2 ≤ a + b := by omega
        set s : ℕ := a + b with hs_def
        interval_cases s
        · exact small3_s2 hs_def.symm (by omega) (by omega) hcone hne11 hne13
        · exact small3_s3 hs_def.symm (by omega) (by omega) hcone hne11 hne13
        · exact small3_s4 hs_def.symm (by omega) (by omega) hcone hne11 hne13
        · exact small3_s5 hs_def.symm (by omega) (by omega) hcone hne11 hne13
        · exact small3_s6 hs_def.symm (by omega) (by omega) hcone hne11 hne13
        · exact small3_s7 hs_def.symm (by omega) (by omega) hcone hne11 hne13
      · have ha2 : 2 ≤ a := by omega
        by_cases hs20 : 20 ≤ a + b
        · exact (halfPair4_cone3_ge20 ha2 hcone hs20).zarembaBounded
        · have hs_ge : 3 ≤ a + b := by omega
          set s : ℕ := a + b with hs_def
          interval_cases s
          · exact small3_s3 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s4 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s5 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s6 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s7 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s8 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s9 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s10 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s11 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s12 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s13 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s14 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s15 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s16 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s17 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s18 hs_def.symm (by omega) (by omega) hcone hne11 hne13
          · exact small3_s19 hs_def.symm (by omega) (by omega) hcone hne11 hne13

end TruthMines.Results.ZarembaFourPowers
