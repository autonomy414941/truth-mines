module

public import TruthMines.Results.ZarembaFourPowers.ConeEngine


set_option autoImplicit false

/-!
# Kernel-Verified Two-Parameter Cone Certificates for `2^a · 5^c` (`c ≤ 2 a + 4`)

This module provides the finite dyadic shell (`20 ≤ a + c < 42`) `HalfPair4` certificates and
low-sum (`a + c < 20`) canonical word certificates proving `ZarembaBounded (2 ^ a * 5 ^ c) 4`
for every `(a, c)` in the cone `1 ≤ a + c`, `c ≤ 2 a + 4` with zero exceptions.
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-! ### Section 1. `HalfPair4` Seeds and Derivations up to `a + b = 41` (`p = 5`) -/

private theorem hp5_3_1 : HalfPair4 (2 ^ 3 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 3, 1]) (v := [1, 2, 1, 1, 1, 3]) rfl

private theorem hp5_4_1 : HalfPair4 (2 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 1, 3]) (v := [1, 2, 1, 4, 3, 1]) rfl

private theorem hp5_5_0 : HalfPair4 (2 ^ 5 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3]) (v := [1, 2, 1, 1, 3, 1]) rfl

private theorem hp5_6_0 : HalfPair4 (2 ^ 6 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 3, 1, 3]) (v := [1, 2, 1, 3, 3, 1]) rfl

private theorem hp5_2_6 : HalfPair4 (2 ^ 2 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 1, 4, 2, 1, 3, 4, 3, 1]) (v := [1, 2, 1, 2, 3, 2, 2, 1, 2, 3, 1, 3, 1, 3]) rfl

private theorem hp5_5_3 : HalfPair4 (2 ^ 5 * 5 ^ 3) :=
  hp5_3_1.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_6_2 : HalfPair4 (2 ^ 6 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 3, 2, 3, 1, 1, 3]) rfl

private theorem hp5_6_3 : HalfPair4 (2 ^ 6 * 5 ^ 3) :=
  hp5_3_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_7_2 : HalfPair4 (2 ^ 7 * 5 ^ 2) :=
  hp5_3_1.cone_mul_two rfl rfl

private theorem hp5_2_8 : HalfPair4 (2 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 4, 3, 3, 3, 1, 3, 3, 4, 1, 1, 1, 3]) (v := [1, 3, 2, 3, 4, 1, 2, 1, 3, 3, 1, 4, 3, 2, 3, 1]) rfl

private theorem hp5_3_7 : HalfPair4 (2 ^ 3 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 1, 3, 3, 4, 2, 3, 1, 2, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 2, 1, 1, 1, 3, 3, 3, 1]) rfl

private theorem hp5_4_6 : HalfPair4 (2 ^ 4 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 2, 3, 3, 1, 4, 3, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 4, 1, 3, 1, 3, 3, 4, 1, 4, 4]) rfl

private theorem hp5_7_3 : HalfPair4 (2 ^ 7 * 5 ^ 3) :=
  hp5_4_1.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_8_2 : HalfPair4 (2 ^ 8 * 5 ^ 2) :=
  hp5_3_1.cone_mul_four rfl rfl

private theorem hp5_9_1 : HalfPair4 (2 ^ 9 * 5 ^ 1) :=
  hp5_5_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_10_0 : HalfPair4 (2 ^ 10 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 1, 1, 1, 3]) (v := [1, 2, 2, 4, 3, 2, 3, 1]) rfl

private theorem hp5_4_7 : HalfPair4 (2 ^ 4 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 1, 2, 2, 2, 1, 4, 4, 3, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 4, 1, 4, 4, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp5_5_6 : HalfPair4 (2 ^ 5 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1, 3, 2, 4]) (v := [1, 2, 1, 1, 3, 2, 3, 4, 4, 3, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp5_6_5 : HalfPair4 (2 ^ 6 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 1, 2, 2, 3, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 2, 4, 1, 3, 1, 4, 4]) rfl

private theorem hp5_8_3 : HalfPair4 (2 ^ 8 * 5 ^ 3) :=
  hp5_4_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_9_2 : HalfPair4 (2 ^ 9 * 5 ^ 2) :=
  hp5_4_1.cone_mul_two rfl rfl

private theorem hp5_10_1 : HalfPair4 (2 ^ 10 * 5 ^ 1) :=
  hp5_5_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_11_0 : HalfPair4 (2 ^ 11 * 5 ^ 0) :=
  hp5_5_0.cone_mul_two rfl rfl

private theorem hp5_3_9 : HalfPair4 (2 ^ 3 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 3, 1, 4, 1, 1, 2, 1, 2, 3, 1]) (v := [1, 3, 3, 4, 1, 4, 3, 4, 1, 3, 2, 2, 1, 1, 4, 2, 1, 3]) rfl

private theorem hp5_7_5 : HalfPair4 (2 ^ 7 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 4, 1, 2, 1, 1, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 2, 2, 2, 2, 1, 4, 4, 1, 1, 3, 4, 4]) rfl

private theorem hp5_8_4 : HalfPair4 (2 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 4, 3, 3, 3, 1, 4, 3, 1]) (v := [1, 2, 1, 1, 3, 4, 4, 1, 2, 1, 3, 4, 1, 3]) rfl

private theorem hp5_10_2 : HalfPair4 (2 ^ 10 * 5 ^ 2) :=
  hp5_4_1.cone_mul_four rfl rfl

private theorem hp5_11_1 : HalfPair4 (2 ^ 11 * 5 ^ 1) :=
  hp5_6_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_12_0 : HalfPair4 (2 ^ 12 * 5 ^ 0) :=
  hp5_5_0.cone_mul_four rfl rfl

private theorem hp5_3_10 : HalfPair4 (2 ^ 3 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 1, 2, 2, 4, 4, 3, 2, 1, 4, 3, 1, 4, 2, 3, 1]) (v := [1, 2, 2, 3, 2, 4, 1, 3, 4, 4, 1, 2, 3, 4, 2, 2, 1, 1, 1, 3]) rfl

private theorem hp5_4_9 : HalfPair4 (2 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 3, 3, 1, 2, 2, 3, 1, 4, 2, 4, 3, 4]) (v := [1, 2, 1, 1, 3, 1, 2, 3, 1, 3, 4, 1, 3, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp5_5_8 : HalfPair4 (2 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 1, 2, 1, 2, 3, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 2, 4, 2, 1, 3, 2, 3, 2, 3, 2, 4]) rfl

private theorem hp5_7_6 : HalfPair4 (2 ^ 7 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 1, 3, 4, 1, 1, 4, 1, 1, 3, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 2, 4, 3, 1, 1, 2, 1, 1, 3, 2, 3]) rfl

private theorem hp5_8_5 : HalfPair4 (2 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 3, 1, 4, 4, 2, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 4, 1, 2, 1, 1, 1, 3, 2, 3, 1]) rfl

private theorem hp5_11_2 : HalfPair4 (2 ^ 11 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 1, 4, 3, 4, 2, 3]) (v := [1, 2, 2, 4, 3, 4, 1, 4, 3, 1, 3, 1]) rfl

private theorem hp5_12_1 : HalfPair4 (2 ^ 12 * 5 ^ 1) :=
  hp5_6_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_0 : HalfPair4 (2 ^ 13 * 5 ^ 0) :=
  hp5_6_0.cone_mul_two rfl rfl

private theorem hp5_5_9 : HalfPair4 (2 ^ 5 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 1, 2, 4, 1, 1, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 3, 1, 3, 4, 2, 1, 2, 1, 1, 4, 3, 1, 3, 4, 4, 1, 4]) rfl

private theorem hp5_6_8 : HalfPair4 (2 ^ 6 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 4, 3, 3, 4, 2, 4, 1, 3, 1, 3, 1, 3, 2, 4]) (v := [1, 3, 2, 3, 4, 1, 2, 1, 2, 1, 1, 1, 2, 2, 3, 4, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp5_7_7 : HalfPair4 (2 ^ 7 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 1, 4, 3, 1, 3, 2, 3, 1, 1, 3, 1, 3, 1]) (v := [1, 2, 1, 3, 3, 1, 4, 3, 4, 2, 3, 1, 3, 1, 1, 3, 2, 3]) rfl

private theorem hp5_9_5 : HalfPair4 (2 ^ 9 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 3, 1, 1, 2, 1, 4, 4, 2, 4, 4, 3, 1]) (v := [1, 3, 3, 3, 1, 1, 4, 4, 1, 2, 1, 1, 1, 2, 1, 3, 1, 3]) rfl

private theorem hp5_10_4 : HalfPair4 (2 ^ 10 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 3, 1, 1, 1, 3, 4, 1, 3, 3, 1, 3]) (v := [1, 2, 2, 3, 1, 1, 3, 2, 3, 1, 4, 3, 1, 3, 3, 1]) rfl

private theorem hp5_11_3 : HalfPair4 (2 ^ 11 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 1, 4, 1, 1, 3, 1, 1, 2, 1, 3, 4]) (v := [1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 3, 1, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp5_14_0 : HalfPair4 (2 ^ 14 * 5 ^ 0) :=
  hp5_6_0.cone_mul_four rfl rfl

private theorem hp5_4_11 : HalfPair4 (2 ^ 4 * 5 ^ 11) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 2, 4, 3, 1, 3, 1, 1, 3, 4, 1, 3, 1, 3, 2, 1, 2, 1, 2, 1, 3]) (v := [1, 3, 2, 1, 3, 1, 3, 4, 2, 3, 1, 1, 4, 3, 4, 3, 1, 2, 4, 3, 3, 1]) rfl

private theorem hp5_5_10 : HalfPair4 (2 ^ 5 * 5 ^ 10) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 1, 3, 1, 2, 1, 2, 1, 1, 4, 1, 1, 4, 3, 1, 3, 2, 2, 1, 1, 4]) (v := [1, 3, 2, 1, 2, 2, 3, 3, 4, 1, 1, 2, 1, 1, 3, 4, 2, 3, 1, 4, 1, 1, 2, 1]) rfl

private theorem hp5_7_8 : HalfPair4 (2 ^ 7 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 1, 4, 3, 3, 1, 3, 2, 1, 2, 1, 3, 1, 2, 1, 2, 3, 2, 3]) (v := [1, 2, 1, 2, 3, 4, 1, 3, 3, 1, 2, 4, 4, 4, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp5_8_7 : HalfPair4 (2 ^ 8 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 3, 4, 1, 1, 1, 4, 3, 3, 1, 3, 4, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 4, 3, 2, 3, 4, 1, 3, 3, 1, 3, 1, 2, 1]) rfl

private theorem hp5_10_5 : HalfPair4 (2 ^ 10 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 4, 3, 1, 3, 1, 2, 1, 3, 2, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 3, 4, 2, 3, 3, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp5_11_4 : HalfPair4 (2 ^ 11 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 3, 4, 2, 4, 1, 1, 3, 3, 1, 2, 1]) (v := [1, 3, 4, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 3, 1, 3, 4]) rfl

private theorem hp5_12_3 : HalfPair4 (2 ^ 12 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 4, 1, 1, 2, 1, 1, 3, 1, 3, 4]) (v := [1, 2, 1, 1, 4, 3, 1, 2, 1, 1, 4, 1, 1, 3, 3, 1, 2, 1]) rfl

private theorem hp5_13_2 : HalfPair4 (2 ^ 13 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 1, 1, 2, 1, 2, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 2, 2, 3, 2, 4, 2, 1, 3, 2, 1, 3]) rfl

private theorem hp5_4_12 : HalfPair4 (2 ^ 4 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 1, 3, 1, 1, 1, 2, 1, 1, 4, 1, 4, 1, 4, 2, 3, 1, 3, 4, 4, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 3, 1, 1, 3, 2, 4, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 3, 3, 1, 2, 1, 4, 4]) rfl

private theorem hp5_5_11 : HalfPair4 (2 ^ 5 * 5 ^ 11) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 2, 1, 1, 1, 3, 1, 4, 4, 1, 3, 3, 1, 2, 1, 3, 4, 1, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 4, 2, 3, 2, 2, 1, 4, 3, 1, 3, 4, 3, 1, 2, 2, 2, 1]) rfl

private theorem hp5_6_10 : HalfPair4 (2 ^ 6 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 4, 3, 3, 1, 2, 1, 3, 1, 2, 1, 1, 1, 2, 2, 3, 2, 3, 1]) (v := [1, 2, 2, 2, 2, 3, 1, 3, 4, 1, 3, 4, 4, 4, 2, 4, 1, 3, 1, 1, 1, 3]) rfl

private theorem hp5_8_8 : HalfPair4 (2 ^ 8 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 3, 1, 2, 1, 2, 2, 2, 1, 2, 4]) (v := [1, 3, 3, 1, 3, 2, 4, 2, 4, 3, 1, 3, 3, 4, 1, 4, 2, 1, 2, 1]) rfl

private theorem hp5_9_7 : HalfPair4 (2 ^ 9 * 5 ^ 7) :=
  hp5_5_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_10_6 : HalfPair4 (2 ^ 10 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 3, 4, 4, 1, 1, 3, 1, 3, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 4, 4, 3, 1, 1, 3, 3, 1, 3, 1, 1, 3]) rfl

private theorem hp5_11_5 : HalfPair4 (2 ^ 11 * 5 ^ 5) :=
  hp5_6_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_13_3 : HalfPair4 (2 ^ 13 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 2, 1, 3, 3, 1, 3, 4, 4, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 3, 3, 1, 3, 3, 1, 3, 1, 2, 1, 1, 3, 1]) rfl

private theorem hp5_14_2 : HalfPair4 (2 ^ 14 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 1, 2, 1, 1, 4, 4, 3, 2, 2, 1]) (v := [1, 2, 2, 2, 1, 4, 4, 1, 1, 2, 1, 3, 1, 3, 1, 4]) rfl

private theorem hp5_16_0 : HalfPair4 (2 ^ 16 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 4, 3, 3, 4, 1, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 3, 4, 1, 2, 1, 2, 2, 3]) rfl

private theorem hp5_5_12 : HalfPair4 (2 ^ 5 * 5 ^ 12) :=
  hp5_2_6.cone_mul_two rfl rfl

private theorem hp5_6_11 : HalfPair4 (2 ^ 6 * 5 ^ 11) :=
  halfPair4_of_check (w := [4, 3, 3, 2, 2, 2, 3, 2, 4, 2, 1, 3, 3, 3, 4, 1, 2, 1, 2, 1, 3, 4]) (v := [1, 2, 1, 2, 1, 3, 1, 4, 1, 3, 1, 1, 1, 2, 1, 2, 3, 1, 2, 1, 4, 3, 3, 4, 3, 1, 2, 1]) rfl

private theorem hp5_7_10 : HalfPair4 (2 ^ 7 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 1, 1, 2, 2, 3, 1, 4, 3, 1, 3, 2, 3, 1, 1, 1, 3, 1, 3, 1]) (v := [1, 2, 2, 3, 4, 3, 1, 1, 4, 1, 3, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 3, 2, 3]) rfl

private theorem hp5_8_9 : HalfPair4 (2 ^ 8 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 3, 1, 3, 1, 3, 1, 2, 3, 2, 2, 1, 2, 1, 4, 3, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 3, 3, 2, 3, 2, 1, 3, 1, 4, 3, 3, 4, 2, 3]) rfl

private theorem hp5_9_8 : HalfPair4 (2 ^ 9 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 1, 4, 4, 3, 1, 1, 2, 2, 3, 1, 4, 1, 1, 3, 4, 1, 3]) (v := [1, 2, 2, 3, 2, 3, 4, 4, 1, 1, 4, 1, 3, 2, 2, 1, 1, 3, 1, 4, 3, 1]) rfl

private theorem hp5_10_7 : HalfPair4 (2 ^ 10 * 5 ^ 7) :=
  hp5_5_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_11_6 : HalfPair4 (2 ^ 11 * 5 ^ 6) :=
  hp5_5_3.cone_mul_two rfl rfl

private theorem hp5_12_5 : HalfPair4 (2 ^ 12 * 5 ^ 5) :=
  hp5_6_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_4 : HalfPair4 (2 ^ 13 * 5 ^ 4) :=
  hp5_6_2.cone_mul_two rfl rfl

private theorem hp5_14_3 : HalfPair4 (2 ^ 14 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 3, 4, 4, 1, 3, 3, 1, 2, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 3, 3, 1, 2, 1, 4, 3, 1, 3, 4, 2, 3, 1]) rfl

private theorem hp5_15_2 : HalfPair4 (2 ^ 15 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 1, 2, 1, 3, 3, 2, 2, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 4, 3, 1, 3, 1, 4, 4, 4]) rfl

private theorem hp5_5_13 : HalfPair4 (2 ^ 5 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 1, 2, 1, 3, 3, 3, 4, 2, 2, 1, 2, 3, 2, 2, 2, 4, 3, 2, 4]) (v := [1, 2, 2, 3, 4, 4, 3, 3, 1, 2, 1, 4, 3, 1, 4, 2, 1, 3, 1, 4, 1, 3, 4, 1, 1, 1, 2, 1]) rfl

private theorem hp5_6_12 : HalfPair4 (2 ^ 6 * 5 ^ 12) :=
  hp5_2_6.cone_mul_four rfl rfl

private theorem hp5_7_11 : HalfPair4 (2 ^ 7 * 5 ^ 11) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 2, 3, 4, 3, 4, 1, 1, 1, 3, 3, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1]) (v := [1, 3, 3, 4, 1, 3, 1, 3, 1, 4, 3, 2, 3, 1, 2, 1, 3, 4, 3, 2, 3, 3, 1, 3]) rfl

private theorem hp5_8_10 : HalfPair4 (2 ^ 8 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 3, 2, 3, 4, 1, 4, 3, 3, 4, 4, 3, 2, 2, 2, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1, 4, 3, 4, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4]) rfl

private theorem hp5_9_9 : HalfPair4 (2 ^ 9 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 1, 2, 1, 1, 3, 2, 3, 2, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 3, 2, 1, 3]) (v := [1, 2, 2, 3, 2, 4, 1, 1, 3, 1, 3, 1, 2, 4, 2, 4, 1, 4, 2, 3, 1, 2, 3, 1]) rfl

private theorem hp5_10_8 : HalfPair4 (2 ^ 10 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 2, 4, 2, 1, 3, 2, 1, 4, 4, 3, 1, 4, 1, 4]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 3, 1, 2, 3, 4, 4, 2, 2, 2, 2, 1]) rfl

private theorem hp5_11_7 : HalfPair4 (2 ^ 11 * 5 ^ 7) :=
  hp5_6_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_12_6 : HalfPair4 (2 ^ 12 * 5 ^ 6) :=
  hp5_5_3.cone_mul_four rfl rfl

private theorem hp5_13_5 : HalfPair4 (2 ^ 13 * 5 ^ 5) :=
  hp5_7_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_4 : HalfPair4 (2 ^ 14 * 5 ^ 4) :=
  hp5_6_2.cone_mul_four rfl rfl

private theorem hp5_15_3 : HalfPair4 (2 ^ 15 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 2, 1, 2, 1, 1, 3, 2, 3, 1, 3, 2, 3]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 2, 4, 1, 1, 3, 1, 3, 2, 3, 1, 3, 1]) rfl

private theorem hp5_16_2 : HalfPair4 (2 ^ 16 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 3, 1, 2, 1, 3, 1, 2, 1, 1, 4, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 3, 4, 4, 4, 4, 1, 1, 2, 1, 3, 4]) rfl

private theorem hp5_18_0 : HalfPair4 (2 ^ 18 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 1, 3, 1, 3, 4, 1, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 1, 1, 3, 3, 1, 2, 1, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp5_5_14 : HalfPair4 (2 ^ 5 * 5 ^ 14) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 2, 3, 1, 4, 3, 1, 1, 3, 4, 1, 4, 3, 1, 3, 3, 1, 2, 3, 2, 3, 1, 4]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 1, 1, 3, 4, 1, 3, 1, 1, 4, 3, 4, 1, 3, 3, 1, 3, 2, 1, 3, 1, 3, 2, 2, 1]) rfl

private theorem hp5_6_13 : HalfPair4 (2 ^ 6 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 2, 1, 4, 3, 1, 3, 3, 1, 1, 1, 4, 3, 1, 4, 3, 3, 2, 3, 4, 3, 1]) (v := [1, 2, 2, 4, 3, 1, 4, 4, 1, 3, 3, 1, 3, 2, 3, 4, 2, 2, 1, 2, 1, 3, 1, 3, 1, 3, 1, 3]) rfl

private theorem hp5_7_12 : HalfPair4 (2 ^ 7 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 3, 1, 2, 1, 3, 1, 3, 2, 2, 1, 1, 3, 2, 3]) (v := [1, 2, 1, 1, 1, 4, 3, 2, 4, 2, 3, 2, 3, 2, 1, 3, 3, 3, 2, 3, 1, 4, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp5_8_11 : HalfPair4 (2 ^ 8 * 5 ^ 11) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 4, 3, 1, 1, 4, 3, 1, 2, 1, 3, 1, 2, 1, 4, 3, 1, 2, 3, 2, 2, 1, 1, 3, 1]) (v := [1, 3, 1, 4, 4, 1, 3, 1, 1, 2, 1, 3, 4, 4, 4, 4, 1, 3, 2, 1, 3, 1, 4, 1, 1, 3]) rfl

private theorem hp5_9_10 : HalfPair4 (2 ^ 9 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 4, 3, 2, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1, 1, 3, 1, 4, 3, 1, 2, 1, 3, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 3, 1, 4, 2, 4, 1, 1, 3, 4, 1, 3, 3, 3, 2, 3]) rfl

private theorem hp5_10_9 : HalfPair4 (2 ^ 10 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 1, 1, 2, 1, 1, 4, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 1, 2, 1, 4, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 1, 4, 1, 1, 2, 1, 2, 4, 1, 3, 1, 1, 4, 3, 4, 4, 1, 3]) rfl

private theorem hp5_11_8 : HalfPair4 (2 ^ 11 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 1, 2, 1, 3, 1, 3, 4, 1, 2, 1, 4, 3, 1, 3, 1, 3, 3, 1]) (v := [1, 3, 1, 3, 1, 3, 4, 3, 3, 2, 4, 3, 3, 3, 4, 2, 3, 3, 1, 3]) rfl

private theorem hp5_12_7 : HalfPair4 (2 ^ 12 * 5 ^ 7) :=
  hp5_6_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_6 : HalfPair4 (2 ^ 13 * 5 ^ 6) :=
  hp5_6_3.cone_mul_two rfl rfl

private theorem hp5_14_5 : HalfPair4 (2 ^ 14 * 5 ^ 5) :=
  hp5_7_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_4 : HalfPair4 (2 ^ 15 * 5 ^ 4) :=
  hp5_7_2.cone_mul_two rfl rfl

private theorem hp5_16_3 : HalfPair4 (2 ^ 16 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 2, 1, 3, 1, 3, 4, 1, 2, 3, 1, 2, 1, 2, 1]) (v := [1, 3, 1, 1, 4, 3, 3, 3, 2, 4, 3, 2, 1, 3, 3, 4]) rfl

private theorem hp5_17_2 : HalfPair4 (2 ^ 17 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 2, 3, 4, 2, 3, 1, 1, 2, 1, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 1, 1, 4, 3, 1, 3, 1, 1, 4, 1, 1, 3]) rfl

private theorem hp5_19_0 : HalfPair4 (2 ^ 19 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 3, 1, 3, 4, 1, 3, 1, 2, 1, 2, 1]) (v := [1, 2, 2, 3, 3, 1, 3, 3, 1, 2, 2, 3, 3, 4]) rfl

private theorem hp5_6_14 : HalfPair4 (2 ^ 6 * 5 ^ 14) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 1, 4, 3, 4, 1, 3, 4, 4, 4, 3, 2, 3, 2, 3, 4, 1, 4, 4, 1, 4]) (v := [1, 3, 1, 3, 1, 4, 3, 4, 1, 4, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1, 3, 1, 1, 1, 4, 3, 4, 1, 2, 2, 2, 1]) rfl

private theorem hp5_7_13 : HalfPair4 (2 ^ 7 * 5 ^ 13) :=
  hp5_4_6.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_8_12 : HalfPair4 (2 ^ 8 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 1, 1, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 3, 4, 1, 4, 3, 4, 1, 4, 3, 4, 1, 3, 1, 1, 3, 2, 3, 1, 4, 1, 1, 3, 2, 3, 1]) rfl

private theorem hp5_9_11 : HalfPair4 (2 ^ 9 * 5 ^ 11) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 1, 1, 2, 2, 3, 1, 3, 4, 2, 3, 3, 4, 1, 3, 2, 3, 1, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 3, 4, 1, 2, 1, 1, 4, 1, 3, 2, 4, 3, 1, 3, 1, 2, 1, 2, 2, 3, 1, 3, 1, 1, 4, 2, 4]) rfl

private theorem hp5_10_10 : HalfPair4 (2 ^ 10 * 5 ^ 10) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 3, 1, 2, 1, 2, 1, 3, 1, 4, 4, 1, 2, 1, 2, 4, 2, 1, 2, 2, 3]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 3, 4, 3, 3, 2, 2, 1, 4, 4, 2, 1, 2, 1, 2, 4, 1, 3, 1]) rfl

private theorem hp5_11_9 : HalfPair4 (2 ^ 11 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 1, 1, 4, 2, 3, 4, 1, 1, 1, 3, 4, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3]) (v := [1, 2, 2, 3, 4, 4, 1, 1, 2, 1, 1, 1, 4, 3, 2, 3, 1, 4, 4, 3, 4, 2, 3, 1]) rfl

private theorem hp5_12_8 : HalfPair4 (2 ^ 12 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 3, 3, 3, 1, 3, 3, 4, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 1, 3, 3, 1, 4, 3, 1, 3, 1, 3, 4, 1, 4, 2, 1, 3]) rfl

private theorem hp5_13_7 : HalfPair4 (2 ^ 13 * 5 ^ 7) :=
  hp5_7_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_6 : HalfPair4 (2 ^ 14 * 5 ^ 6) :=
  hp5_6_3.cone_mul_four rfl rfl

private theorem hp5_15_5 : HalfPair4 (2 ^ 15 * 5 ^ 5) :=
  hp5_8_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_4 : HalfPair4 (2 ^ 16 * 5 ^ 4) :=
  hp5_7_2.cone_mul_four rfl rfl

private theorem hp5_17_3 : HalfPair4 (2 ^ 17 * 5 ^ 3) :=
  hp5_9_1.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_18_2 : HalfPair4 (2 ^ 18 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 1, 2, 1, 1, 3, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 3, 1, 1, 4, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 4, 1, 1, 3]) rfl

private theorem hp5_19_1 : HalfPair4 (2 ^ 19 * 5 ^ 1) :=
  hp5_10_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_0 : HalfPair4 (2 ^ 20 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 3, 1, 3, 4, 3, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 3, 1, 3, 3, 1, 2, 1, 3, 3, 1, 1, 3, 1]) rfl

private theorem hp5_6_15 : HalfPair4 (2 ^ 6 * 5 ^ 15) :=
  hp5_3_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_7_14 : HalfPair4 (2 ^ 7 * 5 ^ 14) :=
  hp5_3_7.cone_mul_two rfl rfl

private theorem hp5_8_13 : HalfPair4 (2 ^ 8 * 5 ^ 13) :=
  hp5_4_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_9_12 : HalfPair4 (2 ^ 9 * 5 ^ 12) :=
  hp5_4_6.cone_mul_two rfl rfl

private theorem hp5_10_11 : HalfPair4 (2 ^ 10 * 5 ^ 11) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 4, 4, 3, 3, 1, 3, 1, 4, 1, 3, 1, 1, 1, 3, 3, 4, 1, 1, 3, 2, 3, 2, 2, 1]) (v := [1, 3, 4, 3, 4, 4, 1, 3, 3, 2, 2, 2, 3, 2, 3, 1, 2, 1, 2, 1, 1, 3, 1, 1, 1, 3, 1, 4]) rfl

private theorem hp5_11_10 : HalfPair4 (2 ^ 11 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 2, 3, 1, 3, 4, 4, 3, 1, 3, 3, 1, 1, 4, 1, 3, 1, 1, 1, 2, 1, 2, 1, 2, 1]) (v := [1, 2, 1, 3, 3, 1, 1, 1, 3, 3, 1, 2, 1, 3, 1, 3, 3, 1, 3, 1, 1, 2, 2, 3, 2, 4, 3, 4]) rfl

private theorem hp5_12_9 : HalfPair4 (2 ^ 12 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 4, 3, 2, 3, 2, 3, 2, 2, 2, 3, 1, 3, 2, 3, 1, 4, 1, 4]) (v := [1, 3, 1, 1, 4, 3, 4, 1, 3, 1, 3, 1, 1, 1, 3, 1, 4, 1, 3, 2, 3, 1, 3, 2, 2, 2, 2, 1]) rfl

private theorem hp5_13_8 : HalfPair4 (2 ^ 13 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 2, 1, 3, 4, 3, 1, 3, 3, 1, 4, 3, 1, 1, 2, 1, 1, 4, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 4, 1, 4, 3, 1, 2, 1, 3, 3, 1, 3, 3, 4, 1, 1, 4, 1, 1, 2, 1, 1, 4]) rfl

private theorem hp5_14_7 : HalfPair4 (2 ^ 14 * 5 ^ 7) :=
  hp5_7_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_6 : HalfPair4 (2 ^ 15 * 5 ^ 6) :=
  hp5_7_3.cone_mul_two rfl rfl

private theorem hp5_16_5 : HalfPair4 (2 ^ 16 * 5 ^ 5) :=
  hp5_8_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_4 : HalfPair4 (2 ^ 17 * 5 ^ 4) :=
  hp5_8_2.cone_mul_two rfl rfl

private theorem hp5_18_3 : HalfPair4 (2 ^ 18 * 5 ^ 3) :=
  hp5_9_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_19_2 : HalfPair4 (2 ^ 19 * 5 ^ 2) :=
  hp5_9_1.cone_mul_two rfl rfl

private theorem hp5_20_1 : HalfPair4 (2 ^ 20 * 5 ^ 1) :=
  hp5_10_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_0 : HalfPair4 (2 ^ 21 * 5 ^ 0) :=
  hp5_10_0.cone_mul_two rfl rfl

private theorem hp5_6_16 : HalfPair4 (2 ^ 6 * 5 ^ 16) :=
  hp5_2_8.cone_mul_four rfl rfl

private theorem hp5_7_15 : HalfPair4 (2 ^ 7 * 5 ^ 15) :=
  hp5_4_7.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_8_14 : HalfPair4 (2 ^ 8 * 5 ^ 14) :=
  hp5_3_7.cone_mul_four rfl rfl

private theorem hp5_9_13 : HalfPair4 (2 ^ 9 * 5 ^ 13) :=
  hp5_5_6.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_10_12 : HalfPair4 (2 ^ 10 * 5 ^ 12) :=
  hp5_4_6.cone_mul_four rfl rfl

private theorem hp5_11_11 : HalfPair4 (2 ^ 11 * 5 ^ 11) :=
  hp5_6_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_12_10 : HalfPair4 (2 ^ 12 * 5 ^ 10) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 1, 3, 1, 1, 4, 3, 3, 3, 1, 1, 4, 2, 3, 1]) (v := [1, 3, 1, 4, 1, 4, 1, 4, 1, 4, 3, 1, 3, 3, 3, 1, 1, 3, 4, 1, 2, 1, 3, 1, 1, 2, 1, 1, 1, 3]) rfl

private theorem hp5_13_9 : HalfPair4 (2 ^ 13 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1, 2, 1, 3, 4, 1, 3, 4, 4, 4, 1, 3]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 3, 3, 2, 3, 1, 1, 3, 3, 3, 1, 4, 3, 1, 3, 1, 2, 1, 4, 3, 1]) rfl

private theorem hp5_14_8 : HalfPair4 (2 ^ 14 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 3, 1, 1, 3, 1, 1, 4, 2, 1, 2, 1, 2, 3, 1, 3, 3, 2, 3, 1, 1, 3]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 2, 1, 2, 4, 2, 1, 3, 3, 1, 3, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp5_15_7 : HalfPair4 (2 ^ 15 * 5 ^ 7) :=
  hp5_8_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_6 : HalfPair4 (2 ^ 16 * 5 ^ 6) :=
  hp5_7_3.cone_mul_four rfl rfl

private theorem hp5_17_5 : HalfPair4 (2 ^ 17 * 5 ^ 5) :=
  hp5_9_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_18_4 : HalfPair4 (2 ^ 18 * 5 ^ 4) :=
  hp5_8_2.cone_mul_four rfl rfl

private theorem hp5_19_3 : HalfPair4 (2 ^ 19 * 5 ^ 3) :=
  hp5_10_1.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_2 : HalfPair4 (2 ^ 20 * 5 ^ 2) :=
  hp5_9_1.cone_mul_four rfl rfl

private theorem hp5_21_1 : HalfPair4 (2 ^ 21 * 5 ^ 1) :=
  hp5_11_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_0 : HalfPair4 (2 ^ 22 * 5 ^ 0) :=
  hp5_10_0.cone_mul_four rfl rfl

private theorem hp5_7_16 : HalfPair4 (2 ^ 7 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 2, 4, 2, 3, 1, 2, 1, 2, 2, 3, 1, 3, 2, 2, 2, 4, 3, 3, 3, 1, 4, 4, 3, 4, 2, 4]) (v := [1, 2, 1, 3, 3, 1, 1, 1, 2, 1, 1, 1, 3, 3, 4, 1, 3, 2, 3, 1, 4, 1, 3, 4, 1, 2, 1, 3, 4, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp5_8_15 : HalfPair4 (2 ^ 8 * 5 ^ 15) :=
  hp5_4_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_9_14 : HalfPair4 (2 ^ 9 * 5 ^ 14) :=
  hp5_4_7.cone_mul_two rfl rfl

private theorem hp5_10_13 : HalfPair4 (2 ^ 10 * 5 ^ 13) :=
  hp5_5_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_11_12 : HalfPair4 (2 ^ 11 * 5 ^ 12) :=
  hp5_5_6.cone_mul_two rfl rfl

private theorem hp5_12_11 : HalfPair4 (2 ^ 12 * 5 ^ 11) :=
  hp5_6_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_10 : HalfPair4 (2 ^ 13 * 5 ^ 10) :=
  hp5_6_5.cone_mul_two rfl rfl

private theorem hp5_14_9 : HalfPair4 (2 ^ 14 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 3, 4, 1, 3, 2, 2, 1, 2, 4, 2, 1, 4, 4, 3, 3, 1, 2, 1, 1, 4]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 2, 1, 2, 2, 3, 1, 4, 2, 1, 2, 1, 2, 3, 4, 4, 1, 3, 4, 1, 1, 2, 1]) rfl

private theorem hp5_15_8 : HalfPair4 (2 ^ 15 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 4, 3, 1, 2, 1, 1, 3, 2, 2, 1, 3, 1, 2, 1, 1, 1, 2, 1, 2, 3, 1, 2, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 3, 4, 1, 1, 3, 1, 4, 4, 4, 2, 4, 2, 1, 3, 3, 3, 1]) rfl

private theorem hp5_16_7 : HalfPair4 (2 ^ 16 * 5 ^ 7) :=
  hp5_8_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_6 : HalfPair4 (2 ^ 17 * 5 ^ 6) :=
  hp5_8_3.cone_mul_two rfl rfl

private theorem hp5_18_5 : HalfPair4 (2 ^ 18 * 5 ^ 5) :=
  hp5_9_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_19_4 : HalfPair4 (2 ^ 19 * 5 ^ 4) :=
  hp5_9_2.cone_mul_two rfl rfl

private theorem hp5_20_3 : HalfPair4 (2 ^ 20 * 5 ^ 3) :=
  hp5_10_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_2 : HalfPair4 (2 ^ 21 * 5 ^ 2) :=
  hp5_10_1.cone_mul_two rfl rfl

private theorem hp5_22_1 : HalfPair4 (2 ^ 22 * 5 ^ 1) :=
  hp5_11_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_0 : HalfPair4 (2 ^ 23 * 5 ^ 0) :=
  hp5_11_0.cone_mul_two rfl rfl

private theorem hp5_7_17 : HalfPair4 (2 ^ 7 * 5 ^ 17) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 4, 2, 2, 2, 3, 2, 3, 4, 1, 1, 1, 2, 1, 3, 1, 3, 3, 3, 1, 4, 3, 2, 4, 3, 3, 4, 1, 3, 1]) (v := [1, 2, 2, 2, 2, 4, 3, 1, 4, 1, 3, 1, 1, 1, 4, 3, 2, 4, 4, 3, 1, 2, 1, 3, 4, 1, 3, 1, 3, 4, 1, 2, 1, 2, 2, 3]) rfl

private theorem hp5_8_16 : HalfPair4 (2 ^ 8 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 3, 3, 2, 2, 1, 2, 4, 3, 1, 3, 1, 1, 3, 2, 3, 1, 2, 4, 3, 3, 1, 1, 3, 1, 1, 1, 4, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 3, 1, 2, 1, 3, 1, 4, 2, 1, 2, 1, 3, 3, 1, 1, 3, 1, 1, 1, 3, 2, 1, 2, 1, 2, 1, 3, 1, 1, 3, 2, 3, 4, 1, 1, 4]) rfl

private theorem hp5_9_15 : HalfPair4 (2 ^ 9 * 5 ^ 15) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 4, 4, 3, 2, 3, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 3, 1, 1, 4, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 1, 3, 3, 1, 3]) (v := [1, 3, 4, 3, 4, 4, 1, 1, 1, 3, 2, 4, 2, 4, 2, 1, 3, 1, 1, 2, 1, 2, 4, 1, 3, 1, 1, 4, 3, 3, 1, 3, 3, 1]) rfl

private theorem hp5_10_14 : HalfPair4 (2 ^ 10 * 5 ^ 14) :=
  hp5_4_7.cone_mul_four rfl rfl

private theorem hp5_11_13 : HalfPair4 (2 ^ 11 * 5 ^ 13) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 4, 4, 2, 1, 3, 2, 3, 2, 3, 3, 3, 1, 2, 4, 1, 1, 3, 2, 1, 3, 4, 1, 3, 4, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 3, 1, 2, 1, 2, 3, 1, 1, 1, 3, 1, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 3, 1, 2, 3, 1, 4, 3, 1, 3, 1, 3]) rfl

private theorem hp5_12_12 : HalfPair4 (2 ^ 12 * 5 ^ 12) :=
  hp5_5_6.cone_mul_four rfl rfl

private theorem hp5_13_11 : HalfPair4 (2 ^ 13 * 5 ^ 11) :=
  hp5_7_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_10 : HalfPair4 (2 ^ 14 * 5 ^ 10) :=
  hp5_6_5.cone_mul_four rfl rfl

private theorem hp5_15_9 : HalfPair4 (2 ^ 15 * 5 ^ 9) :=
  hp5_8_4.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_8 : HalfPair4 (2 ^ 16 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 3, 4, 3, 3, 1, 1, 3, 1, 3, 1, 3, 3, 1, 3, 4, 1, 3, 3, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 2, 1, 2, 1, 2, 1, 3, 1, 1, 3, 4, 3, 1, 3, 3, 1, 4, 3, 1, 2, 1, 3]) rfl

private theorem hp5_17_7 : HalfPair4 (2 ^ 17 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 4, 3, 1, 4, 3, 2, 1, 2, 1, 4, 4, 3, 3, 2, 2, 1, 3, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 3, 3, 4, 1, 2, 4, 4, 1, 2, 1, 2, 1, 3, 1, 4, 3, 1, 3]) rfl

private theorem hp5_18_6 : HalfPair4 (2 ^ 18 * 5 ^ 6) :=
  hp5_8_3.cone_mul_four rfl rfl

private theorem hp5_19_5 : HalfPair4 (2 ^ 19 * 5 ^ 5) :=
  hp5_10_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_4 : HalfPair4 (2 ^ 20 * 5 ^ 4) :=
  hp5_9_2.cone_mul_four rfl rfl

private theorem hp5_21_3 : HalfPair4 (2 ^ 21 * 5 ^ 3) :=
  hp5_11_1.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_2 : HalfPair4 (2 ^ 22 * 5 ^ 2) :=
  hp5_10_1.cone_mul_four rfl rfl

private theorem hp5_23_1 : HalfPair4 (2 ^ 23 * 5 ^ 1) :=
  hp5_12_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_24_0 : HalfPair4 (2 ^ 24 * 5 ^ 0) :=
  hp5_11_0.cone_mul_four rfl rfl

private theorem hp5_7_18 : HalfPair4 (2 ^ 7 * 5 ^ 18) :=
  hp5_3_9.cone_mul_two rfl rfl

private theorem hp5_8_17 : HalfPair4 (2 ^ 8 * 5 ^ 17) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 3, 4, 1, 2, 1, 2, 1, 3, 1, 3, 4, 4, 2, 1, 3, 3, 3, 1, 4, 4, 1, 4, 1, 4, 3, 1, 3, 3, 3, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 4, 3, 3, 4, 4, 3, 1, 3, 1, 2, 1, 2, 3, 1, 2, 1, 3, 4, 1, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 1, 3]) rfl

private theorem hp5_9_16 : HalfPair4 (2 ^ 9 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 4, 2, 3, 4, 2, 2, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 2, 2, 2, 1, 4, 4, 4, 1, 2, 2, 3, 3, 1, 2, 1]) (v := [1, 2, 1, 3, 3, 1, 3, 1, 2, 1, 1, 1, 4, 3, 1, 4, 2, 4, 2, 3, 1, 2, 4, 1, 4, 4, 1, 2, 1, 4, 4, 1, 3, 1, 3, 4]) rfl

private theorem hp5_10_15 : HalfPair4 (2 ^ 10 * 5 ^ 15) :=
  halfPair4_of_check (w := [4, 3, 4, 4, 1, 2, 2, 2, 2, 3, 3, 3, 1, 2, 1, 3, 3, 4, 1, 3, 1, 1, 4, 1, 4, 1, 1, 3, 1, 1, 2, 1, 3, 4]) (v := [1, 2, 1, 2, 1, 2, 1, 4, 4, 1, 4, 1, 3, 1, 2, 1, 3, 3, 3, 1, 2, 1, 2, 2, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp5_11_14 : HalfPair4 (2 ^ 11 * 5 ^ 14) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 1, 3, 2, 2, 1, 2, 3, 2, 3, 1, 4, 1, 4, 1, 1, 3, 3, 1, 2, 2, 3, 3, 1, 3, 2, 1, 2, 1, 2, 4]) (v := [1, 2, 1, 2, 1, 3, 1, 1, 3, 1, 4, 2, 1, 3, 1, 3, 2, 2, 2, 2, 1, 1, 3, 1, 3, 4, 1, 3, 1, 3, 3, 1, 2, 4, 2, 1, 2, 1]) rfl

private theorem hp5_12_13 : HalfPair4 (2 ^ 12 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 3, 3, 3, 4, 1, 1, 3, 2, 3, 1, 1, 3, 2, 3, 1, 4, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 3, 4, 1, 4, 1, 4, 2, 4, 1, 3, 1, 2, 1, 4, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 4, 1, 3, 1, 1, 3]) rfl

private theorem hp5_13_12 : HalfPair4 (2 ^ 13 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3, 1, 2, 1, 3, 2, 4, 1, 1, 2, 1, 1, 4, 1, 1, 2, 2, 3, 1, 4]) (v := [1, 2, 1, 1, 3, 1, 2, 4, 1, 4, 1, 4, 1, 3, 1, 1, 1, 3, 3, 3, 1, 1, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 4, 1, 3, 2, 2, 1]) rfl

private theorem hp5_14_11 : HalfPair4 (2 ^ 14 * 5 ^ 11) :=
  hp5_7_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_10 : HalfPair4 (2 ^ 15 * 5 ^ 10) :=
  hp5_7_5.cone_mul_two rfl rfl

private theorem hp5_16_9 : HalfPair4 (2 ^ 16 * 5 ^ 9) :=
  hp5_8_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_8 : HalfPair4 (2 ^ 17 * 5 ^ 8) :=
  hp5_8_4.cone_mul_two rfl rfl

private theorem hp5_18_7 : HalfPair4 (2 ^ 18 * 5 ^ 7) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 1, 1, 2, 1, 3, 1, 3, 4, 1, 3, 4, 1, 3, 1, 1, 3, 4, 1, 2, 1, 2, 4]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 1, 4, 4, 3, 1, 4, 3, 1, 4, 3, 1, 1, 3, 1, 4, 4, 2, 1, 2, 1]) rfl

private theorem hp5_19_6 : HalfPair4 (2 ^ 19 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 3, 4, 4, 3, 2, 2, 1, 1, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1, 1, 3, 1, 2, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 2, 4, 2, 1, 3, 2, 4, 1, 1, 3, 2, 1, 2, 1, 2, 4]) rfl

private theorem hp5_20_5 : HalfPair4 (2 ^ 20 * 5 ^ 5) :=
  hp5_10_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_4 : HalfPair4 (2 ^ 21 * 5 ^ 4) :=
  hp5_10_2.cone_mul_two rfl rfl

private theorem hp5_22_3 : HalfPair4 (2 ^ 22 * 5 ^ 3) :=
  hp5_11_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_2 : HalfPair4 (2 ^ 23 * 5 ^ 2) :=
  hp5_11_1.cone_mul_two rfl rfl

private theorem hp5_24_1 : HalfPair4 (2 ^ 24 * 5 ^ 1) :=
  hp5_12_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_25_0 : HalfPair4 (2 ^ 25 * 5 ^ 0) :=
  hp5_12_0.cone_mul_two rfl rfl

private theorem hp5_8_18 : HalfPair4 (2 ^ 8 * 5 ^ 18) :=
  hp5_3_9.cone_mul_four rfl rfl

private theorem hp5_9_17 : HalfPair4 (2 ^ 9 * 5 ^ 17) :=
  hp5_5_8.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_10_16 : HalfPair4 (2 ^ 10 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 3, 2, 3, 2, 2, 1, 1, 1, 2, 1, 2, 3, 4, 1, 1, 1, 3, 1, 4, 1, 1, 2, 1, 1, 1, 2, 1, 1, 4, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 2, 3, 1, 1, 1, 3, 1, 4, 2, 4, 2, 1, 4, 3, 2, 3, 2, 2, 1, 1, 4, 2, 4, 1, 1, 2, 1, 1, 3, 2, 3, 2, 4]) rfl

private theorem hp5_11_15 : HalfPair4 (2 ^ 11 * 5 ^ 15) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 3, 2, 2, 2, 3, 1, 1, 3, 4, 1, 2, 1, 1, 1, 2, 1, 2, 3, 2, 2, 1, 4, 3, 1, 1, 3, 1, 3, 1, 2, 2, 2, 1]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 3, 1, 4, 1, 3, 1, 1, 3, 1, 4, 4, 2, 4, 2, 1, 3, 1, 4, 4, 1, 3, 1, 1, 3, 4, 4, 1, 4]) rfl

private theorem hp5_12_14 : HalfPair4 (2 ^ 12 * 5 ^ 14) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 4, 4, 3, 2, 3, 1, 3, 3, 1, 2, 3, 1, 1, 1, 2, 1, 2, 1, 3, 2, 4, 2, 4, 1, 4, 1, 1, 3, 4, 1, 2, 1]) (v := [1, 3, 3, 3, 4, 4, 1, 1, 1, 3, 3, 1, 3, 2, 1, 3, 2, 4, 3, 3, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 1, 4, 4]) rfl

private theorem hp5_13_13 : HalfPair4 (2 ^ 13 * 5 ^ 13) :=
  hp5_7_6.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_12 : HalfPair4 (2 ^ 14 * 5 ^ 12) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 1, 3, 3, 2, 2, 1, 1, 3, 4, 2, 2, 2, 2, 1, 1, 3, 1, 4, 4, 4, 1, 2, 2, 2, 1, 1, 1, 2, 2, 3]) (v := [1, 3, 1, 1, 3, 3, 1, 3, 1, 4, 1, 1, 4, 3, 1, 4, 1, 4, 1, 1, 3, 4, 1, 2, 1, 4, 4, 1, 4, 2, 4, 1, 3, 1]) rfl

private theorem hp5_15_11 : HalfPair4 (2 ^ 15 * 5 ^ 11) :=
  hp5_8_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_10 : HalfPair4 (2 ^ 16 * 5 ^ 10) :=
  hp5_7_5.cone_mul_four rfl rfl

private theorem hp5_17_9 : HalfPair4 (2 ^ 17 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 4, 3, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 3, 4, 1, 3, 4, 3, 1, 1, 3, 1, 2, 1, 3]) (v := [1, 3, 1, 3, 4, 1, 3, 1, 3, 2, 4, 1, 4, 1, 4, 2, 3, 1, 4, 3, 1, 3, 1, 3, 1, 1, 3, 3, 3, 1]) rfl

private theorem hp5_18_8 : HalfPair4 (2 ^ 18 * 5 ^ 8) :=
  hp5_8_4.cone_mul_four rfl rfl

private theorem hp5_19_7 : HalfPair4 (2 ^ 19 * 5 ^ 7) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 1, 1, 3, 2, 3, 1, 2, 1, 4, 3, 2, 4, 1, 1, 3, 1, 1, 4, 3, 3, 1, 3]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 4, 1, 1, 1, 2, 1, 1, 3, 1, 1, 3, 4, 1, 3, 3, 1]) rfl

private theorem hp5_20_6 : HalfPair4 (2 ^ 20 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 1, 2, 2, 3, 1, 4, 1, 4, 1, 1, 2, 1, 2, 3, 1]) (v := [1, 3, 1, 1, 4, 3, 2, 3, 2, 3, 2, 4, 2, 4, 1, 3, 2, 2, 2, 2, 1, 1, 4, 2, 1, 3]) rfl

private theorem hp5_21_5 : HalfPair4 (2 ^ 21 * 5 ^ 5) :=
  hp5_11_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_4 : HalfPair4 (2 ^ 22 * 5 ^ 4) :=
  hp5_10_2.cone_mul_four rfl rfl

private theorem hp5_23_3 : HalfPair4 (2 ^ 23 * 5 ^ 3) :=
  hp5_12_1.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_24_2 : HalfPair4 (2 ^ 24 * 5 ^ 2) :=
  hp5_11_1.cone_mul_four rfl rfl

private theorem hp5_25_1 : HalfPair4 (2 ^ 25 * 5 ^ 1) :=
  hp5_13_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_26_0 : HalfPair4 (2 ^ 26 * 5 ^ 0) :=
  hp5_12_0.cone_mul_four rfl rfl

private theorem hp5_8_19 : HalfPair4 (2 ^ 8 * 5 ^ 19) :=
  hp5_4_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_9_18 : HalfPair4 (2 ^ 9 * 5 ^ 18) :=
  hp5_4_9.cone_mul_two rfl rfl

private theorem hp5_10_17 : HalfPair4 (2 ^ 10 * 5 ^ 17) :=
  hp5_5_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_11_16 : HalfPair4 (2 ^ 11 * 5 ^ 16) :=
  hp5_5_8.cone_mul_two rfl rfl

private theorem hp5_12_15 : HalfPair4 (2 ^ 12 * 5 ^ 15) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 1, 2, 3, 2, 2, 2, 2, 1, 3, 3, 1, 1, 4, 2, 1, 2, 1, 3, 4, 1, 1, 3, 1, 4, 1, 3, 4, 1, 2, 3, 2, 2, 1]) (v := [1, 3, 1, 4, 1, 4, 2, 1, 3, 1, 4, 1, 4, 3, 1, 3, 1, 1, 2, 1, 2, 4, 3, 1, 2, 1, 1, 3, 2, 2, 2, 4, 3, 2, 1, 3, 1, 4]) rfl

private theorem hp5_13_14 : HalfPair4 (2 ^ 13 * 5 ^ 14) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 3, 4, 2, 3, 1, 2, 3, 4, 1, 3, 4, 4, 3, 2, 3, 2, 1, 3, 4, 3, 1, 3, 3, 4, 2, 3]) (v := [1, 2, 1, 1, 1, 3, 3, 1, 2, 1, 1, 1, 3, 2, 1, 4, 3, 3, 1, 2, 1, 3, 1, 3, 1, 3, 1, 2, 3, 1, 3, 1, 3, 3, 1, 4, 3, 1, 3, 1]) rfl

private theorem hp5_14_13 : HalfPair4 (2 ^ 14 * 5 ^ 13) :=
  hp5_7_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_12 : HalfPair4 (2 ^ 15 * 5 ^ 12) :=
  hp5_7_6.cone_mul_two rfl rfl

private theorem hp5_16_11 : HalfPair4 (2 ^ 16 * 5 ^ 11) :=
  hp5_8_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_10 : HalfPair4 (2 ^ 17 * 5 ^ 10) :=
  hp5_8_5.cone_mul_two rfl rfl

private theorem hp5_18_9 : HalfPair4 (2 ^ 18 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 4, 2, 3, 1, 1, 1, 4, 4, 3, 4, 4, 3, 3, 1, 1, 1, 2, 1, 2, 4, 4, 1, 3]) (v := [1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 1, 1, 3, 2, 3, 4, 4, 1, 3, 1, 2, 1, 2, 1, 3, 2, 4, 2, 1, 2, 1, 4, 3, 1]) rfl

private theorem hp5_19_8 : HalfPair4 (2 ^ 19 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 2, 1, 2, 1, 3, 1, 1, 2, 1, 1, 1, 3, 4, 3, 4, 1, 1, 3, 4, 1, 3, 3, 1, 2, 4]) (v := [1, 2, 1, 3, 4, 1, 4, 3, 3, 1, 1, 4, 2, 3, 1, 3, 1, 4, 3, 1, 1, 4, 3, 3, 1, 3, 2, 1, 2, 1]) rfl

private theorem hp5_20_7 : HalfPair4 (2 ^ 20 * 5 ^ 7) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 1, 3, 1, 1, 4, 1, 3, 1, 4, 4, 3, 3, 1, 3, 3, 2, 2, 1, 2, 3, 2, 2, 1]) (v := [1, 3, 1, 3, 2, 2, 2, 3, 1, 1, 2, 2, 3, 4, 1, 2, 1, 2, 1, 3, 3, 1, 3, 1, 4, 2, 1, 3, 1, 4]) rfl

private theorem hp5_21_6 : HalfPair4 (2 ^ 21 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1, 2, 1, 3, 4, 1, 2, 2, 2, 1, 3, 1, 3, 2, 1, 2, 1, 2, 4]) (v := [1, 2, 1, 3, 4, 2, 1, 3, 2, 4, 3, 3, 1, 4, 4, 1, 4, 4, 3, 1, 2, 4, 2, 1, 2, 1]) rfl

private theorem hp5_22_5 : HalfPair4 (2 ^ 22 * 5 ^ 5) :=
  hp5_11_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_4 : HalfPair4 (2 ^ 23 * 5 ^ 4) :=
  hp5_11_2.cone_mul_two rfl rfl

private theorem hp5_24_3 : HalfPair4 (2 ^ 24 * 5 ^ 3) :=
  hp5_12_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_25_2 : HalfPair4 (2 ^ 25 * 5 ^ 2) :=
  hp5_12_1.cone_mul_two rfl rfl

private theorem hp5_26_1 : HalfPair4 (2 ^ 26 * 5 ^ 1) :=
  hp5_13_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_27_0 : HalfPair4 (2 ^ 27 * 5 ^ 0) :=
  hp5_13_0.cone_mul_two rfl rfl

private theorem hp5_8_20 : HalfPair4 (2 ^ 8 * 5 ^ 20) :=
  hp5_3_10.cone_mul_four rfl rfl

private theorem hp5_9_19 : HalfPair4 (2 ^ 9 * 5 ^ 19) :=
  hp5_5_9.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_10_18 : HalfPair4 (2 ^ 10 * 5 ^ 18) :=
  hp5_4_9.cone_mul_four rfl rfl

private theorem hp5_11_17 : HalfPair4 (2 ^ 11 * 5 ^ 17) :=
  hp5_6_8.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_12_16 : HalfPair4 (2 ^ 12 * 5 ^ 16) :=
  hp5_5_8.cone_mul_four rfl rfl

private theorem hp5_13_15 : HalfPair4 (2 ^ 13 * 5 ^ 15) :=
  hp5_7_7.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_14 : HalfPair4 (2 ^ 14 * 5 ^ 14) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 4, 4, 3, 2, 2, 1, 3, 3, 1, 3, 4, 2, 4, 2, 3, 1, 2, 1, 3, 2, 4, 2, 4, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 3, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1, 4, 3, 1, 3, 3, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 3, 3, 1, 1, 1, 2, 1, 1, 1, 2, 2, 3, 2, 4]) rfl

private theorem hp5_15_13 : HalfPair4 (2 ^ 15 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 3, 4, 2, 3, 3, 1, 3, 2, 1, 2, 1, 2, 1, 3, 2, 3, 2, 2, 1, 2, 3, 2, 2, 1, 2, 4, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 4, 3, 1, 3, 1, 3, 3, 1, 2, 4, 3, 3, 1, 1, 1, 3, 1, 4, 2, 1, 3, 1, 4, 2, 1, 2, 1, 4, 4]) rfl

private theorem hp5_16_12 : HalfPair4 (2 ^ 16 * 5 ^ 12) :=
  hp5_7_6.cone_mul_four rfl rfl

private theorem hp5_17_11 : HalfPair4 (2 ^ 17 * 5 ^ 11) :=
  hp5_9_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_18_10 : HalfPair4 (2 ^ 18 * 5 ^ 10) :=
  hp5_8_5.cone_mul_four rfl rfl

private theorem hp5_19_9 : HalfPair4 (2 ^ 19 * 5 ^ 9) :=
  hp5_10_4.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_8 : HalfPair4 (2 ^ 20 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 2, 1, 3, 3, 4, 3, 4, 1, 1, 2, 1, 2, 1, 3, 4, 1, 4, 3, 1, 1, 2, 1, 2, 4]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 2, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 4, 3, 3, 1, 4, 3, 4, 1, 1, 4, 2, 1, 2, 1]) rfl

private theorem hp5_21_7 : HalfPair4 (2 ^ 21 * 5 ^ 7) :=
  hp5_11_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_6 : HalfPair4 (2 ^ 22 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 3, 4, 2, 4, 2, 1, 2, 2, 3, 2, 1, 3, 1, 4, 2, 3, 2, 2, 1, 1, 1, 3]) (v := [1, 3, 1, 1, 4, 3, 3, 1, 2, 1, 1, 1, 2, 1, 2, 4, 1, 3, 1, 2, 3, 2, 2, 1, 1, 1, 3, 1, 4, 2, 3, 1]) rfl

private theorem hp5_23_5 : HalfPair4 (2 ^ 23 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 3, 3, 4, 1, 4, 1, 3, 2, 3, 3, 4, 3, 1, 3, 1, 3, 4, 2, 2, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 1, 2, 2, 2, 2, 3, 1, 3, 1, 2, 1, 2, 1, 3, 3, 2, 4, 3, 1, 4]) rfl

private theorem hp5_24_4 : HalfPair4 (2 ^ 24 * 5 ^ 4) :=
  hp5_11_2.cone_mul_four rfl rfl

private theorem hp5_25_3 : HalfPair4 (2 ^ 25 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 4, 1, 2, 1, 1, 4, 1, 4, 2, 1, 3, 1, 4, 2, 1, 2, 1, 2, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 4, 4, 1, 1, 2, 2, 2, 1, 2, 3, 2, 2, 1, 2, 4, 2, 1, 3]) rfl

private theorem hp5_26_2 : HalfPair4 (2 ^ 26 * 5 ^ 2) :=
  hp5_12_1.cone_mul_four rfl rfl

private theorem hp5_27_1 : HalfPair4 (2 ^ 27 * 5 ^ 1) :=
  hp5_14_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_28_0 : HalfPair4 (2 ^ 28 * 5 ^ 0) :=
  hp5_13_0.cone_mul_four rfl rfl

private theorem hp5_9_20 : HalfPair4 (2 ^ 9 * 5 ^ 20) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 2, 3, 2, 2, 2, 2, 2, 2, 1, 1, 4, 4, 1, 2, 2, 4, 3, 4, 4, 3, 1, 2, 1, 3, 1, 3, 3, 3, 1, 1, 4, 1, 3, 4, 2, 3]) (v := [1, 2, 1, 2, 1, 3, 2, 1, 3, 1, 4, 1, 4, 1, 4, 1, 1, 2, 1, 4, 4, 1, 3, 4, 1, 3, 1, 2, 1, 3, 4, 4, 3, 1, 2, 1, 3, 1, 1, 2, 2, 4, 3, 1, 3, 1]) rfl

private theorem hp5_10_19 : HalfPair4 (2 ^ 10 * 5 ^ 19) :=
  hp5_5_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_11_18 : HalfPair4 (2 ^ 11 * 5 ^ 18) :=
  hp5_5_9.cone_mul_two rfl rfl

private theorem hp5_12_17 : HalfPair4 (2 ^ 12 * 5 ^ 17) :=
  hp5_6_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_16 : HalfPair4 (2 ^ 13 * 5 ^ 16) :=
  hp5_6_8.cone_mul_two rfl rfl

private theorem hp5_14_15 : HalfPair4 (2 ^ 14 * 5 ^ 15) :=
  hp5_7_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_14 : HalfPair4 (2 ^ 15 * 5 ^ 14) :=
  hp5_7_7.cone_mul_two rfl rfl

private theorem hp5_16_13 : HalfPair4 (2 ^ 16 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4, 3, 3, 3, 1, 4, 4, 1, 4, 1, 1, 2, 2, 2, 2, 2, 1, 2, 3, 1, 3, 4, 1, 3, 1]) (v := [1, 2, 1, 1, 4, 1, 4, 1, 4, 1, 4, 1, 3, 4, 1, 2, 1, 3, 4, 1, 2, 2, 2, 1, 1, 4, 1, 4, 1, 4, 2, 1, 3, 3, 1, 2, 2, 3]) rfl

private theorem hp5_17_12 : HalfPair4 (2 ^ 17 * 5 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 4, 1, 3, 2, 2, 1, 3, 1, 3, 3, 1, 2, 1, 1, 1, 3, 2, 1, 2, 2, 3, 2, 3, 1, 2, 3, 1, 1, 4, 2, 3, 1]) (v := [1, 3, 1, 3, 1, 3, 1, 2, 2, 3, 1, 4, 4, 3, 1, 3, 4, 2, 3, 1, 2, 4, 1, 3, 1, 1, 1, 3, 2, 1, 3, 1, 1, 2, 1, 1, 1, 3]) rfl

private theorem hp5_18_11 : HalfPair4 (2 ^ 18 * 5 ^ 11) :=
  hp5_9_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_19_10 : HalfPair4 (2 ^ 19 * 5 ^ 10) :=
  hp5_9_5.cone_mul_two rfl rfl

private theorem hp5_20_9 : HalfPair4 (2 ^ 20 * 5 ^ 9) :=
  hp5_10_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_8 : HalfPair4 (2 ^ 21 * 5 ^ 8) :=
  hp5_10_4.cone_mul_two rfl rfl

private theorem hp5_22_7 : HalfPair4 (2 ^ 22 * 5 ^ 7) :=
  hp5_11_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_6 : HalfPair4 (2 ^ 23 * 5 ^ 6) :=
  hp5_11_3.cone_mul_two rfl rfl

private theorem hp5_24_5 : HalfPair4 (2 ^ 24 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 3, 3, 1, 4, 3, 4, 4, 1, 1, 3, 1, 1, 3, 4, 1, 2, 1, 2, 1, 2, 1, 3]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 2, 1, 3, 4, 1, 4, 4, 3, 1, 1, 3, 1, 1, 4, 3, 3, 4, 3, 3, 1]) rfl

private theorem hp5_25_4 : HalfPair4 (2 ^ 25 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 1, 3, 1, 3, 1, 3, 3, 3, 1, 1, 3, 4, 4, 4, 1, 1, 3, 4, 1, 2, 1, 3]) (v := [1, 3, 2, 1, 2, 2, 3, 4, 3, 1, 2, 1, 3, 1, 1, 4, 4, 4, 3, 1, 1, 4, 3, 3, 3, 1]) rfl

private theorem hp5_26_3 : HalfPair4 (2 ^ 26 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 4, 4, 3, 4, 4, 1, 3, 4, 3, 4, 2, 4, 3, 3, 1, 2, 3, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 3, 1, 4, 4, 3, 3, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3, 2, 1, 3]) rfl

private theorem hp5_27_2 : HalfPair4 (2 ^ 27 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 2, 2, 2, 1, 2, 3, 1, 3, 1, 3, 1, 1, 3, 2, 3, 2, 3, 2, 1, 3]) (v := [1, 2, 2, 3, 4, 4, 1, 4, 2, 1, 3, 4, 3, 1, 1, 3, 1, 1, 1, 3, 1, 3, 1, 2, 3, 1]) rfl

private theorem hp5_28_1 : HalfPair4 (2 ^ 28 * 5 ^ 1) :=
  hp5_14_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_29_0 : HalfPair4 (2 ^ 29 * 5 ^ 0) :=
  hp5_14_0.cone_mul_two rfl rfl

private theorem hp5_9_21 : HalfPair4 (2 ^ 9 * 5 ^ 21) :=
  hp5_5_10.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_10_20 : HalfPair4 (2 ^ 10 * 5 ^ 20) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 1, 4, 3, 2, 3, 2, 3, 2, 1, 3, 1, 3, 2, 4, 3, 2, 1, 2, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 4, 1, 2, 1, 1, 3, 2, 2, 1, 3, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 3, 4, 1, 1, 1, 3, 1, 3, 1, 2, 3, 2, 3, 1, 3, 4, 1, 2, 4, 3, 4, 4, 3, 2, 2, 1, 4, 4, 1, 1, 3, 1, 4, 4, 3, 1]) rfl

private theorem hp5_11_19 : HalfPair4 (2 ^ 11 * 5 ^ 19) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 4, 4, 3, 1, 1, 3, 1, 2, 1, 2, 1, 3, 1, 3, 4, 4, 2, 1, 3, 1, 1, 2, 1, 1, 1, 3, 1, 4, 4, 1, 3, 2, 1, 3, 2, 4, 1, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 2, 1, 3, 1, 3, 1, 1, 3, 3, 4, 4, 3, 1, 3, 1, 2, 1, 2, 3, 1, 1, 4, 2, 3, 2, 2, 1, 4, 3, 1, 2, 3, 1, 1, 1, 2, 2, 2, 1]) rfl

private theorem hp5_12_18 : HalfPair4 (2 ^ 12 * 5 ^ 18) :=
  hp5_5_9.cone_mul_four rfl rfl

private theorem hp5_13_17 : HalfPair4 (2 ^ 13 * 5 ^ 17) :=
  hp5_7_8.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_16 : HalfPair4 (2 ^ 14 * 5 ^ 16) :=
  hp5_6_8.cone_mul_four rfl rfl

private theorem hp5_15_15 : HalfPair4 (2 ^ 15 * 5 ^ 15) :=
  hp5_8_7.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_14 : HalfPair4 (2 ^ 16 * 5 ^ 14) :=
  hp5_7_7.cone_mul_four rfl rfl

private theorem hp5_17_13 : HalfPair4 (2 ^ 17 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 2, 1, 4, 3, 3, 3, 2, 2, 1, 1, 3, 4, 1, 1, 3, 1, 2, 1, 4, 3, 2, 4, 4, 4, 1, 1, 2, 2, 2, 1, 2, 3, 2, 2, 1]) (v := [1, 2, 1, 2, 3, 4, 1, 2, 1, 3, 1, 4, 1, 1, 4, 3, 1, 1, 3, 3, 3, 4, 1, 1, 1, 2, 1, 3, 1, 2, 1, 1, 4, 1, 4, 2, 1, 3, 1, 4]) rfl

private theorem hp5_18_12 : HalfPair4 (2 ^ 18 * 5 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 4, 4, 4, 3, 2, 3, 1, 4, 3, 2, 3, 3, 4, 1, 3, 1, 1, 1, 3, 1, 4, 1, 1, 2, 1, 4, 3, 2, 2, 2, 2, 1]) (v := [1, 3, 1, 3, 4, 4, 4, 1, 1, 1, 3, 4, 1, 3, 1, 3, 1, 2, 1, 2, 2, 3, 2, 3, 2, 2, 1, 1, 4, 4, 1, 3, 1, 4, 1, 4]) rfl

private theorem hp5_19_11 : HalfPair4 (2 ^ 19 * 5 ^ 11) :=
  hp5_10_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_10 : HalfPair4 (2 ^ 20 * 5 ^ 10) :=
  hp5_9_5.cone_mul_four rfl rfl

private theorem hp5_21_9 : HalfPair4 (2 ^ 21 * 5 ^ 9) :=
  hp5_11_4.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_8 : HalfPair4 (2 ^ 22 * 5 ^ 8) :=
  hp5_10_4.cone_mul_four rfl rfl

private theorem hp5_23_7 : HalfPair4 (2 ^ 23 * 5 ^ 7) :=
  hp5_12_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_24_6 : HalfPair4 (2 ^ 24 * 5 ^ 6) :=
  hp5_11_3.cone_mul_four rfl rfl

private theorem hp5_25_5 : HalfPair4 (2 ^ 25 * 5 ^ 5) :=
  hp5_13_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_26_4 : HalfPair4 (2 ^ 26 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 4, 3, 1, 1, 4, 3, 3, 1, 4, 3, 4, 3, 1, 2, 4, 3, 4, 2, 3, 1]) (v := [1, 2, 2, 3, 1, 3, 4, 1, 1, 3, 4, 1, 3, 3, 4, 1, 3, 1, 3, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3]) rfl

private theorem hp5_27_3 : HalfPair4 (2 ^ 27 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 3, 1, 2, 1, 3, 4, 4, 4, 3, 3, 1, 3, 1, 2, 1, 3, 3, 2, 2, 1]) (v := [1, 3, 1, 1, 4, 3, 4, 4, 3, 1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 4, 4, 3, 1, 3, 1, 4]) rfl

private theorem hp5_28_2 : HalfPair4 (2 ^ 28 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 2, 3, 4, 1, 3, 1, 3, 3, 1, 3, 4, 3, 2, 2, 1, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 3, 1, 1, 1, 4, 3, 4, 3, 1, 3, 3, 1, 3, 1, 3, 1, 4, 1, 1, 3, 2, 4]) rfl

private theorem hp5_29_1 : HalfPair4 (2 ^ 29 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 4, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 4, 1, 2, 4, 3, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 3, 1, 4, 4, 1, 1, 3, 1, 4, 1, 1, 4, 3, 2, 1, 2, 1, 3, 4]) rfl

private theorem hp5_30_0 : HalfPair4 (2 ^ 30 * 5 ^ 0) :=
  hp5_14_0.cone_mul_four rfl rfl

private theorem hp5_9_22 : HalfPair4 (2 ^ 9 * 5 ^ 22) :=
  hp5_4_11.cone_mul_two rfl rfl

private theorem hp5_10_21 : HalfPair4 (2 ^ 10 * 5 ^ 21) :=
  hp5_5_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_11_20 : HalfPair4 (2 ^ 11 * 5 ^ 20) :=
  hp5_5_10.cone_mul_two rfl rfl

private theorem hp5_12_19 : HalfPair4 (2 ^ 12 * 5 ^ 19) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 3, 2, 3, 2, 2, 2, 2, 2, 2, 1, 4, 3, 4, 4, 1, 1, 4, 2, 4, 1, 4, 1, 1, 3, 3, 1, 2, 1, 2, 1, 3, 2, 4, 4, 4, 4, 3, 1]) (v := [1, 3, 2, 3, 1, 1, 1, 3, 1, 4, 1, 4, 1, 4, 4, 1, 4, 4, 3, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 1, 3, 4, 3, 3, 1, 1, 1, 2, 1, 3, 1, 2, 1, 3, 1, 3]) rfl

private theorem hp5_13_18 : HalfPair4 (2 ^ 13 * 5 ^ 18) :=
  halfPair4_of_check (w := [4, 2, 4, 4, 4, 2, 3, 2, 2, 1, 1, 3, 1, 4, 3, 2, 3, 2, 3, 2, 4, 3, 2, 1, 2, 1, 1, 3, 1, 1, 1, 2, 2, 3, 1, 1, 3, 2, 3, 2, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 4, 1, 1, 3, 4, 1, 3, 1, 3, 1, 1, 1, 3, 1, 3, 4, 1, 2, 4, 1, 1, 3, 2, 4, 1, 3, 1, 1, 3, 1, 1, 1, 3, 1, 4]) rfl

private theorem hp5_14_17 : HalfPair4 (2 ^ 14 * 5 ^ 17) :=
  hp5_7_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_16 : HalfPair4 (2 ^ 15 * 5 ^ 16) :=
  hp5_7_8.cone_mul_two rfl rfl

private theorem hp5_16_15 : HalfPair4 (2 ^ 16 * 5 ^ 15) :=
  hp5_8_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_14 : HalfPair4 (2 ^ 17 * 5 ^ 14) :=
  hp5_8_7.cone_mul_two rfl rfl

private theorem hp5_18_13 : HalfPair4 (2 ^ 18 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 3, 4, 3, 2, 2, 1, 3, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 4, 4, 1, 3, 1, 4, 2, 3, 4, 4, 4, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 3, 4, 1, 3, 1, 3, 1, 4, 4, 4, 3, 3, 2, 3, 4, 1, 2, 1, 4, 3, 2, 2, 1, 1, 1, 4, 4, 4, 3, 1, 1, 3]) rfl

private theorem hp5_19_12 : HalfPair4 (2 ^ 19 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 4, 3, 2, 3, 2, 4, 3, 1, 3, 1, 2, 4, 2, 1, 2, 2, 2, 2, 3, 3, 3, 1, 1, 1, 2, 2, 2, 1, 2, 3, 1]) (v := [1, 2, 1, 3, 4, 1, 3, 4, 1, 1, 1, 3, 1, 3, 4, 2, 3, 2, 1, 2, 1, 2, 4, 1, 4, 1, 3, 1, 2, 1, 3, 2, 4, 1, 4, 2, 1, 3]) rfl

private theorem hp5_20_11 : HalfPair4 (2 ^ 20 * 5 ^ 11) :=
  hp5_10_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_10 : HalfPair4 (2 ^ 21 * 5 ^ 10) :=
  hp5_10_5.cone_mul_two rfl rfl

private theorem hp5_22_9 : HalfPair4 (2 ^ 22 * 5 ^ 9) :=
  hp5_11_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_8 : HalfPair4 (2 ^ 23 * 5 ^ 8) :=
  hp5_11_4.cone_mul_two rfl rfl

private theorem hp5_24_7 : HalfPair4 (2 ^ 24 * 5 ^ 7) :=
  hp5_12_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_25_6 : HalfPair4 (2 ^ 25 * 5 ^ 6) :=
  hp5_12_3.cone_mul_two rfl rfl

private theorem hp5_26_5 : HalfPair4 (2 ^ 26 * 5 ^ 5) :=
  hp5_13_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_27_4 : HalfPair4 (2 ^ 27 * 5 ^ 4) :=
  hp5_13_2.cone_mul_two rfl rfl

private theorem hp5_28_3 : HalfPair4 (2 ^ 28 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 2, 4, 2, 1, 2, 2, 3, 2, 1, 2, 2, 2, 2, 4, 4, 3, 1, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 3, 2, 1, 2, 1, 2, 4, 1, 3, 1, 2, 4, 1, 4, 1, 3, 4, 4, 2, 2, 1, 2, 4]) rfl

private theorem hp5_29_2 : HalfPair4 (2 ^ 29 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 2, 1, 2, 3, 1, 2, 4, 2, 1, 2, 1, 3, 1, 2, 2, 2, 1, 2, 1, 3, 3, 3, 1]) (v := [1, 2, 1, 3, 4, 1, 4, 2, 1, 3, 2, 1, 2, 1, 2, 4, 4, 4, 1, 4, 3, 3, 1, 2, 1, 3]) rfl

private theorem hp5_30_1 : HalfPair4 (2 ^ 30 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 1, 4, 2, 1, 2, 1, 1, 1, 3, 4, 3, 1, 3, 1, 3, 1, 1, 3, 4, 1, 3]) (v := [1, 3, 1, 3, 2, 2, 2, 2, 1, 2, 4, 2, 3, 1, 3, 1, 3, 4, 3, 1, 1, 3, 1, 4, 3, 1]) rfl

private theorem hp5_31_0 : HalfPair4 (2 ^ 31 * 5 ^ 0) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 1, 1, 2, 1, 2, 3, 2, 3, 3, 1, 2, 1, 4, 4, 2, 3, 1, 1, 4]) (v := [1, 3, 1, 4, 1, 3, 1, 1, 4, 2, 1, 3, 1, 3, 1, 3, 4, 4, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp5_10_22 : HalfPair4 (2 ^ 10 * 5 ^ 22) :=
  hp5_4_11.cone_mul_four rfl rfl

private theorem hp5_11_21 : HalfPair4 (2 ^ 11 * 5 ^ 21) :=
  hp5_6_10.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_12_20 : HalfPair4 (2 ^ 12 * 5 ^ 20) :=
  hp5_5_10.cone_mul_four rfl rfl

private theorem hp5_13_19 : HalfPair4 (2 ^ 13 * 5 ^ 19) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 3, 3, 2, 2, 2, 2, 2, 3, 3, 3, 1, 1, 4, 3, 1, 3, 2, 4, 2, 1, 3, 1, 3, 1, 2, 3, 1, 4, 3, 1, 2, 1, 2, 2, 3, 3, 4]) (v := [1, 3, 1, 4, 1, 3, 1, 2, 1, 3, 1, 4, 1, 4, 1, 3, 1, 2, 1, 3, 1, 1, 2, 1, 3, 3, 1, 1, 1, 2, 1, 2, 3, 2, 3, 2, 1, 3, 4, 1, 3, 3, 4, 1, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp5_14_18 : HalfPair4 (2 ^ 14 * 5 ^ 18) :=
  halfPair4_of_check (w := [4, 3, 4, 4, 4, 2, 3, 2, 2, 1, 2, 1, 3, 3, 4, 2, 4, 3, 4, 3, 3, 4, 4, 1, 4, 3, 4, 2, 3, 1, 3, 2, 3, 1, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 4, 3, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 4, 4, 3, 4, 1, 4, 3, 1, 3, 2, 3, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp5_15_17 : HalfPair4 (2 ^ 15 * 5 ^ 17) :=
  hp5_8_8.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_16 : HalfPair4 (2 ^ 16 * 5 ^ 16) :=
  hp5_7_8.cone_mul_four rfl rfl

private theorem hp5_17_15 : HalfPair4 (2 ^ 17 * 5 ^ 15) :=
  hp5_9_7.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_18_14 : HalfPair4 (2 ^ 18 * 5 ^ 14) :=
  hp5_8_7.cone_mul_four rfl rfl

private theorem hp5_19_13 : HalfPair4 (2 ^ 19 * 5 ^ 13) :=
  hp5_10_6.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_12 : HalfPair4 (2 ^ 20 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 3, 2, 2, 2, 2, 1, 3, 1, 3, 1, 3, 2, 4, 3, 2, 3, 1, 2, 1, 3, 4, 1, 2, 2, 4, 3, 1, 1, 3, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 4, 1, 4, 4, 3, 2, 3, 1, 3, 4, 1, 1, 1, 3, 3, 3, 1, 4, 4, 1, 3, 4, 1, 1, 3, 2, 3]) rfl

private theorem hp5_21_11 : HalfPair4 (2 ^ 21 * 5 ^ 11) :=
  hp5_11_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_10 : HalfPair4 (2 ^ 22 * 5 ^ 10) :=
  hp5_10_5.cone_mul_four rfl rfl

private theorem hp5_23_9 : HalfPair4 (2 ^ 23 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 2, 3, 1, 1, 1, 3, 4, 1, 2, 1, 2, 1, 2, 1, 3, 3, 4, 1, 3, 4, 1, 3, 1, 1, 3, 4, 2, 3]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 2, 3, 1, 4, 4, 3, 4, 3, 1, 4, 3, 3, 1, 2, 2, 3, 1, 1, 4, 3, 1, 3, 1]) rfl

private theorem hp5_24_8 : HalfPair4 (2 ^ 24 * 5 ^ 8) :=
  hp5_11_4.cone_mul_four rfl rfl

private theorem hp5_25_7 : HalfPair4 (2 ^ 25 * 5 ^ 7) :=
  hp5_13_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_26_6 : HalfPair4 (2 ^ 26 * 5 ^ 6) :=
  hp5_12_3.cone_mul_four rfl rfl

private theorem hp5_27_5 : HalfPair4 (2 ^ 27 * 5 ^ 5) :=
  hp5_14_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_28_4 : HalfPair4 (2 ^ 28 * 5 ^ 4) :=
  hp5_13_2.cone_mul_four rfl rfl

private theorem hp5_29_3 : HalfPair4 (2 ^ 29 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 2, 4, 3, 1, 1, 2, 2, 2, 2, 3, 1, 1, 3, 4, 3, 1, 2, 1, 2, 1, 2, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 2, 4, 1, 3, 4, 1, 1, 4, 1, 4, 1, 3, 1, 1, 3, 1, 3, 1, 3, 3, 4, 2, 1, 3, 1, 1, 3]) rfl

private theorem hp5_30_2 : HalfPair4 (2 ^ 30 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 2, 1, 3, 1, 1, 3, 1, 3, 2, 3, 1, 4, 2, 4, 1, 4, 1, 1, 3, 3, 3, 1]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 2, 3, 1, 1, 3, 2, 3, 1, 3, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 1, 2, 1, 3]) rfl

private theorem hp5_31_1 : HalfPair4 (2 ^ 31 * 5 ^ 1) :=
  hp5_16_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_32_0 : HalfPair4 (2 ^ 32 * 5 ^ 0) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 3, 2, 4, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 1, 4, 3, 1, 2, 1, 3, 1, 2, 1, 1, 4]) (v := [1, 3, 2, 3, 1, 1, 1, 2, 1, 1, 4, 2, 4, 2, 3, 2, 2, 1, 3, 4, 4, 4, 1, 1, 2, 1]) rfl

private theorem hp5_10_23 : HalfPair4 (2 ^ 10 * 5 ^ 23) :=
  hp5_5_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_11_22 : HalfPair4 (2 ^ 11 * 5 ^ 22) :=
  hp5_5_11.cone_mul_two rfl rfl

private theorem hp5_12_21 : HalfPair4 (2 ^ 12 * 5 ^ 21) :=
  hp5_6_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_20 : HalfPair4 (2 ^ 13 * 5 ^ 20) :=
  hp5_6_10.cone_mul_two rfl rfl

private theorem hp5_14_19 : HalfPair4 (2 ^ 14 * 5 ^ 19) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 3, 4, 2, 2, 2, 4, 4, 3, 2, 1, 4, 3, 1, 1, 2, 1, 1, 3, 1, 3, 4, 1, 4, 2, 1, 2, 1, 2, 4, 1, 4, 2, 1, 3, 1, 1, 3, 3, 3, 1]) (v := [1, 3, 1, 3, 1, 2, 1, 4, 3, 1, 4, 1, 3, 4, 4, 1, 2, 3, 4, 1, 1, 4, 1, 1, 3, 3, 1, 2, 2, 2, 1, 2, 4, 2, 1, 2, 2, 2, 1, 2, 3, 1, 1, 3, 1, 2, 1, 3]) rfl

private theorem hp5_15_18 : HalfPair4 (2 ^ 15 * 5 ^ 18) :=
  halfPair4_of_check (w := [4, 4, 4, 1, 3, 1, 2, 3, 2, 2, 2, 3, 2, 1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 4, 4, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 1, 3, 1, 4, 2, 1, 3, 1, 3, 1, 2, 1, 3]) (v := [1, 2, 1, 3, 1, 2, 2, 3, 2, 1, 3, 1, 4, 1, 3, 1, 2, 3, 1, 1, 4, 3, 4, 4, 1, 2, 2, 3, 1, 1, 3, 1, 1, 3, 2, 3, 2, 2, 1, 2, 3, 2, 3, 3, 3, 1]) rfl

private theorem hp5_16_17 : HalfPair4 (2 ^ 16 * 5 ^ 17) :=
  hp5_8_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_16 : HalfPair4 (2 ^ 17 * 5 ^ 16) :=
  hp5_8_8.cone_mul_two rfl rfl

private theorem hp5_18_15 : HalfPair4 (2 ^ 18 * 5 ^ 15) :=
  hp5_9_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_19_14 : HalfPair4 (2 ^ 19 * 5 ^ 14) :=
  hp5_9_7.cone_mul_two rfl rfl

private theorem hp5_20_13 : HalfPair4 (2 ^ 20 * 5 ^ 13) :=
  hp5_10_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_12 : HalfPair4 (2 ^ 21 * 5 ^ 12) :=
  hp5_10_6.cone_mul_two rfl rfl

private theorem hp5_22_11 : HalfPair4 (2 ^ 22 * 5 ^ 11) :=
  hp5_11_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_10 : HalfPair4 (2 ^ 23 * 5 ^ 10) :=
  hp5_11_5.cone_mul_two rfl rfl

private theorem hp5_24_9 : HalfPair4 (2 ^ 24 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 1, 3, 3, 2, 2, 2, 3, 4, 3, 1, 4, 4, 1, 1, 2, 1, 2, 4, 2, 4, 1, 3, 1, 1, 3, 2, 2, 1, 3, 1, 2, 1]) (v := [1, 3, 1, 1, 3, 3, 1, 3, 1, 4, 1, 3, 1, 3, 1, 3, 4, 1, 2, 1, 1, 4, 2, 1, 2, 1, 1, 1, 2, 2, 3, 1, 1, 3, 1, 4, 4, 4]) rfl

private theorem hp5_25_8 : HalfPair4 (2 ^ 25 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 2, 1, 2, 2, 2, 1, 2, 3, 1, 1, 4, 1, 3, 1, 1, 3, 2, 3, 2, 1, 4, 3, 4, 3, 2, 3, 3, 4]) (v := [1, 2, 1, 3, 1, 3, 3, 4, 1, 4, 2, 1, 3, 1, 1, 2, 2, 3, 1, 1, 3, 1, 3, 1, 2, 3, 4, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp5_26_7 : HalfPair4 (2 ^ 26 * 5 ^ 7) :=
  hp5_13_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_27_6 : HalfPair4 (2 ^ 27 * 5 ^ 6) :=
  hp5_13_3.cone_mul_two rfl rfl

private theorem hp5_28_5 : HalfPair4 (2 ^ 28 * 5 ^ 5) :=
  hp5_14_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_29_4 : HalfPair4 (2 ^ 29 * 5 ^ 4) :=
  hp5_14_2.cone_mul_two rfl rfl

private theorem hp5_30_3 : HalfPair4 (2 ^ 30 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 1, 1, 2, 1, 4, 3, 1, 1, 1, 2, 1, 1, 3, 2, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1, 1, 3, 1]) (v := [1, 3, 1, 4, 1, 3, 1, 1, 4, 4, 1, 3, 2, 4, 1, 1, 3, 1, 4, 4, 3, 2, 3, 3, 4, 1, 1, 3]) rfl

private theorem hp5_31_2 : HalfPair4 (2 ^ 31 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 2, 2, 2, 1, 2, 4, 3, 1, 2, 1, 2, 1, 3, 1, 4, 2, 4]) (v := [1, 3, 1, 4, 1, 4, 1, 4, 1, 3, 1, 2, 4, 1, 4, 2, 1, 2, 1, 3, 4, 3, 3, 2, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp5_32_1 : HalfPair4 (2 ^ 32 * 5 ^ 1) :=
  hp5_16_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_33_0 : HalfPair4 (2 ^ 33 * 5 ^ 0) :=
  hp5_16_0.cone_mul_two rfl rfl

private theorem hp5_10_24 : HalfPair4 (2 ^ 10 * 5 ^ 24) :=
  hp5_4_12.cone_mul_four rfl rfl

private theorem hp5_11_23 : HalfPair4 (2 ^ 11 * 5 ^ 23) :=
  hp5_6_11.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_12_22 : HalfPair4 (2 ^ 12 * 5 ^ 22) :=
  hp5_5_11.cone_mul_four rfl rfl

private theorem hp5_13_21 : HalfPair4 (2 ^ 13 * 5 ^ 21) :=
  hp5_7_10.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_20 : HalfPair4 (2 ^ 14 * 5 ^ 20) :=
  hp5_6_10.cone_mul_four rfl rfl

private theorem hp5_15_19 : HalfPair4 (2 ^ 15 * 5 ^ 19) :=
  hp5_8_9.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_18 : HalfPair4 (2 ^ 16 * 5 ^ 18) :=
  halfPair4_of_check (w := [4, 4, 1, 2, 1, 4, 3, 2, 2, 2, 2, 2, 3, 2, 1, 2, 1, 1, 1, 2, 1, 2, 4, 4, 1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 1, 4, 4, 2, 3, 1, 1, 3, 2, 2, 2, 3]) (v := [1, 2, 1, 4, 4, 4, 1, 3, 1, 4, 1, 4, 1, 3, 1, 2, 4, 2, 4, 2, 1, 2, 1, 4, 4, 3, 4, 1, 1, 4, 3, 4, 1, 2, 1, 1, 1, 3, 1, 1, 3, 1, 4, 1, 3, 1]) rfl

private theorem hp5_17_17 : HalfPair4 (2 ^ 17 * 5 ^ 17) :=
  hp5_9_8.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_18_16 : HalfPair4 (2 ^ 18 * 5 ^ 16) :=
  hp5_8_8.cone_mul_four rfl rfl

private theorem hp5_19_15 : HalfPair4 (2 ^ 19 * 5 ^ 15) :=
  hp5_10_7.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_14 : HalfPair4 (2 ^ 20 * 5 ^ 14) :=
  hp5_9_7.cone_mul_four rfl rfl

private theorem hp5_21_13 : HalfPair4 (2 ^ 21 * 5 ^ 13) :=
  hp5_11_6.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_12 : HalfPair4 (2 ^ 22 * 5 ^ 12) :=
  hp5_10_6.cone_mul_four rfl rfl

private theorem hp5_23_11 : HalfPair4 (2 ^ 23 * 5 ^ 11) :=
  hp5_12_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_24_10 : HalfPair4 (2 ^ 24 * 5 ^ 10) :=
  hp5_11_5.cone_mul_four rfl rfl

private theorem hp5_25_9 : HalfPair4 (2 ^ 25 * 5 ^ 9) :=
  hp5_13_4.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_26_8 : HalfPair4 (2 ^ 26 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 1, 4, 3, 2, 1, 2, 1, 1, 3, 1, 2, 1, 4, 3, 2, 4, 3, 1, 2, 1, 1, 4, 2, 3, 1, 1, 1, 2, 1, 4, 3, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 1, 2, 4, 1, 1, 3, 3, 3, 4, 1, 1, 1, 2, 1, 3, 4, 1, 1, 2, 1, 1, 1, 3, 2, 4, 4, 1, 3]) rfl

private theorem hp5_27_7 : HalfPair4 (2 ^ 27 * 5 ^ 7) :=
  hp5_14_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_28_6 : HalfPair4 (2 ^ 28 * 5 ^ 6) :=
  hp5_13_3.cone_mul_four rfl rfl

private theorem hp5_29_5 : HalfPair4 (2 ^ 29 * 5 ^ 5) :=
  hp5_15_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_30_4 : HalfPair4 (2 ^ 30 * 5 ^ 4) :=
  hp5_14_2.cone_mul_four rfl rfl

private theorem hp5_31_3 : HalfPair4 (2 ^ 31 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 4, 1, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 3, 1, 3, 3, 1, 1, 3, 1, 2, 1, 2, 2, 3, 1, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 4, 1, 1, 3, 3, 1, 3, 1, 1, 3, 3, 4, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp5_32_2 : HalfPair4 (2 ^ 32 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 3, 1, 4, 4, 3, 4, 4, 1, 3, 1, 1, 3, 1, 1, 1, 3, 1, 1, 3, 2, 1, 3]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 3, 3, 4, 4, 1, 3, 1, 2, 2, 3, 1, 1, 3, 2, 3, 1, 1, 3, 1, 2, 3, 1]) rfl

private theorem hp5_33_1 : HalfPair4 (2 ^ 33 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 1, 4, 3, 3, 4, 4, 2, 3, 3, 1, 2, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 3, 2, 2, 1, 2, 1, 4, 4, 3, 1, 3, 1, 3, 4, 3, 4, 1, 3, 1, 1, 4]) rfl

private theorem hp5_34_0 : HalfPair4 (2 ^ 34 * 5 ^ 0) :=
  hp5_16_0.cone_mul_four rfl rfl

private theorem hp5_11_24 : HalfPair4 (2 ^ 11 * 5 ^ 24) :=
  hp5_5_12.cone_mul_two rfl rfl

private theorem hp5_12_23 : HalfPair4 (2 ^ 12 * 5 ^ 23) :=
  hp5_6_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_22 : HalfPair4 (2 ^ 13 * 5 ^ 22) :=
  hp5_6_11.cone_mul_two rfl rfl

private theorem hp5_14_21 : HalfPair4 (2 ^ 14 * 5 ^ 21) :=
  hp5_7_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_20 : HalfPair4 (2 ^ 15 * 5 ^ 20) :=
  hp5_7_10.cone_mul_two rfl rfl

private theorem hp5_16_19 : HalfPair4 (2 ^ 16 * 5 ^ 19) :=
  hp5_8_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_18 : HalfPair4 (2 ^ 17 * 5 ^ 18) :=
  hp5_8_9.cone_mul_two rfl rfl

private theorem hp5_18_17 : HalfPair4 (2 ^ 18 * 5 ^ 17) :=
  hp5_9_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_19_16 : HalfPair4 (2 ^ 19 * 5 ^ 16) :=
  hp5_9_8.cone_mul_two rfl rfl

private theorem hp5_20_15 : HalfPair4 (2 ^ 20 * 5 ^ 15) :=
  hp5_10_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_14 : HalfPair4 (2 ^ 21 * 5 ^ 14) :=
  hp5_10_7.cone_mul_two rfl rfl

private theorem hp5_22_13 : HalfPair4 (2 ^ 22 * 5 ^ 13) :=
  hp5_11_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_12 : HalfPair4 (2 ^ 23 * 5 ^ 12) :=
  hp5_11_6.cone_mul_two rfl rfl

private theorem hp5_24_11 : HalfPair4 (2 ^ 24 * 5 ^ 11) :=
  hp5_12_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_25_10 : HalfPair4 (2 ^ 25 * 5 ^ 10) :=
  hp5_12_5.cone_mul_two rfl rfl

private theorem hp5_26_9 : HalfPair4 (2 ^ 26 * 5 ^ 9) :=
  hp5_13_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_27_8 : HalfPair4 (2 ^ 27 * 5 ^ 8) :=
  hp5_13_4.cone_mul_two rfl rfl

private theorem hp5_28_7 : HalfPair4 (2 ^ 28 * 5 ^ 7) :=
  hp5_14_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_29_6 : HalfPair4 (2 ^ 29 * 5 ^ 6) :=
  hp5_14_3.cone_mul_two rfl rfl

private theorem hp5_30_5 : HalfPair4 (2 ^ 30 * 5 ^ 5) :=
  hp5_15_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_31_4 : HalfPair4 (2 ^ 31 * 5 ^ 4) :=
  hp5_15_2.cone_mul_two rfl rfl

private theorem hp5_32_3 : HalfPair4 (2 ^ 32 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 4, 1, 3, 2, 3, 1, 1, 4, 3, 1, 3, 4, 1, 1, 4]) (v := [1, 3, 1, 1, 4, 3, 3, 4, 2, 4, 3, 4, 1, 1, 2, 2, 3, 1, 3, 1, 1, 3, 4, 2, 4, 3, 1, 1, 2, 1]) rfl

private theorem hp5_33_2 : HalfPair4 (2 ^ 33 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 4, 3, 4, 1, 2, 1, 3, 1, 3, 1, 1, 2, 1, 1, 1, 3, 1, 1, 3, 4, 1, 3, 2, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 3, 4, 4, 1, 4, 4, 4, 3, 1, 1, 4, 2, 3, 1, 1, 3, 1, 4, 3, 1, 1, 1, 3, 1, 1, 3]) rfl

private theorem hp5_34_1 : HalfPair4 (2 ^ 34 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 3, 3, 1, 3, 4, 1, 2, 1, 2, 1, 4, 3, 3, 1, 3, 1, 4, 2, 4, 1, 3, 1]) (v := [1, 3, 1, 4, 1, 4, 1, 3, 1, 3, 3, 1, 4, 4, 3, 3, 4, 1, 3, 3, 2, 2, 1, 1, 1, 2, 2, 3]) rfl

private theorem hp5_35_0 : HalfPair4 (2 ^ 35 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 2, 1, 2, 4, 1, 1, 4, 3, 1, 3, 1, 1, 4, 1, 4, 1, 1, 3, 1, 4, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 2, 4, 2, 1, 2, 1, 1, 3, 4, 2, 3, 1, 1, 2, 2, 2, 1, 1, 3, 2, 2, 1, 3, 4]) rfl

private theorem hp5_11_25 : HalfPair4 (2 ^ 11 * 5 ^ 25) :=
  hp5_6_12.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_12_24 : HalfPair4 (2 ^ 12 * 5 ^ 24) :=
  hp5_5_12.cone_mul_four rfl rfl

private theorem hp5_13_23 : HalfPair4 (2 ^ 13 * 5 ^ 23) :=
  hp5_7_11.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_22 : HalfPair4 (2 ^ 14 * 5 ^ 22) :=
  hp5_6_11.cone_mul_four rfl rfl

private theorem hp5_15_21 : HalfPair4 (2 ^ 15 * 5 ^ 21) :=
  hp5_8_10.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_20 : HalfPair4 (2 ^ 16 * 5 ^ 20) :=
  hp5_7_10.cone_mul_four rfl rfl

private theorem hp5_17_19 : HalfPair4 (2 ^ 17 * 5 ^ 19) :=
  hp5_9_9.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_18_18 : HalfPair4 (2 ^ 18 * 5 ^ 18) :=
  hp5_8_9.cone_mul_four rfl rfl

private theorem hp5_19_17 : HalfPair4 (2 ^ 19 * 5 ^ 17) :=
  hp5_10_8.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_16 : HalfPair4 (2 ^ 20 * 5 ^ 16) :=
  hp5_9_8.cone_mul_four rfl rfl

private theorem hp5_21_15 : HalfPair4 (2 ^ 21 * 5 ^ 15) :=
  hp5_11_7.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_14 : HalfPair4 (2 ^ 22 * 5 ^ 14) :=
  hp5_10_7.cone_mul_four rfl rfl

private theorem hp5_23_13 : HalfPair4 (2 ^ 23 * 5 ^ 13) :=
  hp5_12_6.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_24_12 : HalfPair4 (2 ^ 24 * 5 ^ 12) :=
  hp5_11_6.cone_mul_four rfl rfl

private theorem hp5_25_11 : HalfPair4 (2 ^ 25 * 5 ^ 11) :=
  hp5_13_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_26_10 : HalfPair4 (2 ^ 26 * 5 ^ 10) :=
  hp5_12_5.cone_mul_four rfl rfl

private theorem hp5_27_9 : HalfPair4 (2 ^ 27 * 5 ^ 9) :=
  hp5_14_4.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_28_8 : HalfPair4 (2 ^ 28 * 5 ^ 8) :=
  hp5_13_4.cone_mul_four rfl rfl

private theorem hp5_29_7 : HalfPair4 (2 ^ 29 * 5 ^ 7) :=
  hp5_15_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_30_6 : HalfPair4 (2 ^ 30 * 5 ^ 6) :=
  hp5_14_3.cone_mul_four rfl rfl

private theorem hp5_31_5 : HalfPair4 (2 ^ 31 * 5 ^ 5) :=
  hp5_16_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_32_4 : HalfPair4 (2 ^ 32 * 5 ^ 4) :=
  hp5_15_2.cone_mul_four rfl rfl

private theorem hp5_33_3 : HalfPair4 (2 ^ 33 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 2, 3, 1, 2, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1, 1, 3, 1, 2, 1, 3, 3, 1, 3, 1, 3, 1, 4, 3, 1]) (v := [1, 2, 1, 3, 3, 1, 1, 1, 3, 3, 3, 2, 3, 3, 3, 2, 3, 1, 1, 3, 3, 3, 1, 3, 3, 2, 3, 4, 1, 3]) rfl

private theorem hp5_34_2 : HalfPair4 (2 ^ 34 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 2, 3, 1, 3, 1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 4, 3, 1, 1, 1, 3, 1, 4, 3, 1, 3]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 1, 1, 3, 4, 4, 2, 3, 2, 3, 2, 4, 4, 1, 3, 2, 3, 2, 2, 1, 3, 3, 1]) rfl

private theorem hp5_35_1 : HalfPair4 (2 ^ 35 * 5 ^ 1) :=
  hp5_18_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_36_0 : HalfPair4 (2 ^ 36 * 5 ^ 0) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 2, 3, 4, 4, 1, 1, 3, 1, 4, 3, 1, 2, 1, 4, 3, 3, 1, 2, 1, 3, 3, 1]) (v := [1, 3, 1, 1, 4, 3, 2, 1, 4, 4, 3, 1, 1, 3, 4, 1, 3, 3, 3, 4, 1, 3, 4, 3, 1, 3]) rfl

private theorem hp5_11_26 : HalfPair4 (2 ^ 11 * 5 ^ 26) :=
  hp5_5_13.cone_mul_two rfl rfl

private theorem hp5_12_25 : HalfPair4 (2 ^ 12 * 5 ^ 25) :=
  hp5_6_12.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_24 : HalfPair4 (2 ^ 13 * 5 ^ 24) :=
  hp5_6_12.cone_mul_two rfl rfl

private theorem hp5_14_23 : HalfPair4 (2 ^ 14 * 5 ^ 23) :=
  hp5_7_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_22 : HalfPair4 (2 ^ 15 * 5 ^ 22) :=
  hp5_7_11.cone_mul_two rfl rfl

private theorem hp5_16_21 : HalfPair4 (2 ^ 16 * 5 ^ 21) :=
  hp5_8_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_20 : HalfPair4 (2 ^ 17 * 5 ^ 20) :=
  hp5_8_10.cone_mul_two rfl rfl

private theorem hp5_18_19 : HalfPair4 (2 ^ 18 * 5 ^ 19) :=
  hp5_9_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_19_18 : HalfPair4 (2 ^ 19 * 5 ^ 18) :=
  hp5_9_9.cone_mul_two rfl rfl

private theorem hp5_20_17 : HalfPair4 (2 ^ 20 * 5 ^ 17) :=
  hp5_10_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_16 : HalfPair4 (2 ^ 21 * 5 ^ 16) :=
  hp5_10_8.cone_mul_two rfl rfl

private theorem hp5_22_15 : HalfPair4 (2 ^ 22 * 5 ^ 15) :=
  hp5_11_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_14 : HalfPair4 (2 ^ 23 * 5 ^ 14) :=
  hp5_11_7.cone_mul_two rfl rfl

private theorem hp5_24_13 : HalfPair4 (2 ^ 24 * 5 ^ 13) :=
  hp5_12_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_25_12 : HalfPair4 (2 ^ 25 * 5 ^ 12) :=
  hp5_12_6.cone_mul_two rfl rfl

private theorem hp5_26_11 : HalfPair4 (2 ^ 26 * 5 ^ 11) :=
  hp5_13_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_27_10 : HalfPair4 (2 ^ 27 * 5 ^ 10) :=
  hp5_13_5.cone_mul_two rfl rfl

private theorem hp5_28_9 : HalfPair4 (2 ^ 28 * 5 ^ 9) :=
  hp5_14_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_29_8 : HalfPair4 (2 ^ 29 * 5 ^ 8) :=
  hp5_14_4.cone_mul_two rfl rfl

private theorem hp5_30_7 : HalfPair4 (2 ^ 30 * 5 ^ 7) :=
  hp5_15_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_31_6 : HalfPair4 (2 ^ 31 * 5 ^ 6) :=
  hp5_15_3.cone_mul_two rfl rfl

private theorem hp5_32_5 : HalfPair4 (2 ^ 32 * 5 ^ 5) :=
  hp5_16_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_33_4 : HalfPair4 (2 ^ 33 * 5 ^ 4) :=
  hp5_16_2.cone_mul_two rfl rfl

private theorem hp5_34_3 : HalfPair4 (2 ^ 34 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 1, 2, 1, 2, 4, 2, 1, 2, 1, 4, 3, 1, 2, 3, 1, 1, 4, 2, 3, 1, 1, 3, 2, 2, 1, 2, 1, 3]) (v := [1, 2, 1, 3, 1, 2, 1, 3, 4, 2, 1, 2, 1, 2, 4, 4, 1, 3, 2, 1, 3, 1, 1, 2, 1, 1, 1, 3, 1, 1, 3, 1, 4, 3, 3, 1]) rfl

private theorem hp5_35_2 : HalfPair4 (2 ^ 35 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 2, 3, 3, 1, 2, 2, 4, 3, 4, 1, 4, 3, 1, 3, 1, 3, 4, 1, 3, 4, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 4, 3, 1, 3, 1, 3, 4, 1, 3, 4, 1, 4, 3, 4, 2, 3, 3, 1, 2, 2, 4, 3, 2, 3, 1]) rfl

private theorem hp5_36_1 : HalfPair4 (2 ^ 36 * 5 ^ 1) :=
  hp5_18_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_37_0 : HalfPair4 (2 ^ 37 * 5 ^ 0) :=
  hp5_18_0.cone_mul_two rfl rfl

private theorem hp5_12_26 : HalfPair4 (2 ^ 12 * 5 ^ 26) :=
  hp5_5_13.cone_mul_four rfl rfl

private theorem hp5_13_25 : HalfPair4 (2 ^ 13 * 5 ^ 25) :=
  hp5_7_12.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_24 : HalfPair4 (2 ^ 14 * 5 ^ 24) :=
  hp5_6_12.cone_mul_four rfl rfl

private theorem hp5_15_23 : HalfPair4 (2 ^ 15 * 5 ^ 23) :=
  hp5_8_11.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_22 : HalfPair4 (2 ^ 16 * 5 ^ 22) :=
  hp5_7_11.cone_mul_four rfl rfl

private theorem hp5_17_21 : HalfPair4 (2 ^ 17 * 5 ^ 21) :=
  hp5_9_10.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_18_20 : HalfPair4 (2 ^ 18 * 5 ^ 20) :=
  hp5_8_10.cone_mul_four rfl rfl

private theorem hp5_19_19 : HalfPair4 (2 ^ 19 * 5 ^ 19) :=
  hp5_10_9.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_18 : HalfPair4 (2 ^ 20 * 5 ^ 18) :=
  hp5_9_9.cone_mul_four rfl rfl

private theorem hp5_21_17 : HalfPair4 (2 ^ 21 * 5 ^ 17) :=
  hp5_11_8.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_16 : HalfPair4 (2 ^ 22 * 5 ^ 16) :=
  hp5_10_8.cone_mul_four rfl rfl

private theorem hp5_23_15 : HalfPair4 (2 ^ 23 * 5 ^ 15) :=
  hp5_12_7.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_24_14 : HalfPair4 (2 ^ 24 * 5 ^ 14) :=
  hp5_11_7.cone_mul_four rfl rfl

private theorem hp5_25_13 : HalfPair4 (2 ^ 25 * 5 ^ 13) :=
  hp5_13_6.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_26_12 : HalfPair4 (2 ^ 26 * 5 ^ 12) :=
  hp5_12_6.cone_mul_four rfl rfl

private theorem hp5_27_11 : HalfPair4 (2 ^ 27 * 5 ^ 11) :=
  hp5_14_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_28_10 : HalfPair4 (2 ^ 28 * 5 ^ 10) :=
  hp5_13_5.cone_mul_four rfl rfl

private theorem hp5_29_9 : HalfPair4 (2 ^ 29 * 5 ^ 9) :=
  hp5_15_4.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_30_8 : HalfPair4 (2 ^ 30 * 5 ^ 8) :=
  hp5_14_4.cone_mul_four rfl rfl

private theorem hp5_31_7 : HalfPair4 (2 ^ 31 * 5 ^ 7) :=
  hp5_16_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_32_6 : HalfPair4 (2 ^ 32 * 5 ^ 6) :=
  hp5_15_3.cone_mul_four rfl rfl

private theorem hp5_33_5 : HalfPair4 (2 ^ 33 * 5 ^ 5) :=
  hp5_17_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_34_4 : HalfPair4 (2 ^ 34 * 5 ^ 4) :=
  hp5_16_2.cone_mul_four rfl rfl

private theorem hp5_35_3 : HalfPair4 (2 ^ 35 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 4, 4, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 1, 3, 3, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 1, 4, 2, 4, 1, 4, 1, 1, 4, 4, 3, 2, 3, 2, 3, 2, 4, 2, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp5_36_2 : HalfPair4 (2 ^ 36 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 2, 3, 2, 3, 3, 3, 1, 2, 3, 1, 3, 4, 1, 3, 1, 2, 1, 3, 4, 1, 2, 2, 2, 1, 3, 4]) (v := [1, 2, 1, 3, 3, 1, 1, 1, 3, 1, 3, 1, 2, 1, 3, 2, 1, 3, 3, 1, 2, 2, 3, 3, 3, 1, 4, 4, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp5_37_1 : HalfPair4 (2 ^ 37 * 5 ^ 1) :=
  hp5_19_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_38_0 : HalfPair4 (2 ^ 38 * 5 ^ 0) :=
  hp5_18_0.cone_mul_four rfl rfl

private theorem hp5_12_27 : HalfPair4 (2 ^ 12 * 5 ^ 27) :=
  hp5_6_13.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_13_26 : HalfPair4 (2 ^ 13 * 5 ^ 26) :=
  hp5_6_13.cone_mul_two rfl rfl

private theorem hp5_14_25 : HalfPair4 (2 ^ 14 * 5 ^ 25) :=
  hp5_7_12.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_24 : HalfPair4 (2 ^ 15 * 5 ^ 24) :=
  hp5_7_12.cone_mul_two rfl rfl

private theorem hp5_16_23 : HalfPair4 (2 ^ 16 * 5 ^ 23) :=
  hp5_8_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_22 : HalfPair4 (2 ^ 17 * 5 ^ 22) :=
  hp5_8_11.cone_mul_two rfl rfl

private theorem hp5_18_21 : HalfPair4 (2 ^ 18 * 5 ^ 21) :=
  hp5_9_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_19_20 : HalfPair4 (2 ^ 19 * 5 ^ 20) :=
  hp5_9_10.cone_mul_two rfl rfl

private theorem hp5_20_19 : HalfPair4 (2 ^ 20 * 5 ^ 19) :=
  hp5_10_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_18 : HalfPair4 (2 ^ 21 * 5 ^ 18) :=
  hp5_10_9.cone_mul_two rfl rfl

private theorem hp5_22_17 : HalfPair4 (2 ^ 22 * 5 ^ 17) :=
  hp5_11_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_16 : HalfPair4 (2 ^ 23 * 5 ^ 16) :=
  hp5_11_8.cone_mul_two rfl rfl

private theorem hp5_24_15 : HalfPair4 (2 ^ 24 * 5 ^ 15) :=
  hp5_12_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_25_14 : HalfPair4 (2 ^ 25 * 5 ^ 14) :=
  hp5_12_7.cone_mul_two rfl rfl

private theorem hp5_26_13 : HalfPair4 (2 ^ 26 * 5 ^ 13) :=
  hp5_13_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_27_12 : HalfPair4 (2 ^ 27 * 5 ^ 12) :=
  hp5_13_6.cone_mul_two rfl rfl

private theorem hp5_28_11 : HalfPair4 (2 ^ 28 * 5 ^ 11) :=
  hp5_14_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_29_10 : HalfPair4 (2 ^ 29 * 5 ^ 10) :=
  hp5_14_5.cone_mul_two rfl rfl

private theorem hp5_30_9 : HalfPair4 (2 ^ 30 * 5 ^ 9) :=
  hp5_15_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_31_8 : HalfPair4 (2 ^ 31 * 5 ^ 8) :=
  hp5_15_4.cone_mul_two rfl rfl

private theorem hp5_32_7 : HalfPair4 (2 ^ 32 * 5 ^ 7) :=
  hp5_16_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_33_6 : HalfPair4 (2 ^ 33 * 5 ^ 6) :=
  hp5_16_3.cone_mul_two rfl rfl

private theorem hp5_34_5 : HalfPair4 (2 ^ 34 * 5 ^ 5) :=
  hp5_17_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_35_4 : HalfPair4 (2 ^ 35 * 5 ^ 4) :=
  hp5_17_2.cone_mul_two rfl rfl

private theorem hp5_36_3 : HalfPair4 (2 ^ 36 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 4, 1, 3, 1, 2, 3, 4, 1, 2, 1, 2, 2, 3, 3, 1, 3, 1, 4, 3, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1, 2, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 1, 2, 2, 3, 2, 1, 4, 3, 3, 4, 1, 3, 1, 3, 3, 2, 2, 1, 3, 3, 1, 1, 4, 2, 4, 2, 1, 3]) rfl

private theorem hp5_37_2 : HalfPair4 (2 ^ 37 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 1, 3, 2, 3, 4, 3, 1, 4, 4, 2, 1, 4, 3, 2, 1, 3, 2, 3, 1, 1, 4, 1, 3, 2, 3]) (v := [1, 3, 1, 3, 2, 2, 2, 3, 1, 3, 1, 3, 1, 3, 4, 1, 2, 1, 2, 3, 4, 1, 2, 3, 1, 1, 1, 3, 1, 1, 2, 2, 3, 1, 3, 1]) rfl

private theorem hp5_38_1 : HalfPair4 (2 ^ 38 * 5 ^ 1) :=
  hp5_19_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_39_0 : HalfPair4 (2 ^ 39 * 5 ^ 0) :=
  hp5_19_0.cone_mul_two rfl rfl

private theorem hp5_12_28 : HalfPair4 (2 ^ 12 * 5 ^ 28) :=
  hp5_5_14.cone_mul_four rfl rfl

private theorem hp5_13_27 : HalfPair4 (2 ^ 13 * 5 ^ 27) :=
  hp5_7_13.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_14_26 : HalfPair4 (2 ^ 14 * 5 ^ 26) :=
  hp5_6_13.cone_mul_four rfl rfl

private theorem hp5_15_25 : HalfPair4 (2 ^ 15 * 5 ^ 25) :=
  hp5_8_12.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_16_24 : HalfPair4 (2 ^ 16 * 5 ^ 24) :=
  hp5_7_12.cone_mul_four rfl rfl

private theorem hp5_17_23 : HalfPair4 (2 ^ 17 * 5 ^ 23) :=
  hp5_9_11.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_18_22 : HalfPair4 (2 ^ 18 * 5 ^ 22) :=
  hp5_8_11.cone_mul_four rfl rfl

private theorem hp5_19_21 : HalfPair4 (2 ^ 19 * 5 ^ 21) :=
  hp5_10_10.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_20_20 : HalfPair4 (2 ^ 20 * 5 ^ 20) :=
  hp5_9_10.cone_mul_four rfl rfl

private theorem hp5_21_19 : HalfPair4 (2 ^ 21 * 5 ^ 19) :=
  hp5_11_9.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_22_18 : HalfPair4 (2 ^ 22 * 5 ^ 18) :=
  hp5_10_9.cone_mul_four rfl rfl

private theorem hp5_23_17 : HalfPair4 (2 ^ 23 * 5 ^ 17) :=
  hp5_12_8.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_24_16 : HalfPair4 (2 ^ 24 * 5 ^ 16) :=
  hp5_11_8.cone_mul_four rfl rfl

private theorem hp5_25_15 : HalfPair4 (2 ^ 25 * 5 ^ 15) :=
  hp5_13_7.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_26_14 : HalfPair4 (2 ^ 26 * 5 ^ 14) :=
  hp5_12_7.cone_mul_four rfl rfl

private theorem hp5_27_13 : HalfPair4 (2 ^ 27 * 5 ^ 13) :=
  hp5_14_6.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_28_12 : HalfPair4 (2 ^ 28 * 5 ^ 12) :=
  hp5_13_6.cone_mul_four rfl rfl

private theorem hp5_29_11 : HalfPair4 (2 ^ 29 * 5 ^ 11) :=
  hp5_15_5.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_30_10 : HalfPair4 (2 ^ 30 * 5 ^ 10) :=
  hp5_14_5.cone_mul_four rfl rfl

private theorem hp5_31_9 : HalfPair4 (2 ^ 31 * 5 ^ 9) :=
  hp5_16_4.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_32_8 : HalfPair4 (2 ^ 32 * 5 ^ 8) :=
  hp5_15_4.cone_mul_four rfl rfl

private theorem hp5_33_7 : HalfPair4 (2 ^ 33 * 5 ^ 7) :=
  hp5_17_3.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_34_6 : HalfPair4 (2 ^ 34 * 5 ^ 6) :=
  hp5_16_3.cone_mul_four rfl rfl

private theorem hp5_35_5 : HalfPair4 (2 ^ 35 * 5 ^ 5) :=
  hp5_18_2.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_36_4 : HalfPair4 (2 ^ 36 * 5 ^ 4) :=
  hp5_17_2.cone_mul_four rfl rfl

private theorem hp5_37_3 : HalfPair4 (2 ^ 37 * 5 ^ 3) :=
  hp5_19_1.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_38_2 : HalfPair4 (2 ^ 38 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 4, 4, 3, 1, 2, 1, 4, 4, 3, 1, 3, 1, 3, 3, 2, 3, 1, 1, 2, 1, 2, 4, 2, 4, 1, 1, 2, 1]) (v := [1, 3, 1, 3, 1, 2, 1, 2, 1, 3, 1, 3, 3, 3, 4, 4, 2, 3, 3, 1, 3, 1, 3, 1, 1, 4, 2, 1, 2, 1, 1, 1, 2, 1, 1, 4]) rfl

private theorem hp5_39_1 : HalfPair4 (2 ^ 39 * 5 ^ 1) :=
  hp5_20_0.cone_mul_half_p (m := 3) (by decide) (by decide) rfl (by decide) rfl rfl

private theorem hp5_40_0 : HalfPair4 (2 ^ 40 * 5 ^ 0) :=
  hp5_19_0.cone_mul_four rfl rfl

private theorem hp5_13_28 : HalfPair4 (2 ^ 13 * 5 ^ 28) :=
  hp5_6_14.cone_mul_two rfl rfl

private theorem hp5_14_27 : HalfPair4 (2 ^ 14 * 5 ^ 27) :=
  hp5_7_13.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_15_26 : HalfPair4 (2 ^ 15 * 5 ^ 26) :=
  hp5_7_13.cone_mul_two rfl rfl

private theorem hp5_16_25 : HalfPair4 (2 ^ 16 * 5 ^ 25) :=
  hp5_8_12.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_17_24 : HalfPair4 (2 ^ 17 * 5 ^ 24) :=
  hp5_8_12.cone_mul_two rfl rfl

private theorem hp5_18_23 : HalfPair4 (2 ^ 18 * 5 ^ 23) :=
  hp5_9_11.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_19_22 : HalfPair4 (2 ^ 19 * 5 ^ 22) :=
  hp5_9_11.cone_mul_two rfl rfl

private theorem hp5_20_21 : HalfPair4 (2 ^ 20 * 5 ^ 21) :=
  hp5_10_10.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_21_20 : HalfPair4 (2 ^ 21 * 5 ^ 20) :=
  hp5_10_10.cone_mul_two rfl rfl

private theorem hp5_22_19 : HalfPair4 (2 ^ 22 * 5 ^ 19) :=
  hp5_11_9.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_23_18 : HalfPair4 (2 ^ 23 * 5 ^ 18) :=
  hp5_11_9.cone_mul_two rfl rfl

private theorem hp5_24_17 : HalfPair4 (2 ^ 24 * 5 ^ 17) :=
  hp5_12_8.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_25_16 : HalfPair4 (2 ^ 25 * 5 ^ 16) :=
  hp5_12_8.cone_mul_two rfl rfl

private theorem hp5_26_15 : HalfPair4 (2 ^ 26 * 5 ^ 15) :=
  hp5_13_7.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_27_14 : HalfPair4 (2 ^ 27 * 5 ^ 14) :=
  hp5_13_7.cone_mul_two rfl rfl

private theorem hp5_28_13 : HalfPair4 (2 ^ 28 * 5 ^ 13) :=
  hp5_14_6.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_29_12 : HalfPair4 (2 ^ 29 * 5 ^ 12) :=
  hp5_14_6.cone_mul_two rfl rfl

private theorem hp5_30_11 : HalfPair4 (2 ^ 30 * 5 ^ 11) :=
  hp5_15_5.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_31_10 : HalfPair4 (2 ^ 31 * 5 ^ 10) :=
  hp5_15_5.cone_mul_two rfl rfl

private theorem hp5_32_9 : HalfPair4 (2 ^ 32 * 5 ^ 9) :=
  hp5_16_4.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_33_8 : HalfPair4 (2 ^ 33 * 5 ^ 8) :=
  hp5_16_4.cone_mul_two rfl rfl

private theorem hp5_34_7 : HalfPair4 (2 ^ 34 * 5 ^ 7) :=
  hp5_17_3.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_35_6 : HalfPair4 (2 ^ 35 * 5 ^ 6) :=
  hp5_17_3.cone_mul_two rfl rfl

private theorem hp5_36_5 : HalfPair4 (2 ^ 36 * 5 ^ 5) :=
  hp5_18_2.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_37_4 : HalfPair4 (2 ^ 37 * 5 ^ 4) :=
  hp5_18_2.cone_mul_two rfl rfl

private theorem hp5_38_3 : HalfPair4 (2 ^ 38 * 5 ^ 3) :=
  hp5_19_1.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_39_2 : HalfPair4 (2 ^ 39 * 5 ^ 2) :=
  hp5_19_1.cone_mul_two rfl rfl

private theorem hp5_40_1 : HalfPair4 (2 ^ 40 * 5 ^ 1) :=
  hp5_20_0.cone_mul_p (by decide) (by decide) rfl rfl

private theorem hp5_41_0 : HalfPair4 (2 ^ 41 * 5 ^ 0) :=
  hp5_20_0.cone_mul_two rfl rfl

/-! ### Section 2. Finite Dyadic Shell `20 ≤ a + b < 42` and Infinite Cone Closure (`p = 5`) -/

private theorem shell5_s20 {a b : ℕ} (hab : a + b = 20) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 20 - a := by omega
  rw [hb_eq]
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 20 := by omega
  interval_cases a
  · exact hp5_6_14
  · exact hp5_7_13
  · exact hp5_8_12
  · exact hp5_9_11
  · exact hp5_10_10
  · exact hp5_11_9
  · exact hp5_12_8
  · exact hp5_13_7
  · exact hp5_14_6
  · exact hp5_15_5
  · exact hp5_16_4
  · exact hp5_17_3
  · exact hp5_18_2
  · exact hp5_19_1
  · exact hp5_20_0

private theorem shell5_s21 {a b : ℕ} (hab : a + b = 21) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 21 - a := by omega
  rw [hb_eq]
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 21 := by omega
  interval_cases a
  · exact hp5_6_15
  · exact hp5_7_14
  · exact hp5_8_13
  · exact hp5_9_12
  · exact hp5_10_11
  · exact hp5_11_10
  · exact hp5_12_9
  · exact hp5_13_8
  · exact hp5_14_7
  · exact hp5_15_6
  · exact hp5_16_5
  · exact hp5_17_4
  · exact hp5_18_3
  · exact hp5_19_2
  · exact hp5_20_1
  · exact hp5_21_0

private theorem shell5_s22 {a b : ℕ} (hab : a + b = 22) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 22 - a := by omega
  rw [hb_eq]
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 22 := by omega
  interval_cases a
  · exact hp5_6_16
  · exact hp5_7_15
  · exact hp5_8_14
  · exact hp5_9_13
  · exact hp5_10_12
  · exact hp5_11_11
  · exact hp5_12_10
  · exact hp5_13_9
  · exact hp5_14_8
  · exact hp5_15_7
  · exact hp5_16_6
  · exact hp5_17_5
  · exact hp5_18_4
  · exact hp5_19_3
  · exact hp5_20_2
  · exact hp5_21_1
  · exact hp5_22_0

private theorem shell5_s23 {a b : ℕ} (hab : a + b = 23) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 23 - a := by omega
  rw [hb_eq]
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 23 := by omega
  interval_cases a
  · exact hp5_7_16
  · exact hp5_8_15
  · exact hp5_9_14
  · exact hp5_10_13
  · exact hp5_11_12
  · exact hp5_12_11
  · exact hp5_13_10
  · exact hp5_14_9
  · exact hp5_15_8
  · exact hp5_16_7
  · exact hp5_17_6
  · exact hp5_18_5
  · exact hp5_19_4
  · exact hp5_20_3
  · exact hp5_21_2
  · exact hp5_22_1
  · exact hp5_23_0

private theorem shell5_s24 {a b : ℕ} (hab : a + b = 24) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 24 - a := by omega
  rw [hb_eq]
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 24 := by omega
  interval_cases a
  · exact hp5_7_17
  · exact hp5_8_16
  · exact hp5_9_15
  · exact hp5_10_14
  · exact hp5_11_13
  · exact hp5_12_12
  · exact hp5_13_11
  · exact hp5_14_10
  · exact hp5_15_9
  · exact hp5_16_8
  · exact hp5_17_7
  · exact hp5_18_6
  · exact hp5_19_5
  · exact hp5_20_4
  · exact hp5_21_3
  · exact hp5_22_2
  · exact hp5_23_1
  · exact hp5_24_0

private theorem shell5_s25 {a b : ℕ} (hab : a + b = 25) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 25 - a := by omega
  rw [hb_eq]
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 25 := by omega
  interval_cases a
  · exact hp5_7_18
  · exact hp5_8_17
  · exact hp5_9_16
  · exact hp5_10_15
  · exact hp5_11_14
  · exact hp5_12_13
  · exact hp5_13_12
  · exact hp5_14_11
  · exact hp5_15_10
  · exact hp5_16_9
  · exact hp5_17_8
  · exact hp5_18_7
  · exact hp5_19_6
  · exact hp5_20_5
  · exact hp5_21_4
  · exact hp5_22_3
  · exact hp5_23_2
  · exact hp5_24_1
  · exact hp5_25_0

private theorem shell5_s26 {a b : ℕ} (hab : a + b = 26) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 26 - a := by omega
  rw [hb_eq]
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 26 := by omega
  interval_cases a
  · exact hp5_8_18
  · exact hp5_9_17
  · exact hp5_10_16
  · exact hp5_11_15
  · exact hp5_12_14
  · exact hp5_13_13
  · exact hp5_14_12
  · exact hp5_15_11
  · exact hp5_16_10
  · exact hp5_17_9
  · exact hp5_18_8
  · exact hp5_19_7
  · exact hp5_20_6
  · exact hp5_21_5
  · exact hp5_22_4
  · exact hp5_23_3
  · exact hp5_24_2
  · exact hp5_25_1
  · exact hp5_26_0

private theorem shell5_s27 {a b : ℕ} (hab : a + b = 27) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 27 - a := by omega
  rw [hb_eq]
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 27 := by omega
  interval_cases a
  · exact hp5_8_19
  · exact hp5_9_18
  · exact hp5_10_17
  · exact hp5_11_16
  · exact hp5_12_15
  · exact hp5_13_14
  · exact hp5_14_13
  · exact hp5_15_12
  · exact hp5_16_11
  · exact hp5_17_10
  · exact hp5_18_9
  · exact hp5_19_8
  · exact hp5_20_7
  · exact hp5_21_6
  · exact hp5_22_5
  · exact hp5_23_4
  · exact hp5_24_3
  · exact hp5_25_2
  · exact hp5_26_1
  · exact hp5_27_0

private theorem shell5_s28 {a b : ℕ} (hab : a + b = 28) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 28 - a := by omega
  rw [hb_eq]
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 28 := by omega
  interval_cases a
  · exact hp5_8_20
  · exact hp5_9_19
  · exact hp5_10_18
  · exact hp5_11_17
  · exact hp5_12_16
  · exact hp5_13_15
  · exact hp5_14_14
  · exact hp5_15_13
  · exact hp5_16_12
  · exact hp5_17_11
  · exact hp5_18_10
  · exact hp5_19_9
  · exact hp5_20_8
  · exact hp5_21_7
  · exact hp5_22_6
  · exact hp5_23_5
  · exact hp5_24_4
  · exact hp5_25_3
  · exact hp5_26_2
  · exact hp5_27_1
  · exact hp5_28_0

private theorem shell5_s29 {a b : ℕ} (hab : a + b = 29) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 29 - a := by omega
  rw [hb_eq]
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 29 := by omega
  interval_cases a
  · exact hp5_9_20
  · exact hp5_10_19
  · exact hp5_11_18
  · exact hp5_12_17
  · exact hp5_13_16
  · exact hp5_14_15
  · exact hp5_15_14
  · exact hp5_16_13
  · exact hp5_17_12
  · exact hp5_18_11
  · exact hp5_19_10
  · exact hp5_20_9
  · exact hp5_21_8
  · exact hp5_22_7
  · exact hp5_23_6
  · exact hp5_24_5
  · exact hp5_25_4
  · exact hp5_26_3
  · exact hp5_27_2
  · exact hp5_28_1
  · exact hp5_29_0

private theorem shell5_s30 {a b : ℕ} (hab : a + b = 30) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 30 - a := by omega
  rw [hb_eq]
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 30 := by omega
  interval_cases a
  · exact hp5_9_21
  · exact hp5_10_20
  · exact hp5_11_19
  · exact hp5_12_18
  · exact hp5_13_17
  · exact hp5_14_16
  · exact hp5_15_15
  · exact hp5_16_14
  · exact hp5_17_13
  · exact hp5_18_12
  · exact hp5_19_11
  · exact hp5_20_10
  · exact hp5_21_9
  · exact hp5_22_8
  · exact hp5_23_7
  · exact hp5_24_6
  · exact hp5_25_5
  · exact hp5_26_4
  · exact hp5_27_3
  · exact hp5_28_2
  · exact hp5_29_1
  · exact hp5_30_0

private theorem shell5_s31 {a b : ℕ} (hab : a + b = 31) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 31 - a := by omega
  rw [hb_eq]
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 31 := by omega
  interval_cases a
  · exact hp5_9_22
  · exact hp5_10_21
  · exact hp5_11_20
  · exact hp5_12_19
  · exact hp5_13_18
  · exact hp5_14_17
  · exact hp5_15_16
  · exact hp5_16_15
  · exact hp5_17_14
  · exact hp5_18_13
  · exact hp5_19_12
  · exact hp5_20_11
  · exact hp5_21_10
  · exact hp5_22_9
  · exact hp5_23_8
  · exact hp5_24_7
  · exact hp5_25_6
  · exact hp5_26_5
  · exact hp5_27_4
  · exact hp5_28_3
  · exact hp5_29_2
  · exact hp5_30_1
  · exact hp5_31_0

private theorem shell5_s32 {a b : ℕ} (hab : a + b = 32) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 32 - a := by omega
  rw [hb_eq]
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 32 := by omega
  interval_cases a
  · exact hp5_10_22
  · exact hp5_11_21
  · exact hp5_12_20
  · exact hp5_13_19
  · exact hp5_14_18
  · exact hp5_15_17
  · exact hp5_16_16
  · exact hp5_17_15
  · exact hp5_18_14
  · exact hp5_19_13
  · exact hp5_20_12
  · exact hp5_21_11
  · exact hp5_22_10
  · exact hp5_23_9
  · exact hp5_24_8
  · exact hp5_25_7
  · exact hp5_26_6
  · exact hp5_27_5
  · exact hp5_28_4
  · exact hp5_29_3
  · exact hp5_30_2
  · exact hp5_31_1
  · exact hp5_32_0

private theorem shell5_s33 {a b : ℕ} (hab : a + b = 33) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 33 - a := by omega
  rw [hb_eq]
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 33 := by omega
  interval_cases a
  · exact hp5_10_23
  · exact hp5_11_22
  · exact hp5_12_21
  · exact hp5_13_20
  · exact hp5_14_19
  · exact hp5_15_18
  · exact hp5_16_17
  · exact hp5_17_16
  · exact hp5_18_15
  · exact hp5_19_14
  · exact hp5_20_13
  · exact hp5_21_12
  · exact hp5_22_11
  · exact hp5_23_10
  · exact hp5_24_9
  · exact hp5_25_8
  · exact hp5_26_7
  · exact hp5_27_6
  · exact hp5_28_5
  · exact hp5_29_4
  · exact hp5_30_3
  · exact hp5_31_2
  · exact hp5_32_1
  · exact hp5_33_0

private theorem shell5_s34 {a b : ℕ} (hab : a + b = 34) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 34 - a := by omega
  rw [hb_eq]
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 34 := by omega
  interval_cases a
  · exact hp5_10_24
  · exact hp5_11_23
  · exact hp5_12_22
  · exact hp5_13_21
  · exact hp5_14_20
  · exact hp5_15_19
  · exact hp5_16_18
  · exact hp5_17_17
  · exact hp5_18_16
  · exact hp5_19_15
  · exact hp5_20_14
  · exact hp5_21_13
  · exact hp5_22_12
  · exact hp5_23_11
  · exact hp5_24_10
  · exact hp5_25_9
  · exact hp5_26_8
  · exact hp5_27_7
  · exact hp5_28_6
  · exact hp5_29_5
  · exact hp5_30_4
  · exact hp5_31_3
  · exact hp5_32_2
  · exact hp5_33_1
  · exact hp5_34_0

private theorem shell5_s35 {a b : ℕ} (hab : a + b = 35) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 35 - a := by omega
  rw [hb_eq]
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 35 := by omega
  interval_cases a
  · exact hp5_11_24
  · exact hp5_12_23
  · exact hp5_13_22
  · exact hp5_14_21
  · exact hp5_15_20
  · exact hp5_16_19
  · exact hp5_17_18
  · exact hp5_18_17
  · exact hp5_19_16
  · exact hp5_20_15
  · exact hp5_21_14
  · exact hp5_22_13
  · exact hp5_23_12
  · exact hp5_24_11
  · exact hp5_25_10
  · exact hp5_26_9
  · exact hp5_27_8
  · exact hp5_28_7
  · exact hp5_29_6
  · exact hp5_30_5
  · exact hp5_31_4
  · exact hp5_32_3
  · exact hp5_33_2
  · exact hp5_34_1
  · exact hp5_35_0

private theorem shell5_s36 {a b : ℕ} (hab : a + b = 36) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 36 - a := by omega
  rw [hb_eq]
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 36 := by omega
  interval_cases a
  · exact hp5_11_25
  · exact hp5_12_24
  · exact hp5_13_23
  · exact hp5_14_22
  · exact hp5_15_21
  · exact hp5_16_20
  · exact hp5_17_19
  · exact hp5_18_18
  · exact hp5_19_17
  · exact hp5_20_16
  · exact hp5_21_15
  · exact hp5_22_14
  · exact hp5_23_13
  · exact hp5_24_12
  · exact hp5_25_11
  · exact hp5_26_10
  · exact hp5_27_9
  · exact hp5_28_8
  · exact hp5_29_7
  · exact hp5_30_6
  · exact hp5_31_5
  · exact hp5_32_4
  · exact hp5_33_3
  · exact hp5_34_2
  · exact hp5_35_1
  · exact hp5_36_0

private theorem shell5_s37 {a b : ℕ} (hab : a + b = 37) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 37 - a := by omega
  rw [hb_eq]
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 37 := by omega
  interval_cases a
  · exact hp5_11_26
  · exact hp5_12_25
  · exact hp5_13_24
  · exact hp5_14_23
  · exact hp5_15_22
  · exact hp5_16_21
  · exact hp5_17_20
  · exact hp5_18_19
  · exact hp5_19_18
  · exact hp5_20_17
  · exact hp5_21_16
  · exact hp5_22_15
  · exact hp5_23_14
  · exact hp5_24_13
  · exact hp5_25_12
  · exact hp5_26_11
  · exact hp5_27_10
  · exact hp5_28_9
  · exact hp5_29_8
  · exact hp5_30_7
  · exact hp5_31_6
  · exact hp5_32_5
  · exact hp5_33_4
  · exact hp5_34_3
  · exact hp5_35_2
  · exact hp5_36_1
  · exact hp5_37_0

private theorem shell5_s38 {a b : ℕ} (hab : a + b = 38) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 38 - a := by omega
  rw [hb_eq]
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 38 := by omega
  interval_cases a
  · exact hp5_12_26
  · exact hp5_13_25
  · exact hp5_14_24
  · exact hp5_15_23
  · exact hp5_16_22
  · exact hp5_17_21
  · exact hp5_18_20
  · exact hp5_19_19
  · exact hp5_20_18
  · exact hp5_21_17
  · exact hp5_22_16
  · exact hp5_23_15
  · exact hp5_24_14
  · exact hp5_25_13
  · exact hp5_26_12
  · exact hp5_27_11
  · exact hp5_28_10
  · exact hp5_29_9
  · exact hp5_30_8
  · exact hp5_31_7
  · exact hp5_32_6
  · exact hp5_33_5
  · exact hp5_34_4
  · exact hp5_35_3
  · exact hp5_36_2
  · exact hp5_37_1
  · exact hp5_38_0

private theorem shell5_s39 {a b : ℕ} (hab : a + b = 39) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 39 - a := by omega
  rw [hb_eq]
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 39 := by omega
  interval_cases a
  · exact hp5_12_27
  · exact hp5_13_26
  · exact hp5_14_25
  · exact hp5_15_24
  · exact hp5_16_23
  · exact hp5_17_22
  · exact hp5_18_21
  · exact hp5_19_20
  · exact hp5_20_19
  · exact hp5_21_18
  · exact hp5_22_17
  · exact hp5_23_16
  · exact hp5_24_15
  · exact hp5_25_14
  · exact hp5_26_13
  · exact hp5_27_12
  · exact hp5_28_11
  · exact hp5_29_10
  · exact hp5_30_9
  · exact hp5_31_8
  · exact hp5_32_7
  · exact hp5_33_6
  · exact hp5_34_5
  · exact hp5_35_4
  · exact hp5_36_3
  · exact hp5_37_2
  · exact hp5_38_1
  · exact hp5_39_0

private theorem shell5_s40 {a b : ℕ} (hab : a + b = 40) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 40 - a := by omega
  rw [hb_eq]
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 40 := by omega
  interval_cases a
  · exact hp5_12_28
  · exact hp5_13_27
  · exact hp5_14_26
  · exact hp5_15_25
  · exact hp5_16_24
  · exact hp5_17_23
  · exact hp5_18_22
  · exact hp5_19_21
  · exact hp5_20_20
  · exact hp5_21_19
  · exact hp5_22_18
  · exact hp5_23_17
  · exact hp5_24_16
  · exact hp5_25_15
  · exact hp5_26_14
  · exact hp5_27_13
  · exact hp5_28_12
  · exact hp5_29_11
  · exact hp5_30_10
  · exact hp5_31_9
  · exact hp5_32_8
  · exact hp5_33_7
  · exact hp5_34_6
  · exact hp5_35_5
  · exact hp5_36_4
  · exact hp5_37_3
  · exact hp5_38_2
  · exact hp5_39_1
  · exact hp5_40_0

private theorem shell5_s41 {a b : ℕ} (hab : a + b = 41) (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  have hb_eq : b = 41 - a := by omega
  rw [hb_eq]
  have hlo : 13 ≤ a := by omega
  have hhi : a ≤ 41 := by omega
  interval_cases a
  · exact hp5_13_28
  · exact hp5_14_27
  · exact hp5_15_26
  · exact hp5_16_25
  · exact hp5_17_24
  · exact hp5_18_23
  · exact hp5_19_22
  · exact hp5_20_21
  · exact hp5_21_20
  · exact hp5_22_19
  · exact hp5_23_18
  · exact hp5_24_17
  · exact hp5_25_16
  · exact hp5_26_15
  · exact hp5_27_14
  · exact hp5_28_13
  · exact hp5_29_12
  · exact hp5_30_11
  · exact hp5_31_10
  · exact hp5_32_9
  · exact hp5_33_8
  · exact hp5_34_7
  · exact hp5_35_6
  · exact hp5_36_5
  · exact hp5_37_4
  · exact hp5_38_3
  · exact hp5_39_2
  · exact hp5_40_1
  · exact hp5_41_0

theorem halfPair4_cone5_ge20 {a b : ℕ}
    (ha2 : 2 ≤ a) (hcone : b ≤ 2 * a + 4) (hs : 20 ≤ a + b) :
    HalfPair4 (2 ^ a * 5 ^ b) := by
  refine coneHalfPair4_of_shell (p := 5) (m := 3) (by decide) (by decide) (by decide) (by decide) rfl
    (fun x y hx2 hxy hlo hhi => ?_) a b ha2 hcone hs
  set s : ℕ := x + y with hs_def
  interval_cases s
  · exact shell5_s20 hs_def.symm hx2 hxy
  · exact shell5_s21 hs_def.symm hx2 hxy
  · exact shell5_s22 hs_def.symm hx2 hxy
  · exact shell5_s23 hs_def.symm hx2 hxy
  · exact shell5_s24 hs_def.symm hx2 hxy
  · exact shell5_s25 hs_def.symm hx2 hxy
  · exact shell5_s26 hs_def.symm hx2 hxy
  · exact shell5_s27 hs_def.symm hx2 hxy
  · exact shell5_s28 hs_def.symm hx2 hxy
  · exact shell5_s29 hs_def.symm hx2 hxy
  · exact shell5_s30 hs_def.symm hx2 hxy
  · exact shell5_s31 hs_def.symm hx2 hxy
  · exact shell5_s32 hs_def.symm hx2 hxy
  · exact shell5_s33 hs_def.symm hx2 hxy
  · exact shell5_s34 hs_def.symm hx2 hxy
  · exact shell5_s35 hs_def.symm hx2 hxy
  · exact shell5_s36 hs_def.symm hx2 hxy
  · exact shell5_s37 hs_def.symm hx2 hxy
  · exact shell5_s38 hs_def.symm hx2 hxy
  · exact shell5_s39 hs_def.symm hx2 hxy
  · exact shell5_s40 hs_def.symm hx2 hxy
  · exact shell5_s41 hs_def.symm hx2 hxy

/-! ### Section 3. Low-Sum Single-Word Certificates (`a + b < 20`) and Full Cone Theorem (`p = 5`) -/

private theorem sg5_1_1 : ZarembaBounded (2 ^ 1 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 3]) rfl

private theorem sg5_1_2 : ZarembaBounded (2 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 1, 1, 1, 2, 2]) rfl

private theorem sg5_2_1 : ZarembaBounded (2 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 4, 2]) rfl

private theorem sg5_1_3 : ZarembaBounded (2 ^ 1 * 5 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 2, 1, 1, 2, 4]) rfl

private theorem sg5_2_2 : ZarembaBounded (2 ^ 2 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 1, 2, 2, 1, 2]) rfl

private theorem sg5_1_4 : ZarembaBounded (2 ^ 1 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 1, 1, 2, 1, 1, 2, 3]) rfl

private theorem sg5_2_3 : ZarembaBounded (2 ^ 2 * 5 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 2, 2, 1, 2, 2]) rfl

private theorem sg5_3_2 : ZarembaBounded (2 ^ 3 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 1, 3, 2, 2, 2]) rfl

private theorem sg5_1_5 : ZarembaBounded (2 ^ 1 * 5 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 3, 3, 4, 1, 1, 2]) rfl

private theorem sg5_2_4 : ZarembaBounded (2 ^ 2 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 4, 1, 2, 1, 2]) rfl

private theorem sg5_3_3 : ZarembaBounded (2 ^ 3 * 5 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 1, 4, 3]) rfl

private theorem sg5_4_2 : ZarembaBounded (2 ^ 4 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 1, 2, 1, 4, 1, 1, 2]) rfl

private theorem sg5_5_1 : ZarembaBounded (2 ^ 5 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 1, 2, 1, 1, 2, 2]) rfl

private theorem sg5_1_6 : ZarembaBounded (2 ^ 1 * 5 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 2, 2, 2, 4, 2, 1, 4]) rfl

private theorem sg5_2_5 : ZarembaBounded (2 ^ 2 * 5 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 2, 1, 3, 2, 3, 2]) rfl

private theorem sg5_3_4 : ZarembaBounded (2 ^ 3 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 3, 1, 1, 4, 2, 3]) rfl

private theorem sg5_4_3 : ZarembaBounded (2 ^ 4 * 5 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 2, 2, 3, 2, 2]) rfl

private theorem sg5_5_2 : ZarembaBounded (2 ^ 5 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 3, 2, 1, 2]) rfl

private theorem sg5_6_1 : ZarembaBounded (2 ^ 6 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 2, 3, 1, 2, 1, 2]) rfl

private theorem sg5_3_5 : ZarembaBounded (2 ^ 3 * 5 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 2, 1, 1, 1, 2, 1, 3, 1, 4]) rfl

private theorem sg5_4_4 : ZarembaBounded (2 ^ 4 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 1, 3, 1, 1, 2, 1, 4, 2]) rfl

private theorem sg5_7_1 : ZarembaBounded (2 ^ 7 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 2, 1, 4, 1, 3, 2]) rfl

private theorem sg5_2_7 : ZarembaBounded (2 ^ 2 * 5 ^ 7) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 3, 3, 1, 1, 1, 2, 1, 2, 3, 3]) rfl

private theorem sg5_3_6 : ZarembaBounded (2 ^ 3 * 5 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 3, 2, 2, 3, 3, 2, 1, 1, 3]) rfl

private theorem sg5_4_5 : ZarembaBounded (2 ^ 4 * 5 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 2, 4, 2, 3, 2, 1, 3, 2]) rfl

private theorem sg5_5_4 : ZarembaBounded (2 ^ 5 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 4, 1, 2, 4, 3, 1, 2]) rfl

private theorem sg5_8_1 : ZarembaBounded (2 ^ 8 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 1, 1, 1, 2, 2, 2]) rfl

private theorem sg5_5_5 : ZarembaBounded (2 ^ 5 * 5 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 3, 1, 1, 2, 2, 3, 1, 1, 4, 2]) rfl

private theorem sg5_6_4 : ZarembaBounded (2 ^ 6 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 2, 1, 3, 1, 4, 1, 1, 1, 4]) rfl

private theorem sg5_3_8 : ZarembaBounded (2 ^ 3 * 5 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 3, 1, 1, 2, 1, 4, 1, 1, 1, 2, 1, 1, 4, 1, 2]) rfl

private theorem sg5_7_4 : ZarembaBounded (2 ^ 7 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 4]) rfl

private theorem sg5_4_8 : ZarembaBounded (2 ^ 4 * 5 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 1, 3, 1, 1, 1, 4, 1, 3, 2, 3, 3, 1, 2]) rfl

private theorem sg5_5_7 : ZarembaBounded (2 ^ 5 * 5 ^ 7) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 1, 4, 2, 4]) rfl

private theorem sg5_6_6 : ZarembaBounded (2 ^ 6 * 5 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 3, 4, 1, 2, 2, 1, 1, 3, 1, 4, 2, 2]) rfl

private theorem sg5_9_3 : ZarembaBounded (2 ^ 9 * 5 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 1, 1, 1, 3, 1, 2, 1, 3, 2, 2]) rfl

private theorem sg5_6_7 : ZarembaBounded (2 ^ 6 * 5 ^ 7) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 4, 2, 1, 1, 2, 2, 2, 3, 1, 2]) rfl

private theorem sg5_9_4 : ZarembaBounded (2 ^ 9 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2]) rfl

private theorem sg5_10_3 : ZarembaBounded (2 ^ 10 * 5 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 4, 3, 1, 1, 1, 4, 2, 3]) rfl

private theorem sg5_4_10 : ZarembaBounded (2 ^ 4 * 5 ^ 10) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2, 2, 3, 2]) rfl

private theorem sg5_8_6 : ZarembaBounded (2 ^ 8 * 5 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 3, 2, 3, 1, 1, 2, 4, 1, 2, 2, 1, 1, 1, 2]) rfl

private theorem sg5_12_2 : ZarembaBounded (2 ^ 12 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 3, 1, 3, 2, 3, 2, 1, 1, 3, 3]) rfl

private theorem sg5_13_1 : ZarembaBounded (2 ^ 13 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 2, 4, 1, 2, 3, 1, 2, 3]) rfl

private theorem sg5_6_9 : ZarembaBounded (2 ^ 6 * 5 ^ 9) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 3, 2, 1, 1, 1, 1, 1, 3]) rfl

private theorem sg5_9_6 : ZarembaBounded (2 ^ 9 * 5 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 4, 2, 2, 1, 2]) rfl

private theorem sg5_14_1 : ZarembaBounded (2 ^ 14 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 3, 4, 2, 3, 1, 1, 1, 2, 2]) rfl

private theorem sg5_7_9 : ZarembaBounded (2 ^ 7 * 5 ^ 9) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 3, 3, 4, 1, 1, 1, 2, 1, 2, 2, 4, 2, 1, 2]) rfl

private theorem sg5_12_4 : ZarembaBounded (2 ^ 12 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 3, 1, 3, 1, 1, 1, 3, 1, 1, 3, 1, 1, 1, 1, 3]) rfl

private theorem sg5_15_1 : ZarembaBounded (2 ^ 15 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 2, 3, 1, 1, 1, 1, 3, 1, 3, 4]) rfl

private theorem sg5_16_1 : ZarembaBounded (2 ^ 16 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 3, 4, 1, 1, 2, 1, 1, 3, 1, 3, 3]) rfl

private theorem sg5_17_1 : ZarembaBounded (2 ^ 17 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 1, 3, 2, 1, 1, 2, 3, 2]) rfl

private theorem sg5_18_1 : ZarembaBounded (2 ^ 18 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 2, 4, 2, 1, 1, 2, 1, 3, 2, 1, 4]) rfl

private theorem small5_s2 {a b : ℕ} (hab : a + b = 2) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 2 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 1 := by omega
  interval_cases a
  · exact sg5_1_1

private theorem small5_s3 {a b : ℕ} (hab : a + b = 3) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 3 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 2 := by omega
  interval_cases a
  · exact sg5_1_2
  · exact sg5_2_1

private theorem small5_s4 {a b : ℕ} (hab : a + b = 4) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 4 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 3 := by omega
  interval_cases a
  · exact sg5_1_3
  · exact sg5_2_2
  · exact hp5_3_1.zarembaBounded

private theorem small5_s5 {a b : ℕ} (hab : a + b = 5) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 5 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 4 := by omega
  interval_cases a
  · exact sg5_1_4
  · exact sg5_2_3
  · exact sg5_3_2
  · exact hp5_4_1.zarembaBounded

private theorem small5_s6 {a b : ℕ} (hab : a + b = 6) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 6 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 5 := by omega
  interval_cases a
  · exact sg5_1_5
  · exact sg5_2_4
  · exact sg5_3_3
  · exact sg5_4_2
  · exact sg5_5_1

private theorem small5_s7 {a b : ℕ} (hab : a + b = 7) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 7 - a := by omega
  rw [hb_eq]
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 6 := by omega
  interval_cases a
  · exact sg5_1_6
  · exact sg5_2_5
  · exact sg5_3_4
  · exact sg5_4_3
  · exact sg5_5_2
  · exact sg5_6_1

private theorem small5_s8 {a b : ℕ} (hab : a + b = 8) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 8 - a := by omega
  rw [hb_eq]
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 7 := by omega
  interval_cases a
  · exact hp5_2_6.zarembaBounded
  · exact sg5_3_5
  · exact sg5_4_4
  · exact hp5_5_3.zarembaBounded
  · exact hp5_6_2.zarembaBounded
  · exact sg5_7_1

private theorem small5_s9 {a b : ℕ} (hab : a + b = 9) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 9 - a := by omega
  rw [hb_eq]
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 8 := by omega
  interval_cases a
  · exact sg5_2_7
  · exact sg5_3_6
  · exact sg5_4_5
  · exact sg5_5_4
  · exact hp5_6_3.zarembaBounded
  · exact hp5_7_2.zarembaBounded
  · exact sg5_8_1

private theorem small5_s10 {a b : ℕ} (hab : a + b = 10) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 10 - a := by omega
  rw [hb_eq]
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 9 := by omega
  interval_cases a
  · exact hp5_2_8.zarembaBounded
  · exact hp5_3_7.zarembaBounded
  · exact hp5_4_6.zarembaBounded
  · exact sg5_5_5
  · exact sg5_6_4
  · exact hp5_7_3.zarembaBounded
  · exact hp5_8_2.zarembaBounded
  · exact hp5_9_1.zarembaBounded

private theorem small5_s11 {a b : ℕ} (hab : a + b = 11) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 11 - a := by omega
  rw [hb_eq]
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 10 := by omega
  interval_cases a
  · exact sg5_3_8
  · exact hp5_4_7.zarembaBounded
  · exact hp5_5_6.zarembaBounded
  · exact hp5_6_5.zarembaBounded
  · exact sg5_7_4
  · exact hp5_8_3.zarembaBounded
  · exact hp5_9_2.zarembaBounded
  · exact hp5_10_1.zarembaBounded

private theorem small5_s12 {a b : ℕ} (hab : a + b = 12) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 12 - a := by omega
  rw [hb_eq]
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 11 := by omega
  interval_cases a
  · exact hp5_3_9.zarembaBounded
  · exact sg5_4_8
  · exact sg5_5_7
  · exact sg5_6_6
  · exact hp5_7_5.zarembaBounded
  · exact hp5_8_4.zarembaBounded
  · exact sg5_9_3
  · exact hp5_10_2.zarembaBounded
  · exact hp5_11_1.zarembaBounded

private theorem small5_s13 {a b : ℕ} (hab : a + b = 13) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 13 - a := by omega
  rw [hb_eq]
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 12 := by omega
  interval_cases a
  · exact hp5_3_10.zarembaBounded
  · exact hp5_4_9.zarembaBounded
  · exact hp5_5_8.zarembaBounded
  · exact sg5_6_7
  · exact hp5_7_6.zarembaBounded
  · exact hp5_8_5.zarembaBounded
  · exact sg5_9_4
  · exact sg5_10_3
  · exact hp5_11_2.zarembaBounded
  · exact hp5_12_1.zarembaBounded

private theorem small5_s14 {a b : ℕ} (hab : a + b = 14) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 14 - a := by omega
  rw [hb_eq]
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 13 := by omega
  interval_cases a
  · exact sg5_4_10
  · exact hp5_5_9.zarembaBounded
  · exact hp5_6_8.zarembaBounded
  · exact hp5_7_7.zarembaBounded
  · exact sg5_8_6
  · exact hp5_9_5.zarembaBounded
  · exact hp5_10_4.zarembaBounded
  · exact hp5_11_3.zarembaBounded
  · exact sg5_12_2
  · exact sg5_13_1

private theorem small5_s15 {a b : ℕ} (hab : a + b = 15) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 15 - a := by omega
  rw [hb_eq]
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 14 := by omega
  interval_cases a
  · exact hp5_4_11.zarembaBounded
  · exact hp5_5_10.zarembaBounded
  · exact sg5_6_9
  · exact hp5_7_8.zarembaBounded
  · exact hp5_8_7.zarembaBounded
  · exact sg5_9_6
  · exact hp5_10_5.zarembaBounded
  · exact hp5_11_4.zarembaBounded
  · exact hp5_12_3.zarembaBounded
  · exact hp5_13_2.zarembaBounded
  · exact sg5_14_1

private theorem small5_s16 {a b : ℕ} (hab : a + b = 16) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 16 - a := by omega
  rw [hb_eq]
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 15 := by omega
  interval_cases a
  · exact hp5_4_12.zarembaBounded
  · exact hp5_5_11.zarembaBounded
  · exact hp5_6_10.zarembaBounded
  · exact sg5_7_9
  · exact hp5_8_8.zarembaBounded
  · exact hp5_9_7.zarembaBounded
  · exact hp5_10_6.zarembaBounded
  · exact hp5_11_5.zarembaBounded
  · exact sg5_12_4
  · exact hp5_13_3.zarembaBounded
  · exact hp5_14_2.zarembaBounded
  · exact sg5_15_1

private theorem small5_s17 {a b : ℕ} (hab : a + b = 17) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 17 - a := by omega
  rw [hb_eq]
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 16 := by omega
  interval_cases a
  · exact hp5_5_12.zarembaBounded
  · exact hp5_6_11.zarembaBounded
  · exact hp5_7_10.zarembaBounded
  · exact hp5_8_9.zarembaBounded
  · exact hp5_9_8.zarembaBounded
  · exact hp5_10_7.zarembaBounded
  · exact hp5_11_6.zarembaBounded
  · exact hp5_12_5.zarembaBounded
  · exact hp5_13_4.zarembaBounded
  · exact hp5_14_3.zarembaBounded
  · exact hp5_15_2.zarembaBounded
  · exact sg5_16_1

private theorem small5_s18 {a b : ℕ} (hab : a + b = 18) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 18 - a := by omega
  rw [hb_eq]
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 17 := by omega
  interval_cases a
  · exact hp5_5_13.zarembaBounded
  · exact hp5_6_12.zarembaBounded
  · exact hp5_7_11.zarembaBounded
  · exact hp5_8_10.zarembaBounded
  · exact hp5_9_9.zarembaBounded
  · exact hp5_10_8.zarembaBounded
  · exact hp5_11_7.zarembaBounded
  · exact hp5_12_6.zarembaBounded
  · exact hp5_13_5.zarembaBounded
  · exact hp5_14_4.zarembaBounded
  · exact hp5_15_3.zarembaBounded
  · exact hp5_16_2.zarembaBounded
  · exact sg5_17_1

private theorem small5_s19 {a b : ℕ} (hab : a + b = 19) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ b) 4 := by
  have hb_eq : b = 19 - a := by omega
  rw [hb_eq]
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 18 := by omega
  interval_cases a
  · exact hp5_5_14.zarembaBounded
  · exact hp5_6_13.zarembaBounded
  · exact hp5_7_12.zarembaBounded
  · exact hp5_8_11.zarembaBounded
  · exact hp5_9_10.zarembaBounded
  · exact hp5_10_9.zarembaBounded
  · exact hp5_11_8.zarembaBounded
  · exact hp5_12_7.zarembaBounded
  · exact hp5_13_6.zarembaBounded
  · exact hp5_14_5.zarembaBounded
  · exact hp5_15_4.zarembaBounded
  · exact hp5_16_3.zarembaBounded
  · exact hp5_17_2.zarembaBounded
  · exact sg5_18_1

/-- **Unconditional Two-Parameter Cone `4`-Zaremba Theorem for `2^a · 5^c`**: for all `a, c : ℕ`
with `1 ≤ a + c` and `c ≤ 2 * a + 4`, `ZarembaBounded (2 ^ a * 5 ^ c) 4` holds with zero
exceptions (improving Shulga *Bull. London Math. Soc.* 2024, Theorem 1.2 from radical bound `9`
to Hensley's bound `4` across the cone `c ≤ 2 a + 4`). -/
theorem zarembaBounded_two_pow_mul_five_pow_four_cone {a c : ℕ}
    (hac : 1 ≤ a + c) (hcone : c ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 5 ^ c) 4 := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using zarembaBounded_five_pow_four (by omega)
  · by_cases hc0 : c = 0
    · subst hc0; simpa using zarembaBounded_two_pow_four (by omega)
    · by_cases ha1_eq : a = 1
      · have hs_le : a + c ≤ 7 := by omega
        have hs_ge : 2 ≤ a + c := by omega
        set s : ℕ := a + c with hs_def
        interval_cases s
        · exact small5_s2 hs_def.symm (by omega) (by omega) hcone
        · exact small5_s3 hs_def.symm (by omega) (by omega) hcone
        · exact small5_s4 hs_def.symm (by omega) (by omega) hcone
        · exact small5_s5 hs_def.symm (by omega) (by omega) hcone
        · exact small5_s6 hs_def.symm (by omega) (by omega) hcone
        · exact small5_s7 hs_def.symm (by omega) (by omega) hcone
      · have ha2 : 2 ≤ a := by omega
        by_cases hs20 : 20 ≤ a + c
        · exact (halfPair4_cone5_ge20 ha2 hcone hs20).zarembaBounded
        · have hs_ge : 3 ≤ a + c := by omega
          set s : ℕ := a + c with hs_def
          interval_cases s
          · exact small5_s3 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s4 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s5 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s6 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s7 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s8 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s9 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s10 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s11 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s12 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s13 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s14 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s15 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s16 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s17 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s18 hs_def.symm (by omega) (by omega) hcone
          · exact small5_s19 hs_def.symm (by omega) (by omega) hcone

end TruthMines.Results.ZarembaFourPowers
