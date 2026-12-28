module

public import TruthMines.Results.ZarembaFourPowers.CertificatesConeThree
public import TruthMines.Results.ZarembaFourPowers.CertificatesConeFive


set_option autoImplicit false

/-!
# Kernel-Verified Three-Parameter `5`-Smooth Cone Certificates (`2^a · 3^b · 5^c`)

This module provides the finite dyadic shell (`20 ≤ a + b + c < 42`) `HalfPair4` certificates
and low-sum (`a + b + c < 20`) canonical word certificates proving
`ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4` across the three-parameter `5`-smooth cone
`1 ≤ a + b + c`, `b + c ≤ 2 * a + 4`, `b &&& c = 0` outside the three classical Hensley
counterexamples `{6, 54, 150}` (OEIS A195901).
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-! ### Section 1. `HalfPair4` Seeds and Derivations up to `a + b + c = 41` -/

private theorem hp235_3_0_1 : HalfPair4 (2 ^ 3 * 3 ^ 0 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 3, 1]) (v := [1, 2, 1, 1, 1, 3]) rfl

private theorem hp235_3_1_0 : HalfPair4 (2 ^ 3 * 3 ^ 1 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1]) (v := [1, 2, 2, 3]) rfl

private theorem hp235_3_2_0 : HalfPair4 (2 ^ 3 * 3 ^ 2 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 4, 3, 1]) (v := [1, 2, 1, 3, 1, 3]) rfl

private theorem hp235_4_0_1 : HalfPair4 (2 ^ 4 * 3 ^ 0 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 1, 3]) (v := [1, 2, 1, 4, 3, 1]) rfl

private theorem hp235_4_1_0 : HalfPair4 (2 ^ 4 * 3 ^ 1 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 2, 1, 3]) (v := [1, 2, 1, 2, 3, 1]) rfl

private theorem hp235_5_0_0 : HalfPair4 (2 ^ 5 * 3 ^ 0 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3]) (v := [1, 2, 1, 1, 3, 1]) rfl

private theorem hp235_2_4_0 : HalfPair4 (2 ^ 2 * 3 ^ 4 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 4]) (v := [1, 2, 1, 1, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp235_6_0_0 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 3, 1, 3]) (v := [1, 2, 1, 3, 3, 1]) rfl

private theorem hp235_4_1_2 : HalfPair4 (2 ^ 4 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 3, 2, 3]) (v := [1, 2, 2, 3, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp235_2_0_6 : HalfPair4 (2 ^ 2 * 3 ^ 0 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 1, 4, 2, 1, 3, 4, 3, 1]) (v := [1, 2, 1, 2, 3, 2, 2, 1, 2, 3, 1, 3, 1, 3]) rfl

private theorem hp235_2_2_4 : HalfPair4 (2 ^ 2 * 3 ^ 2 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 3, 4, 2, 4]) (v := [1, 2, 2, 2, 2, 3, 3, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_5_0_3 : HalfPair4 (2 ^ 5 * 3 ^ 0 * 5 ^ 3) :=
  hp235_3_0_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_5_1_2 : HalfPair4 (2 ^ 5 * 3 ^ 1 * 5 ^ 2) :=
  hp235_3_0_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_5_2_1 : HalfPair4 (2 ^ 5 * 3 ^ 2 * 5 ^ 1) :=
  hp235_3_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_5_3_0 : HalfPair4 (2 ^ 5 * 3 ^ 3 * 5 ^ 0) :=
  hp235_3_1_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_6_0_2 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 3, 2, 3, 1, 1, 3]) rfl

private theorem hp235_2_4_3 : HalfPair4 (2 ^ 2 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 1, 4, 2, 3, 1, 2, 1, 3]) (v := [1, 2, 1, 2, 3, 2, 2, 1, 1, 1, 3, 3, 3, 1]) rfl

private theorem hp235_2_6_1 : HalfPair4 (2 ^ 2 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 4, 3, 1, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 3, 4, 1, 1, 4]) rfl

private theorem hp235_3_4_2 : HalfPair4 (2 ^ 3 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 4, 3, 1, 3, 1]) (v := [1, 2, 2, 4, 3, 1, 3, 4, 2, 3]) rfl

private theorem hp235_3_6_0 : HalfPair4 (2 ^ 3 * 3 ^ 6 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 3, 4, 1, 3, 2, 1, 3]) rfl

private theorem hp235_4_4_1 : HalfPair4 (2 ^ 4 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 3, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 3, 3, 1, 3, 2, 3, 1]) rfl

private theorem hp235_4_5_0 : HalfPair4 (2 ^ 4 * 3 ^ 5 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 4, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 2, 2, 1, 4, 4]) rfl

private theorem hp235_5_4_0 : HalfPair4 (2 ^ 5 * 3 ^ 4 * 5 ^ 0) :=
  hp235_3_1_0.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_6_0_3 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 3) :=
  hp235_3_0_1.cone235_mul_five rfl rfl rfl

private theorem hp235_6_1_2 : HalfPair4 (2 ^ 6 * 3 ^ 1 * 5 ^ 2) :=
  hp235_3_0_1.cone235_mul_three rfl rfl rfl

private theorem hp235_6_2_1 : HalfPair4 (2 ^ 6 * 3 ^ 2 * 5 ^ 1) :=
  hp235_3_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_6_3_0 : HalfPair4 (2 ^ 6 * 3 ^ 3 * 5 ^ 0) :=
  hp235_3_1_0.cone235_mul_three rfl rfl rfl

private theorem hp235_7_0_2 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 2) :=
  hp235_3_0_1.cone235_mul_two rfl rfl rfl

private theorem hp235_7_2_0 : HalfPair4 (2 ^ 7 * 3 ^ 2 * 5 ^ 0) :=
  hp235_3_1_0.cone235_mul_two rfl rfl rfl

private theorem hp235_3_0_7 : HalfPair4 (2 ^ 3 * 3 ^ 0 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 1, 3, 3, 4, 2, 3, 1, 2, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 2, 1, 1, 1, 3, 3, 3, 1]) rfl

private theorem hp235_3_1_6 : HalfPair4 (2 ^ 3 * 3 ^ 1 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 2, 1, 2, 3, 1, 2, 1, 2, 1, 2, 4]) (v := [1, 2, 2, 2, 1, 1, 4, 2, 1, 3, 3, 4, 2, 1, 2, 1]) rfl

private theorem hp235_3_2_5 : HalfPair4 (2 ^ 3 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 2, 1, 3, 4, 1, 3, 1, 3, 3, 1]) (v := [1, 2, 2, 3, 1, 4, 3, 1, 2, 2, 3, 3, 1, 3]) rfl

private theorem hp235_3_6_1 : HalfPair4 (2 ^ 3 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 4, 4, 1, 3, 3, 1]) (v := [1, 2, 2, 4, 4, 4, 3, 3, 1, 3]) rfl

private theorem hp235_4_0_6 : HalfPair4 (2 ^ 4 * 3 ^ 0 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 2, 3, 3, 1, 4, 3, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 4, 1, 3, 1, 3, 3, 4, 1, 4, 4]) rfl

private theorem hp235_5_4_1 : HalfPair4 (2 ^ 5 * 3 ^ 4 * 5 ^ 1) :=
  hp235_3_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_5_5_0 : HalfPair4 (2 ^ 5 * 3 ^ 5 * 5 ^ 0) :=
  hp235_3_2_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_6_4_0 : HalfPair4 (2 ^ 6 * 3 ^ 4 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 4, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 3, 1, 4, 3, 1, 1, 3, 1]) rfl

private theorem hp235_7_0_3 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 3) :=
  hp235_4_0_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_1_2 : HalfPair4 (2 ^ 7 * 3 ^ 1 * 5 ^ 2) :=
  hp235_4_0_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_7_2_1 : HalfPair4 (2 ^ 7 * 3 ^ 2 * 5 ^ 1) :=
  hp235_4_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_3_0 : HalfPair4 (2 ^ 7 * 3 ^ 3 * 5 ^ 0) :=
  hp235_4_1_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_8_0_2 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 2) :=
  hp235_3_0_1.cone235_mul_four rfl rfl rfl

private theorem hp235_8_2_0 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 0) :=
  hp235_3_1_0.cone235_mul_four rfl rfl rfl

private theorem hp235_9_0_1 : HalfPair4 (2 ^ 9 * 3 ^ 0 * 5 ^ 1) :=
  hp235_5_0_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_1_0 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 0) :=
  hp235_5_0_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_4_0_7 : HalfPair4 (2 ^ 4 * 3 ^ 0 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 1, 2, 2, 2, 1, 4, 4, 3, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 4, 1, 4, 4, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp235_4_1_6 : HalfPair4 (2 ^ 4 * 3 ^ 1 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 1, 4, 4, 3, 1, 1, 4, 4, 3, 1]) (v := [1, 2, 1, 2, 3, 2, 2, 1, 3, 1, 3, 1, 1, 2, 1, 3, 1, 3]) rfl

private theorem hp235_4_2_5 : HalfPair4 (2 ^ 4 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 2, 3, 1, 1, 3, 1, 2, 3, 1, 2, 4]) (v := [1, 2, 1, 1, 4, 2, 1, 3, 1, 1, 3, 2, 1, 3, 2, 1, 2, 1]) rfl

private theorem hp235_4_4_3 : HalfPair4 (2 ^ 4 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 3, 1, 1, 3, 2, 2, 1, 2, 1, 3]) (v := [1, 2, 2, 2, 1, 1, 1, 3, 1, 1, 3, 1, 4, 3, 3, 1]) rfl

private theorem hp235_5_0_6 : HalfPair4 (2 ^ 5 * 3 ^ 0 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1, 3, 2, 4]) (v := [1, 2, 1, 1, 3, 2, 3, 4, 4, 3, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp235_5_2_4 : HalfPair4 (2 ^ 5 * 3 ^ 2 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 2, 4]) (v := [1, 2, 2, 3, 2, 3, 2, 3, 2, 4, 2, 1, 2, 1]) rfl

private theorem hp235_5_4_2 : HalfPair4 (2 ^ 5 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 3, 1, 4, 1, 3, 1, 2, 4]) (v := [1, 2, 2, 3, 1, 3, 2, 2, 2, 3, 2, 1, 2, 1]) rfl

private theorem hp235_5_6_0 : HalfPair4 (2 ^ 5 * 3 ^ 6 * 5 ^ 0) :=
  hp235_3_2_0.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_6_0_5 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 1, 2, 2, 3, 4, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 2, 4, 1, 3, 1, 4, 4]) rfl

private theorem hp235_6_1_4 : HalfPair4 (2 ^ 6 * 3 ^ 1 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 1, 3, 1, 2, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 2, 2, 2, 2, 3, 2, 1, 3, 2, 1, 3]) rfl

private theorem hp235_6_4_1 : HalfPair4 (2 ^ 6 * 3 ^ 4 * 5 ^ 1) :=
  hp235_3_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_6_5_0 : HalfPair4 (2 ^ 6 * 3 ^ 5 * 5 ^ 0) :=
  hp235_3_2_0.cone235_mul_three rfl rfl rfl

private theorem hp235_7_4_0 : HalfPair4 (2 ^ 7 * 3 ^ 4 * 5 ^ 0) :=
  hp235_3_2_0.cone235_mul_two rfl rfl rfl

private theorem hp235_8_0_3 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 3) :=
  hp235_4_0_1.cone235_mul_five rfl rfl rfl

private theorem hp235_8_1_2 : HalfPair4 (2 ^ 8 * 3 ^ 1 * 5 ^ 2) :=
  hp235_4_0_1.cone235_mul_three rfl rfl rfl

private theorem hp235_8_2_1 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 1) :=
  hp235_4_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_8_3_0 : HalfPair4 (2 ^ 8 * 3 ^ 3 * 5 ^ 0) :=
  hp235_4_1_0.cone235_mul_three rfl rfl rfl

private theorem hp235_9_0_2 : HalfPair4 (2 ^ 9 * 3 ^ 0 * 5 ^ 2) :=
  hp235_4_0_1.cone235_mul_two rfl rfl rfl

private theorem hp235_9_2_0 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 0) :=
  hp235_4_1_0.cone235_mul_two rfl rfl rfl

private theorem hp235_10_0_1 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 1) :=
  hp235_5_0_0.cone235_mul_five rfl rfl rfl

private theorem hp235_10_1_0 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 0) :=
  hp235_5_0_0.cone235_mul_three rfl rfl rfl

private theorem hp235_3_1_8 : HalfPair4 (2 ^ 3 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 2, 2, 1, 3, 3, 2, 4, 3, 1, 1, 2, 2, 2, 1]) (v := [1, 3, 4, 1, 3, 1, 4, 3, 1, 3, 1, 3, 4, 1, 1, 4, 1, 4]) rfl

private theorem hp235_3_8_1 : HalfPair4 (2 ^ 3 * 3 ^ 8 * 5 ^ 1) :=
  hp235_2_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_5_2_5 : HalfPair4 (2 ^ 5 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 1, 3, 3, 1, 3, 1, 3, 1, 3, 4]) (v := [1, 2, 1, 1, 4, 4, 3, 1, 3, 3, 2, 3, 3, 1, 2, 1]) rfl

private theorem hp235_5_3_4 : HalfPair4 (2 ^ 5 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 2, 3, 4, 1, 2, 1, 2, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 1, 4, 1, 3, 1, 4, 4, 2, 1, 2, 1, 2, 4]) rfl

private theorem hp235_5_4_3 : HalfPair4 (2 ^ 5 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 3, 1, 2, 3, 4, 1, 4, 3, 1]) (v := [1, 2, 1, 1, 3, 1, 1, 1, 3, 2, 1, 4, 3, 4, 1, 3]) rfl

private theorem hp235_5_5_2 : HalfPair4 (2 ^ 5 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 3, 3, 2, 3, 3, 4]) (v := [1, 2, 2, 2, 2, 3, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp235_5_6_1 : HalfPair4 (2 ^ 5 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 1, 4, 2, 1, 3, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 3, 1, 2, 4]) rfl

private theorem hp235_6_4_2 : HalfPair4 (2 ^ 6 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 2, 4, 2, 1, 2, 1, 1, 3, 1]) (v := [1, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 4, 1, 1, 3]) rfl

private theorem hp235_7_0_5 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 4, 1, 2, 1, 1, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 2, 2, 2, 2, 1, 4, 4, 1, 1, 3, 4, 4]) rfl

private theorem hp235_7_1_4 : HalfPair4 (2 ^ 7 * 3 ^ 1 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 3, 1, 2, 1, 1, 4, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 2, 3, 4, 4, 1, 1, 2, 1, 2, 4]) rfl

private theorem hp235_8_0_4 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 4, 3, 3, 3, 1, 4, 3, 1]) (v := [1, 2, 1, 1, 3, 4, 4, 1, 2, 1, 3, 4, 1, 3]) rfl

private theorem hp235_8_4_0 : HalfPair4 (2 ^ 8 * 3 ^ 4 * 5 ^ 0) :=
  hp235_3_2_0.cone235_mul_four rfl rfl rfl

private theorem hp235_10_0_2 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 2) :=
  hp235_4_0_1.cone235_mul_four rfl rfl rfl

private theorem hp235_10_2_0 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 0) :=
  hp235_4_1_0.cone235_mul_four rfl rfl rfl

private theorem hp235_11_0_1 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 1) :=
  hp235_6_0_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_1_0 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 0) :=
  hp235_6_0_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_3_2_8 : HalfPair4 (2 ^ 3 * 3 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 4, 3, 1, 1, 3, 4, 2, 2, 1, 4, 4, 2, 1, 3]) (v := [1, 3, 1, 1, 2, 1, 3, 1, 3, 1, 1, 4, 3, 1, 4, 4, 1, 2, 1, 2, 3, 1]) rfl

private theorem hp235_3_8_2 : HalfPair4 (2 ^ 3 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 1, 3, 1, 1, 2, 1, 3, 4, 4, 4]) (v := [1, 2, 1, 1, 4, 4, 3, 1, 1, 4, 3, 1, 2, 1, 3, 1, 2, 1]) rfl

private theorem hp235_4_0_9 : HalfPair4 (2 ^ 4 * 3 ^ 0 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 3, 3, 1, 2, 2, 3, 1, 4, 2, 4, 3, 4]) (v := [1, 2, 1, 1, 3, 1, 2, 3, 1, 3, 4, 1, 3, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp235_4_8_1 : HalfPair4 (2 ^ 4 * 3 ^ 8 * 5 ^ 1) :=
  hp235_2_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_4_9_0 : HalfPair4 (2 ^ 4 * 3 ^ 9 * 5 ^ 0) :=
  hp235_2_4_0.cone235_mul_three rfl rfl rfl

private theorem hp235_5_0_8 : HalfPair4 (2 ^ 5 * 3 ^ 0 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 1, 2, 1, 2, 3, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 2, 4, 2, 1, 3, 2, 3, 2, 3, 2, 4]) rfl

private theorem hp235_5_8_0 : HalfPair4 (2 ^ 5 * 3 ^ 8 * 5 ^ 0) :=
  hp235_2_4_0.cone235_mul_two rfl rfl rfl

private theorem hp235_6_3_4 : HalfPair4 (2 ^ 6 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 1, 1, 2, 1, 3, 4, 2, 1, 3, 3, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 2, 4, 3, 1, 2, 1, 2, 3, 1, 2, 1, 3]) rfl

private theorem hp235_6_4_3 : HalfPair4 (2 ^ 6 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 4, 3, 4, 2, 4, 4, 1, 3]) (v := [1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 4, 3, 1]) rfl

private theorem hp235_6_5_2 : HalfPair4 (2 ^ 6 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 2, 1, 2, 1, 2, 1, 2, 4, 3, 1, 2, 1]) (v := [1, 2, 2, 3, 1, 4, 3, 4, 2, 1, 2, 1, 3, 4]) rfl

private theorem hp235_6_7_0 : HalfPair4 (2 ^ 6 * 3 ^ 7 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 2, 1, 1, 3, 2, 3, 2, 3, 1]) (v := [1, 2, 2, 2, 1, 2, 4, 1, 1, 3, 1, 3, 1, 1, 1, 3]) rfl

private theorem hp235_7_0_6 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 1, 3, 4, 1, 1, 4, 1, 1, 3, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 2, 4, 3, 1, 1, 2, 1, 1, 3, 2, 3]) rfl

private theorem hp235_7_6_0 : HalfPair4 (2 ^ 7 * 3 ^ 6 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 3, 1, 3, 1, 1, 4, 3, 4]) (v := [1, 2, 1, 1, 3, 4, 2, 3, 1, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp235_8_0_5 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 3, 1, 4, 4, 2, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 4, 1, 2, 1, 1, 1, 3, 2, 3, 1]) rfl

private theorem hp235_8_1_4 : HalfPair4 (2 ^ 8 * 3 ^ 1 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 2, 1, 1, 1, 3, 3, 1, 3, 3, 1, 3]) (v := [1, 2, 2, 2, 1, 1, 4, 2, 3, 1, 3, 3, 1, 3, 3, 1]) rfl

private theorem hp235_8_5_0 : HalfPair4 (2 ^ 8 * 3 ^ 5 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 2, 4, 1, 3, 2, 3]) (v := [1, 2, 2, 2, 2, 3, 2, 1, 2, 2, 3, 1, 3, 1]) rfl

private theorem hp235_11_0_2 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 1, 4, 3, 4, 2, 3]) (v := [1, 2, 2, 4, 3, 4, 1, 4, 3, 1, 3, 1]) rfl

private theorem hp235_11_2_0 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 0) :=
  hp235_6_0_0.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_12_0_1 : HalfPair4 (2 ^ 12 * 3 ^ 0 * 5 ^ 1) :=
  hp235_6_0_0.cone235_mul_five rfl rfl rfl

private theorem hp235_12_1_0 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 0) :=
  hp235_6_0_0.cone235_mul_three rfl rfl rfl

private theorem hp235_4_2_8 : HalfPair4 (2 ^ 4 * 3 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 3, 3, 1, 2, 1, 4, 3, 4, 4, 2, 3, 1, 1, 4]) (v := [1, 3, 2, 1, 2, 1, 2, 1, 3, 3, 3, 4, 1, 3, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp235_5_0_9 : HalfPair4 (2 ^ 5 * 3 ^ 0 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 1, 2, 4, 1, 1, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 3, 1, 3, 4, 2, 1, 2, 1, 1, 4, 3, 1, 3, 4, 4, 1, 4]) rfl

private theorem hp235_5_1_8 : HalfPair4 (2 ^ 5 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 3, 1, 3, 3, 1, 2, 1, 3, 1, 3, 1, 1, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 2, 1, 3, 3, 1, 3, 3, 3, 2, 3, 2, 3, 1, 1, 4]) rfl

private theorem hp235_5_8_1 : HalfPair4 (2 ^ 5 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 1, 2, 1, 3, 1, 2, 1, 4, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 3, 2, 4, 4, 4, 4, 1, 3, 2, 1, 3]) rfl

private theorem hp235_6_0_8 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 4, 3, 3, 4, 2, 4, 1, 3, 1, 3, 1, 3, 2, 4]) (v := [1, 3, 2, 3, 4, 1, 2, 1, 2, 1, 1, 1, 2, 2, 3, 4, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp235_6_8_0 : HalfPair4 (2 ^ 6 * 3 ^ 8 * 5 ^ 0) :=
  hp235_2_4_0.cone235_mul_four rfl rfl rfl

private theorem hp235_7_0_7 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 1, 4, 3, 1, 3, 2, 3, 1, 1, 3, 1, 3, 1]) (v := [1, 2, 1, 3, 3, 1, 4, 3, 4, 2, 3, 1, 3, 1, 1, 3, 2, 3]) rfl

private theorem hp235_7_1_6 : HalfPair4 (2 ^ 7 * 3 ^ 1 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 4, 3, 2, 3, 2, 3, 2, 4, 1, 3, 1, 1, 4]) (v := [1, 2, 1, 2, 3, 4, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 2, 3, 1, 1, 2, 1]) rfl

private theorem hp235_7_2_5 : HalfPair4 (2 ^ 7 * 3 ^ 2 * 5 ^ 5) :=
  hp235_4_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_3_4 : HalfPair4 (2 ^ 7 * 3 ^ 3 * 5 ^ 4) :=
  hp235_4_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_7_6_1 : HalfPair4 (2 ^ 7 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 2, 2, 1, 1, 4, 4, 1, 2, 1, 3, 3, 1]) (v := [1, 2, 1, 1, 4, 1, 4, 1, 1, 2, 1, 4, 4, 3, 1, 3]) rfl

private theorem hp235_7_7_0 : HalfPair4 (2 ^ 7 * 3 ^ 7 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 3, 2, 2, 1, 1, 1, 3, 2, 1, 2, 1]) (v := [1, 2, 2, 3, 3, 1, 3, 1, 4, 2, 3, 1, 2, 4]) rfl

private theorem hp235_8_2_4 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 4, 1, 3, 4, 2, 2, 1, 1, 3, 2, 3]) (v := [1, 2, 2, 3, 1, 1, 2, 2, 4, 3, 1, 4, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp235_8_4_2 : HalfPair4 (2 ^ 8 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 1, 4, 4, 1, 2, 1, 1, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 4, 4, 1, 1, 3, 2, 3, 1]) rfl

private theorem hp235_8_6_0 : HalfPair4 (2 ^ 8 * 3 ^ 6 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 2, 2, 3, 3, 4, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 1, 4, 1, 3, 1, 2, 1, 2, 1, 2, 4]) rfl

private theorem hp235_9_0_5 : HalfPair4 (2 ^ 9 * 3 ^ 0 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 3, 1, 1, 2, 1, 4, 4, 2, 4, 4, 3, 1]) (v := [1, 3, 3, 3, 1, 1, 4, 4, 1, 2, 1, 1, 1, 2, 1, 3, 1, 3]) rfl

private theorem hp235_9_1_4 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 3, 4, 1, 2, 1, 2, 3, 1, 2, 1, 3]) (v := [1, 2, 2, 2, 1, 2, 3, 1, 4, 4, 2, 1, 3, 3, 3, 1]) rfl

private theorem hp235_10_0_4 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 3, 1, 1, 1, 3, 4, 1, 3, 3, 1, 3]) (v := [1, 2, 2, 3, 1, 1, 3, 2, 3, 1, 4, 3, 1, 3, 3, 1]) rfl

private theorem hp235_11_0_3 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 1, 4, 1, 1, 3, 1, 1, 2, 1, 3, 4]) (v := [1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 3, 1, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp235_11_1_2 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 3, 4, 1, 4, 1, 4, 2, 4]) (v := [1, 2, 1, 1, 3, 1, 2, 1, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_11_2_1 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 2, 1, 1, 3, 2, 3, 2, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 4, 1, 1, 3, 1, 3, 1, 1, 1, 3]) rfl

private theorem hp235_4_3_8 : HalfPair4 (2 ^ 4 * 3 ^ 3 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 4, 3, 1, 1, 2, 1, 1, 3, 2, 2, 1, 2, 3, 4, 1, 2, 1, 3]) (v := [1, 2, 2, 3, 1, 3, 4, 1, 1, 4, 1, 1, 3, 1, 4, 2, 1, 4, 3, 3, 3, 1]) rfl

private theorem hp235_4_8_3 : HalfPair4 (2 ^ 4 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 1, 2, 2, 2, 2, 3, 2, 1, 3, 1, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 4, 1, 4, 1, 3, 1, 2, 3, 1, 1, 3, 1, 1, 4]) rfl

private theorem hp235_5_0_10 : HalfPair4 (2 ^ 5 * 3 ^ 0 * 5 ^ 10) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 1, 3, 1, 2, 1, 2, 1, 1, 4, 1, 1, 4, 3, 1, 3, 2, 2, 1, 1, 4]) (v := [1, 3, 2, 1, 2, 2, 3, 3, 4, 1, 1, 2, 1, 1, 3, 4, 2, 3, 1, 4, 1, 1, 2, 1]) rfl

private theorem hp235_5_2_8 : HalfPair4 (2 ^ 5 * 3 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 4, 3, 1, 3, 3, 4, 1, 3, 4, 1, 4, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1, 3, 3, 1, 2, 1, 2, 2, 4, 3, 4, 1, 2, 1]) rfl

private theorem hp235_5_8_2 : HalfPair4 (2 ^ 5 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 3, 2, 3, 1, 4, 1, 3, 1, 3, 3, 2, 3]) (v := [1, 3, 1, 3, 1, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 1, 3, 1, 3, 1]) rfl

private theorem hp235_5_10_0 : HalfPair4 (2 ^ 5 * 3 ^ 10 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 2, 1, 2, 1, 4, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 2, 3, 4, 3, 1, 2, 4, 4, 1, 3, 4, 4]) rfl

private theorem hp235_6_1_8 : HalfPair4 (2 ^ 6 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 3, 1, 4, 3, 1, 3, 1, 3, 1, 4, 1, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 4, 1, 3, 4, 3, 2, 2, 2, 3, 1, 1, 3]) rfl

private theorem hp235_6_8_1 : HalfPair4 (2 ^ 6 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 2, 1, 2, 1, 2, 4, 2, 4, 4, 1, 3]) (v := [1, 2, 1, 3, 4, 3, 4, 2, 1, 2, 1, 1, 1, 2, 1, 4, 3, 1]) rfl

private theorem hp235_7_0_8 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 1, 4, 3, 3, 1, 3, 2, 1, 2, 1, 3, 1, 2, 1, 2, 3, 2, 3]) (v := [1, 2, 1, 2, 3, 4, 1, 3, 3, 1, 2, 4, 4, 4, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp235_7_8_0 : HalfPair4 (2 ^ 7 * 3 ^ 8 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 4, 4, 3, 1, 4, 4, 2, 1, 3]) (v := [1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 3, 4, 1, 2, 1, 2, 3, 1]) rfl

private theorem hp235_8_0_7 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 3, 4, 1, 1, 1, 4, 3, 3, 1, 3, 4, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 4, 3, 2, 3, 4, 1, 3, 3, 1, 3, 1, 2, 1]) rfl

private theorem hp235_8_1_6 : HalfPair4 (2 ^ 8 * 3 ^ 1 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 3, 2, 2, 1, 1, 1, 3, 2, 1, 2, 2, 2, 1, 2, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 1, 3, 1, 4, 2, 3, 1, 2, 4, 1, 4, 2, 1, 3]) rfl

private theorem hp235_8_2_5 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 5) :=
  hp235_4_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_8_3_4 : HalfPair4 (2 ^ 8 * 3 ^ 3 * 5 ^ 4) :=
  hp235_4_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_8_4_3 : HalfPair4 (2 ^ 8 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 4, 4, 3, 1, 4, 4, 4, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 1, 3, 4, 1, 2, 1, 3, 1, 3, 2, 3, 1]) rfl

private theorem hp235_8_5_2 : HalfPair4 (2 ^ 8 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 1, 3, 1, 1, 3, 2, 2, 2, 3, 1, 4]) (v := [1, 3, 1, 4, 1, 3, 2, 3, 1, 1, 3, 1, 4, 1, 3, 2, 2, 1]) rfl

private theorem hp235_8_7_0 : HalfPair4 (2 ^ 8 * 3 ^ 7 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 3, 1, 2, 4, 4, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 3, 1, 3, 2, 1, 2, 1, 3, 1, 3, 1, 3, 1]) rfl

private theorem hp235_9_2_4 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 4) :=
  hp235_4_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_9_6_0 : HalfPair4 (2 ^ 9 * 3 ^ 6 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 4, 3, 1, 1, 1, 4, 3, 3, 4]) (v := [1, 2, 1, 1, 4, 4, 1, 3, 2, 3, 4, 1, 2, 1, 2, 1]) rfl

private theorem hp235_10_0_5 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 4, 3, 1, 3, 1, 2, 1, 3, 2, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 3, 4, 2, 3, 3, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp235_10_1_4 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 4, 3, 1, 3, 1, 3, 1, 3, 1, 2, 3, 1]) (v := [1, 2, 1, 3, 1, 3, 4, 1, 3, 4, 3, 2, 3, 2, 1, 3]) rfl

private theorem hp235_10_4_1 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 4, 3, 1, 2, 1, 1, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 3, 4, 2, 3, 1, 1, 3, 1]) rfl

private theorem hp235_10_5_0 : HalfPair4 (2 ^ 10 * 3 ^ 5 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 3, 2, 1, 2, 1, 2, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 2, 3, 1, 2, 4, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp235_11_0_4 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 3, 4, 2, 4, 1, 1, 3, 3, 1, 2, 1]) (v := [1, 3, 4, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 3, 1, 3, 4]) rfl

private theorem hp235_12_0_3 : HalfPair4 (2 ^ 12 * 3 ^ 0 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 4, 1, 1, 2, 1, 1, 3, 1, 3, 4]) (v := [1, 2, 1, 1, 4, 3, 1, 2, 1, 1, 4, 1, 1, 3, 3, 1, 2, 1]) rfl

private theorem hp235_12_1_2 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 4, 1, 1, 2, 1, 1, 1, 3, 2, 3, 1]) (v := [1, 2, 2, 3, 3, 1, 2, 1, 1, 4, 2, 3, 1, 1, 1, 3]) rfl

private theorem hp235_12_2_1 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 2, 2, 2, 1, 2, 1, 3, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 1, 4, 1, 4, 3, 3, 1, 2, 4]) rfl

private theorem hp235_12_3_0 : HalfPair4 (2 ^ 12 * 3 ^ 3 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 3, 2, 1, 2, 1, 1, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 1, 3, 1, 2, 4, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp235_13_0_2 : HalfPair4 (2 ^ 13 * 3 ^ 0 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 1, 1, 1, 2, 1, 2, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 2, 2, 3, 2, 4, 2, 1, 3, 2, 1, 3]) rfl

private theorem hp235_4_4_8 : HalfPair4 (2 ^ 4 * 3 ^ 4 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 3, 2, 3, 3, 1, 2, 2, 4, 4, 3, 2, 1, 2, 1, 1, 4]) (v := [1, 2, 1, 1, 4, 3, 1, 3, 1, 3, 1, 3, 4, 1, 3, 4, 4, 1, 2, 4, 1, 1, 2, 1]) rfl

private theorem hp235_4_8_4 : HalfPair4 (2 ^ 4 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 3, 3, 1, 3, 3, 4, 1, 1, 4, 2, 3, 1, 2, 3, 1]) (v := [1, 2, 1, 3, 4, 3, 1, 3, 3, 1, 4, 3, 1, 1, 2, 1, 1, 1, 3, 2, 1, 3]) rfl

private theorem hp235_5_0_11 : HalfPair4 (2 ^ 5 * 3 ^ 0 * 5 ^ 11) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 2, 1, 1, 1, 3, 1, 4, 4, 1, 3, 3, 1, 2, 1, 3, 4, 1, 4]) (v := [1, 2, 2, 2, 2, 3, 1, 4, 2, 3, 2, 2, 1, 4, 3, 1, 3, 4, 3, 1, 2, 2, 2, 1]) rfl

private theorem hp235_5_1_10 : HalfPair4 (2 ^ 5 * 3 ^ 1 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 3, 4, 1, 3, 2, 2, 1, 2, 1, 2, 1, 1, 4, 1, 3, 4, 1, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 3, 3, 1, 2, 2, 3, 1, 4, 3, 4, 1, 1, 2, 2, 4, 3, 1, 1, 3]) rfl

private theorem hp235_5_2_9 : HalfPair4 (2 ^ 5 * 3 ^ 2 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 3, 3, 2, 4, 4, 3, 2, 3, 1, 2, 3, 1, 1, 4, 1, 4]) (v := [1, 3, 3, 1, 2, 1, 2, 1, 3, 1, 3, 4, 4, 1, 1, 1, 3, 2, 1, 3, 1, 1, 2, 2, 2, 1]) rfl

private theorem hp235_5_3_8 : HalfPair4 (2 ^ 5 * 3 ^ 3 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 1, 4, 3, 4, 1, 1, 4]) (v := [1, 3, 1, 1, 4, 3, 1, 4, 4, 4, 1, 4, 1, 4, 4, 1, 4, 3, 1, 1, 2, 1]) rfl

private theorem hp235_5_8_3 : HalfPair4 (2 ^ 5 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 4, 3, 4, 2, 4, 1, 4, 2, 4, 1, 3, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 3]) rfl

private theorem hp235_5_9_2 : HalfPair4 (2 ^ 5 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 2, 1, 2, 1, 1, 4, 1, 3, 1, 4, 3, 1, 1, 3, 2, 3]) (v := [1, 2, 2, 3, 3, 4, 1, 1, 2, 2, 3, 4, 1, 3, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp235_5_10_1 : HalfPair4 (2 ^ 5 * 3 ^ 10 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 2, 3, 3, 1, 3, 3, 3, 4, 4, 1, 1, 4]) (v := [1, 3, 2, 1, 3, 1, 3, 1, 3, 3, 1, 2, 1, 4, 4, 3, 1, 1, 2, 1]) rfl

private theorem hp235_5_11_0 : HalfPair4 (2 ^ 5 * 3 ^ 11 * 5 ^ 0) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 1, 1, 4, 3, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3]) (v := [1, 3, 1, 4, 1, 3, 1, 1, 3, 4, 1, 2, 4, 2, 4, 2, 3, 1]) rfl

private theorem hp235_6_0_10 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 4, 3, 3, 1, 2, 1, 3, 1, 2, 1, 1, 1, 2, 2, 3, 2, 3, 1]) (v := [1, 2, 2, 2, 2, 3, 1, 3, 4, 1, 3, 4, 4, 4, 2, 4, 1, 3, 1, 1, 1, 3]) rfl

private theorem hp235_6_8_2 : HalfPair4 (2 ^ 6 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 2, 1, 2, 1, 1, 4, 1, 1, 3, 1, 3, 2, 2, 2, 2, 1]) (v := [1, 3, 3, 1, 2, 1, 2, 4, 1, 1, 2, 1, 1, 3, 2, 3, 1, 4, 1, 4]) rfl

private theorem hp235_7_1_8 : HalfPair4 (2 ^ 7 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 2, 3, 2, 3, 2, 1, 2, 1, 1, 4, 4, 4, 4, 4]) (v := [1, 3, 4, 1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 4, 1, 1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1]) rfl

private theorem hp235_7_8_1 : HalfPair4 (2 ^ 7 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 1, 3, 1, 3, 2, 3, 1, 3, 1, 1, 4, 1, 3, 1]) (v := [1, 2, 2, 2, 1, 3, 3, 2, 3, 1, 3, 2, 3, 1, 1, 2, 2, 3]) rfl

private theorem hp235_7_9_0 : HalfPair4 (2 ^ 7 * 3 ^ 9 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 3, 4, 4, 4, 1, 1, 1, 2, 1, 1, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 2, 4, 4, 4, 3, 2, 4, 2, 3, 1]) rfl

private theorem hp235_8_0_8 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 3, 1, 2, 1, 2, 2, 2, 1, 2, 4]) (v := [1, 3, 3, 1, 3, 2, 4, 2, 4, 3, 1, 3, 3, 4, 1, 4, 2, 1, 2, 1]) rfl

private theorem hp235_9_0_7 : HalfPair4 (2 ^ 9 * 3 ^ 0 * 5 ^ 7) :=
  hp235_5_0_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_1_6 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 6) :=
  hp235_5_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_2_5 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 5) :=
  hp235_5_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_3_4 : HalfPair4 (2 ^ 9 * 3 ^ 3 * 5 ^ 4) :=
  hp235_5_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_4_3 : HalfPair4 (2 ^ 9 * 3 ^ 4 * 5 ^ 3) :=
  hp235_5_2_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_5_2 : HalfPair4 (2 ^ 9 * 3 ^ 5 * 5 ^ 2) :=
  hp235_5_2_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_6_1 : HalfPair4 (2 ^ 9 * 3 ^ 6 * 5 ^ 1) :=
  hp235_5_3_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_7_0 : HalfPair4 (2 ^ 9 * 3 ^ 7 * 5 ^ 0) :=
  hp235_5_3_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_10_0_6 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 3, 4, 4, 1, 1, 3, 1, 3, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 4, 4, 3, 1, 1, 3, 3, 1, 3, 1, 1, 3]) rfl

private theorem hp235_10_2_4 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 4) :=
  hp235_4_1_2.cone235_mul_four rfl rfl rfl

private theorem hp235_10_6_0 : HalfPair4 (2 ^ 10 * 3 ^ 6 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 1, 3, 1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 2, 4, 4, 4, 1, 3, 1, 1, 4, 4, 4]) rfl

private theorem hp235_11_0_5 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 5) :=
  hp235_6_0_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_1_4 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 4) :=
  hp235_6_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_0_3 : HalfPair4 (2 ^ 13 * 3 ^ 0 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 2, 1, 3, 3, 1, 3, 4, 4, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 3, 3, 1, 3, 3, 1, 3, 1, 2, 1, 1, 3, 1]) rfl

private theorem hp235_14_0_2 : HalfPair4 (2 ^ 14 * 3 ^ 0 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 1, 2, 1, 1, 4, 4, 3, 2, 2, 1]) (v := [1, 2, 2, 2, 1, 4, 4, 1, 1, 2, 1, 3, 1, 3, 1, 4]) rfl

private theorem hp235_14_2_0 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 2, 3, 3, 1, 2, 2, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 1, 3, 1, 3, 4, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp235_5_4_8 : HalfPair4 (2 ^ 5 * 3 ^ 4 * 5 ^ 8) :=
  hp235_2_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_5_8_4 : HalfPair4 (2 ^ 5 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 4, 3, 1, 3, 3, 2, 2, 1, 2, 1, 3, 2, 1, 2, 1, 2, 1, 3]) (v := [1, 2, 1, 1, 3, 1, 3, 1, 3, 3, 1, 3, 1, 4, 3, 3, 1, 2, 4, 3, 3, 1]) rfl

private theorem hp235_6_0_11 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 11) :=
  halfPair4_of_check (w := [4, 3, 3, 2, 2, 2, 3, 2, 4, 2, 1, 3, 3, 3, 4, 1, 2, 1, 2, 1, 3, 4]) (v := [1, 2, 1, 2, 1, 3, 1, 4, 1, 3, 1, 1, 1, 2, 1, 2, 3, 1, 2, 1, 4, 3, 3, 4, 3, 1, 2, 1]) rfl

private theorem hp235_6_1_10 : HalfPair4 (2 ^ 6 * 3 ^ 1 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 3, 4, 1, 4, 1, 1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 2, 2, 1, 3, 4]) (v := [1, 2, 1, 3, 3, 1, 2, 1, 2, 2, 2, 1, 1, 4, 3, 4, 1, 1, 4, 3, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp235_6_2_9 : HalfPair4 (2 ^ 6 * 3 ^ 2 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 3, 1, 1, 1, 3, 1, 3, 1, 2, 3, 1, 3, 3, 1, 1, 3, 2, 2, 2, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 1, 3, 3, 1, 3, 1, 1, 3, 1, 4, 1, 4]) rfl

private theorem hp235_6_3_8 : HalfPair4 (2 ^ 6 * 3 ^ 3 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 3, 2, 2, 1, 2, 1, 2, 1, 1, 4, 3, 3, 1, 2, 3, 4, 4, 2, 2, 1]) (v := [1, 2, 1, 2, 1, 3, 1, 4, 3, 4, 1, 1, 2, 1, 2, 1, 3, 2, 1, 4, 4, 3, 1, 4]) rfl

private theorem hp235_6_8_3 : HalfPair4 (2 ^ 6 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 2, 1, 3, 2, 3, 1, 1, 1, 3, 1, 4, 3, 3, 1, 3, 4]) (v := [1, 3, 1, 1, 2, 1, 2, 3, 1, 1, 1, 3, 2, 3, 2, 2, 1, 2, 1, 3, 3, 1, 2, 1]) rfl

private theorem hp235_6_10_1 : HalfPair4 (2 ^ 6 * 3 ^ 10 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 1, 3, 4, 1, 3, 3, 4, 1, 4, 4, 2, 1, 2, 1]) (v := [1, 3, 2, 1, 2, 2, 4, 3, 3, 1, 4, 3, 4, 1, 2, 1, 2, 4]) rfl

private theorem hp235_6_11_0 : HalfPair4 (2 ^ 6 * 3 ^ 11 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 1, 2, 2, 3, 4, 1, 4, 4, 3, 3, 4]) (v := [1, 2, 1, 1, 3, 1, 2, 4, 1, 3, 1, 4, 3, 4, 4, 1, 2, 1, 2, 1]) rfl

private theorem hp235_7_0_10 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 1, 1, 2, 2, 3, 1, 4, 3, 1, 3, 2, 3, 1, 1, 1, 3, 1, 3, 1]) (v := [1, 2, 2, 3, 4, 3, 1, 1, 4, 1, 3, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 3, 2, 3]) rfl

private theorem hp235_7_8_2 : HalfPair4 (2 ^ 7 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 2, 2, 1, 1, 1, 2, 1, 3, 1, 3, 2, 1, 4, 3, 1, 4]) (v := [1, 3, 3, 1, 3, 1, 4, 2, 4, 4, 3, 1, 2, 3, 4, 2, 2, 1]) rfl

private theorem hp235_8_0_9 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 3, 1, 3, 1, 3, 1, 2, 3, 2, 2, 1, 2, 1, 4, 3, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 3, 3, 2, 3, 2, 1, 3, 1, 4, 3, 3, 4, 2, 3]) rfl

private theorem hp235_8_8_1 : HalfPair4 (2 ^ 8 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 1, 3, 1, 4, 1, 3, 2, 2, 2, 2, 1, 1, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 3, 2, 2, 2, 3, 1, 4, 1, 4, 2, 3, 1]) rfl

private theorem hp235_9_0_8 : HalfPair4 (2 ^ 9 * 3 ^ 0 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 1, 4, 4, 3, 1, 1, 2, 2, 3, 1, 4, 1, 1, 3, 4, 1, 3]) (v := [1, 2, 2, 3, 2, 3, 4, 4, 1, 1, 4, 1, 3, 2, 2, 1, 1, 3, 1, 4, 3, 1]) rfl

private theorem hp235_9_8_0 : HalfPair4 (2 ^ 9 * 3 ^ 8 * 5 ^ 0) :=
  hp235_5_3_0.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_10_0_7 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 7) :=
  hp235_5_0_3.cone235_mul_five rfl rfl rfl

private theorem hp235_10_1_6 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 6) :=
  hp235_5_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_10_2_5 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 5) :=
  hp235_5_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_10_3_4 : HalfPair4 (2 ^ 10 * 3 ^ 3 * 5 ^ 4) :=
  hp235_5_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_10_4_3 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 3) :=
  hp235_5_2_1.cone235_mul_five rfl rfl rfl

private theorem hp235_10_5_2 : HalfPair4 (2 ^ 10 * 3 ^ 5 * 5 ^ 2) :=
  hp235_5_2_1.cone235_mul_three rfl rfl rfl

private theorem hp235_10_6_1 : HalfPair4 (2 ^ 10 * 3 ^ 6 * 5 ^ 1) :=
  hp235_5_3_0.cone235_mul_five rfl rfl rfl

private theorem hp235_10_7_0 : HalfPair4 (2 ^ 10 * 3 ^ 7 * 5 ^ 0) :=
  hp235_5_3_0.cone235_mul_three rfl rfl rfl

private theorem hp235_11_0_6 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 6) :=
  hp235_5_0_3.cone235_mul_two rfl rfl rfl

private theorem hp235_11_2_4 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 4) :=
  hp235_5_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_11_4_2 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 2) :=
  hp235_5_2_1.cone235_mul_two rfl rfl rfl

private theorem hp235_11_6_0 : HalfPair4 (2 ^ 11 * 3 ^ 6 * 5 ^ 0) :=
  hp235_5_3_0.cone235_mul_two rfl rfl rfl

private theorem hp235_12_0_5 : HalfPair4 (2 ^ 12 * 3 ^ 0 * 5 ^ 5) :=
  hp235_6_0_2.cone235_mul_five rfl rfl rfl

private theorem hp235_12_1_4 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 4) :=
  hp235_6_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_12_4_1 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 2, 1, 3, 1, 3, 2, 1, 2, 1, 3, 1, 2, 2, 3]) (v := [1, 3, 4, 4, 4, 3, 1, 2, 4, 4, 4, 1, 3, 1]) rfl

private theorem hp235_12_5_0 : HalfPair4 (2 ^ 12 * 3 ^ 5 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 3, 3, 1, 1, 3, 1, 4, 3, 1]) (v := [1, 2, 2, 3, 4, 3, 1, 2, 1, 3, 1, 1, 3, 4, 1, 3]) rfl

private theorem hp235_13_0_4 : HalfPair4 (2 ^ 13 * 3 ^ 0 * 5 ^ 4) :=
  hp235_6_0_2.cone235_mul_two rfl rfl rfl

private theorem hp235_13_4_0 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 4, 2, 3, 1, 1, 1, 2, 1, 2, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 2, 4, 2, 1, 2, 1]) rfl

private theorem hp235_14_0_3 : HalfPair4 (2 ^ 14 * 3 ^ 0 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 3, 4, 4, 1, 3, 3, 1, 2, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 3, 3, 1, 2, 1, 4, 3, 1, 3, 4, 2, 3, 1]) rfl

private theorem hp235_14_2_1 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 3, 4, 4, 4, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 2, 1, 3]) rfl

private theorem hp235_14_3_0 : HalfPair4 (2 ^ 14 * 3 ^ 3 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 1, 3, 2, 1, 2, 1, 3, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 3, 3, 1, 2, 4, 3, 1, 3, 1, 3, 1]) rfl

private theorem hp235_15_0_2 : HalfPair4 (2 ^ 15 * 3 ^ 0 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 1, 2, 1, 3, 3, 2, 2, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 4, 3, 1, 3, 1, 4, 4, 4]) rfl

private theorem hp235_16_1_0 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 4, 2, 4, 1, 4, 1, 1, 3]) (v := [1, 2, 2, 2, 1, 3, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 3, 1]) rfl

private theorem hp235_5_1_12 : HalfPair4 (2 ^ 5 * 3 ^ 1 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 3, 3, 2, 2, 1, 2, 1, 2, 1, 1, 4, 2, 1, 4, 4, 3, 1, 3, 1, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 1, 4, 3, 4, 1, 1, 2, 1, 2, 3, 4, 4, 2, 3, 3, 4]) rfl

private theorem hp235_5_4_9 : HalfPair4 (2 ^ 5 * 3 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 1, 3, 2, 3, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2, 1, 3, 3, 1, 2, 1, 1, 4]) (v := [1, 3, 1, 3, 1, 4, 3, 1, 1, 1, 3, 2, 4, 2, 4, 1, 4, 3, 3, 1, 3, 4, 1, 1, 2, 1]) rfl

private theorem hp235_5_5_8 : HalfPair4 (2 ^ 5 * 3 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 4, 1, 2, 2, 3, 2, 3, 1, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 3, 1, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 4, 4, 1, 3, 1, 1, 1, 3, 2, 4, 3, 1, 3, 1, 4, 1, 1, 3, 1, 1, 3, 2, 4]) rfl

private theorem hp235_5_8_5 : HalfPair4 (2 ^ 5 * 3 ^ 8 * 5 ^ 5) :=
  hp235_3_4_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_5_9_4 : HalfPair4 (2 ^ 5 * 3 ^ 9 * 5 ^ 4) :=
  hp235_3_4_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_5_12_1 : HalfPair4 (2 ^ 5 * 3 ^ 12 * 5 ^ 1) :=
  hp235_3_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_6_0_12 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 12) :=
  hp235_2_0_6.cone235_mul_four rfl rfl rfl

private theorem hp235_6_4_8 : HalfPair4 (2 ^ 6 * 3 ^ 4 * 5 ^ 8) :=
  hp235_2_2_4.cone235_mul_four rfl rfl rfl

private theorem hp235_6_8_4 : HalfPair4 (2 ^ 6 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 1, 3, 2, 3, 1, 2, 1, 3, 2, 1, 3, 4, 1, 3, 3, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 4, 3, 1, 1, 1, 3, 3, 3, 1, 2, 3, 1, 4, 3, 1, 3, 4]) rfl

private theorem hp235_6_12_0 : HalfPair4 (2 ^ 6 * 3 ^ 12 * 5 ^ 0) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 4, 3, 1, 1, 1, 2, 1, 4, 3, 1, 2, 1, 4, 3, 1, 4]) (v := [1, 3, 1, 4, 4, 1, 3, 2, 4, 4, 1, 3, 3, 3, 4, 2, 2, 1]) rfl

private theorem hp235_7_0_11 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 11) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 2, 3, 4, 3, 4, 1, 1, 1, 3, 3, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1]) (v := [1, 3, 3, 4, 1, 3, 1, 3, 1, 4, 3, 2, 3, 1, 2, 1, 3, 4, 3, 2, 3, 3, 1, 3]) rfl

private theorem hp235_7_1_10 : HalfPair4 (2 ^ 7 * 3 ^ 1 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 4, 1, 3, 1, 2, 4, 1, 1, 3, 2, 3, 1, 1, 3, 1, 3, 1, 2, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 3, 2, 1, 2, 1, 1, 3, 1, 1, 1, 3, 1, 1, 3, 4, 4, 1, 1, 3]) rfl

private theorem hp235_7_2_9 : HalfPair4 (2 ^ 7 * 3 ^ 2 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 2, 3, 1, 2, 3, 1, 1, 1, 2, 1, 4, 4, 1, 1, 2, 1, 2, 3, 2, 3]) (v := [1, 3, 1, 1, 4, 3, 2, 1, 3, 2, 1, 3, 2, 4, 4, 1, 2, 1, 1, 4, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp235_7_3_8 : HalfPair4 (2 ^ 7 * 3 ^ 3 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 4, 2, 1, 2, 2, 3, 4, 1, 2, 1, 2, 3, 4, 1, 1, 3, 1, 2, 4]) (v := [1, 2, 1, 1, 3, 2, 2, 1, 2, 4, 1, 3, 1, 4, 4, 2, 1, 4, 3, 1, 1, 3, 2, 1, 2, 1]) rfl

private theorem hp235_7_8_3 : HalfPair4 (2 ^ 7 * 3 ^ 8 * 5 ^ 3) :=
  hp235_4_4_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_9_2 : HalfPair4 (2 ^ 7 * 3 ^ 9 * 5 ^ 2) :=
  hp235_4_4_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_7_10_1 : HalfPair4 (2 ^ 7 * 3 ^ 10 * 5 ^ 1) :=
  hp235_4_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_11_0 : HalfPair4 (2 ^ 7 * 3 ^ 11 * 5 ^ 0) :=
  hp235_4_5_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_8_0_10 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 3, 2, 3, 4, 1, 4, 3, 3, 4, 4, 3, 2, 2, 2, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1, 4, 3, 4, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4]) rfl

private theorem hp235_8_2_8 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 3, 1, 1, 3, 1, 1, 2, 1, 4, 3, 2, 3]) (v := [1, 3, 2, 4, 1, 4, 1, 4, 3, 4, 1, 3, 1, 1, 3, 1, 1, 4, 4, 1, 3, 1, 3, 1]) rfl

private theorem hp235_8_8_2 : HalfPair4 (2 ^ 8 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 2, 1, 3, 3, 2, 2, 2, 2, 1, 4, 4, 2, 4]) (v := [1, 2, 1, 3, 4, 1, 4, 3, 1, 3, 1, 4, 1, 4, 4, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_8_10_0 : HalfPair4 (2 ^ 8 * 3 ^ 10 * 5 ^ 0) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 1, 1, 4, 1, 3, 4, 1, 2, 1, 3, 3, 4]) (v := [1, 3, 1, 3, 1, 3, 4, 1, 1, 2, 2, 4, 3, 3, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp235_9_0_9 : HalfPair4 (2 ^ 9 * 3 ^ 0 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 1, 2, 1, 1, 3, 2, 3, 2, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 3, 2, 1, 3]) (v := [1, 2, 2, 3, 2, 4, 1, 1, 3, 1, 3, 1, 2, 4, 2, 4, 1, 4, 2, 3, 1, 2, 3, 1]) rfl

private theorem hp235_9_1_8 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 1, 3, 4, 1, 2, 1, 3, 1, 2, 1, 3, 3, 1, 4, 3, 2, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 3, 1, 4, 4, 4, 4, 3, 1, 3, 4, 1, 3, 1, 4]) rfl

private theorem hp235_9_8_1 : HalfPair4 (2 ^ 9 * 3 ^ 8 * 5 ^ 1) :=
  hp235_5_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_9_0 : HalfPair4 (2 ^ 9 * 3 ^ 9 * 5 ^ 0) :=
  hp235_5_4_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_10_0_8 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 4, 2, 4, 2, 1, 3, 2, 1, 4, 4, 3, 1, 4, 1, 4]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 3, 1, 2, 3, 4, 4, 2, 2, 2, 2, 1]) rfl

private theorem hp235_10_8_0 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 0) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 3, 1, 3, 1, 1, 3, 1, 1, 3, 1, 4, 4]) (v := [1, 3, 1, 4, 1, 4, 1, 3, 2, 3, 1, 1, 3, 1, 1, 3, 4, 1, 2, 1]) rfl

private theorem hp235_11_0_7 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 7) :=
  hp235_6_0_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_1_6 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 6) :=
  hp235_6_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_2_5 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 5) :=
  hp235_6_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_3_4 : HalfPair4 (2 ^ 11 * 3 ^ 3 * 5 ^ 4) :=
  hp235_6_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_4_3 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 3) :=
  hp235_6_2_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_5_2 : HalfPair4 (2 ^ 11 * 3 ^ 5 * 5 ^ 2) :=
  hp235_6_2_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_6_1 : HalfPair4 (2 ^ 11 * 3 ^ 6 * 5 ^ 1) :=
  hp235_6_3_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_7_0 : HalfPair4 (2 ^ 11 * 3 ^ 7 * 5 ^ 0) :=
  hp235_6_3_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_12_0_6 : HalfPair4 (2 ^ 12 * 3 ^ 0 * 5 ^ 6) :=
  hp235_5_0_3.cone235_mul_four rfl rfl rfl

private theorem hp235_12_2_4 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 4) :=
  hp235_5_1_2.cone235_mul_four rfl rfl rfl

private theorem hp235_12_4_2 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 2) :=
  hp235_5_2_1.cone235_mul_four rfl rfl rfl

private theorem hp235_12_6_0 : HalfPair4 (2 ^ 12 * 3 ^ 6 * 5 ^ 0) :=
  hp235_5_3_0.cone235_mul_four rfl rfl rfl

private theorem hp235_13_0_5 : HalfPair4 (2 ^ 13 * 3 ^ 0 * 5 ^ 5) :=
  hp235_7_0_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_1_4 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 4) :=
  hp235_7_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_4_1 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 1) :=
  hp235_7_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_5_0 : HalfPair4 (2 ^ 13 * 3 ^ 5 * 5 ^ 0) :=
  hp235_7_2_0.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_14_0_4 : HalfPair4 (2 ^ 14 * 3 ^ 0 * 5 ^ 4) :=
  hp235_6_0_2.cone235_mul_four rfl rfl rfl

private theorem hp235_14_4_0 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 1, 3, 2, 1, 3, 3, 4, 4, 4]) (v := [1, 2, 2, 3, 4, 3, 1, 2, 3, 1, 2, 1, 2, 1, 3, 1, 2, 1]) rfl

private theorem hp235_15_0_3 : HalfPair4 (2 ^ 15 * 3 ^ 0 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 2, 1, 2, 1, 1, 3, 2, 3, 1, 3, 2, 3]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 2, 4, 1, 1, 3, 1, 3, 2, 3, 1, 3, 1]) rfl

private theorem hp235_16_0_2 : HalfPair4 (2 ^ 16 * 3 ^ 0 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 3, 1, 2, 1, 3, 1, 2, 1, 1, 4, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 3, 4, 4, 4, 4, 1, 1, 2, 1, 3, 4]) rfl

private theorem hp235_16_2_0 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 4, 4, 4, 3, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 2, 1, 3]) rfl

private theorem hp235_17_1_0 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 3, 1, 2, 1, 2, 2, 2, 1, 4, 4]) (v := [1, 2, 1, 1, 1, 2, 2, 3, 3, 4, 1, 4, 4, 1, 2, 1]) rfl

private theorem hp235_5_2_12 : HalfPair4 (2 ^ 5 * 3 ^ 2 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 4, 3, 2, 2, 1, 1, 4, 2, 3, 1, 1, 1, 4, 3, 3, 4, 1, 1, 4, 3, 2, 1, 3]) (v := [1, 2, 1, 1, 4, 4, 1, 3, 1, 4, 1, 1, 2, 1, 1, 1, 3, 2, 3, 4, 1, 2, 1, 2, 1, 1, 3, 4, 1, 2, 3, 1]) rfl

private theorem hp235_5_4_10 : HalfPair4 (2 ^ 5 * 3 ^ 4 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 4, 3, 2, 3, 3, 1, 3, 1, 4, 2, 3, 2, 4, 4, 3, 1, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 4, 1, 3, 1, 3, 1, 3, 3, 2, 2, 1, 1, 1, 3, 1, 3, 4, 4, 2, 3, 2, 3, 1]) rfl

private theorem hp235_5_6_8 : HalfPair4 (2 ^ 5 * 3 ^ 6 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2, 4, 4, 3, 1, 2, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 4, 1, 4, 3, 4, 2, 4, 1, 4, 2, 1, 2, 1, 3, 1, 3, 3, 4]) rfl

private theorem hp235_5_8_6 : HalfPair4 (2 ^ 5 * 3 ^ 8 * 5 ^ 6) :=
  hp235_2_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_5_10_4 : HalfPair4 (2 ^ 5 * 3 ^ 10 * 5 ^ 4) :=
  hp235_3_4_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_5_12_2 : HalfPair4 (2 ^ 5 * 3 ^ 12 * 5 ^ 2) :=
  hp235_2_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_6_0_13 : HalfPair4 (2 ^ 6 * 3 ^ 0 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 2, 1, 4, 3, 1, 3, 3, 1, 1, 1, 4, 3, 1, 4, 3, 3, 2, 3, 4, 3, 1]) (v := [1, 2, 2, 4, 3, 1, 4, 4, 1, 3, 3, 1, 3, 2, 3, 4, 2, 2, 1, 2, 1, 3, 1, 3, 1, 3, 1, 3]) rfl

private theorem hp235_6_1_12 : HalfPair4 (2 ^ 6 * 3 ^ 1 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 3, 3, 3, 1, 2, 1, 2, 1, 1, 3, 1, 1, 4, 1, 1, 2, 1, 1, 4, 1, 1, 4, 3, 2, 1, 3]) (v := [1, 2, 2, 3, 1, 3, 1, 2, 1, 3, 3, 4, 1, 1, 3, 1, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 3, 4, 1, 2, 3, 1]) rfl

private theorem hp235_6_4_9 : HalfPair4 (2 ^ 6 * 3 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 1, 3, 1, 2, 1, 2, 1, 2, 1, 3, 1, 4, 3, 1, 3, 3, 3, 1, 1, 4, 2, 4]) (v := [1, 3, 4, 1, 2, 2, 3, 3, 4, 3, 3, 2, 2, 1, 3, 3, 1, 2, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_6_5_8 : HalfPair4 (2 ^ 6 * 3 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 1, 2, 3, 1, 3, 1, 2, 2, 3, 1, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1]) (v := [1, 3, 3, 1, 3, 2, 1, 3, 4, 4, 1, 3, 2, 3, 3, 4, 2, 4, 3, 3, 2, 3]) rfl

private theorem hp235_6_8_5 : HalfPair4 (2 ^ 6 * 3 ^ 8 * 5 ^ 5) :=
  hp235_3_4_2.cone235_mul_five rfl rfl rfl

private theorem hp235_6_9_4 : HalfPair4 (2 ^ 6 * 3 ^ 9 * 5 ^ 4) :=
  hp235_3_4_2.cone235_mul_three rfl rfl rfl

private theorem hp235_6_12_1 : HalfPair4 (2 ^ 6 * 3 ^ 12 * 5 ^ 1) :=
  hp235_3_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_6_13_0 : HalfPair4 (2 ^ 6 * 3 ^ 13 * 5 ^ 0) :=
  hp235_3_6_0.cone235_mul_three rfl rfl rfl

private theorem hp235_7_0_12 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 3, 1, 2, 1, 3, 1, 3, 2, 2, 1, 1, 3, 2, 3]) (v := [1, 2, 1, 1, 1, 4, 3, 2, 4, 2, 3, 2, 3, 2, 1, 3, 3, 3, 2, 3, 1, 4, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp235_7_4_8 : HalfPair4 (2 ^ 7 * 3 ^ 4 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 4, 4, 1, 3, 3, 4, 1, 4, 1, 3, 1, 1, 4, 2, 3, 1, 2, 4]) (v := [1, 2, 2, 2, 1, 3, 1, 2, 1, 4, 3, 1, 2, 1, 2, 2, 2, 2, 3, 1, 1, 2, 1, 1, 1, 3, 2, 1, 2, 1]) rfl

private theorem hp235_7_8_4 : HalfPair4 (2 ^ 7 * 3 ^ 8 * 5 ^ 4) :=
  hp235_3_4_2.cone235_mul_two rfl rfl rfl

private theorem hp235_7_12_0 : HalfPair4 (2 ^ 7 * 3 ^ 12 * 5 ^ 0) :=
  hp235_3_6_0.cone235_mul_two rfl rfl rfl

private theorem hp235_8_0_11 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 11) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 4, 3, 1, 1, 4, 3, 1, 2, 1, 3, 1, 2, 1, 4, 3, 1, 2, 3, 2, 2, 1, 1, 3, 1]) (v := [1, 3, 1, 4, 4, 1, 3, 1, 1, 2, 1, 3, 4, 4, 4, 4, 1, 3, 2, 1, 3, 1, 4, 1, 1, 3]) rfl

private theorem hp235_8_1_10 : HalfPair4 (2 ^ 8 * 3 ^ 1 * 5 ^ 10) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 3, 4, 2, 1, 2, 2, 3, 2, 4, 2, 4, 1, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1]) (v := [1, 3, 4, 1, 2, 1, 2, 1, 2, 1, 2, 4, 1, 3, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 4, 2, 1, 3, 2, 4]) rfl

private theorem hp235_8_2_9 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 2, 4, 4, 4, 3, 3, 1, 2, 1, 4, 3, 1, 1, 2, 1, 2, 4, 2, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 3, 3, 4, 1, 1, 4, 2, 1, 2, 1, 1, 1, 3, 1, 1, 3]) rfl

private theorem hp235_8_3_8 : HalfPair4 (2 ^ 8 * 3 ^ 3 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 2, 3, 2, 3, 4, 1, 3, 3, 2, 4, 4, 3, 1, 4, 1, 4]) (v := [1, 2, 1, 1, 1, 4, 3, 1, 3, 1, 1, 1, 4, 3, 3, 1, 3, 1, 3, 4, 4, 2, 2, 2, 2, 1]) rfl

private theorem hp235_8_8_3 : HalfPair4 (2 ^ 8 * 3 ^ 8 * 5 ^ 3) :=
  hp235_4_4_1.cone235_mul_five rfl rfl rfl

private theorem hp235_8_9_2 : HalfPair4 (2 ^ 8 * 3 ^ 9 * 5 ^ 2) :=
  hp235_4_4_1.cone235_mul_three rfl rfl rfl

private theorem hp235_8_10_1 : HalfPair4 (2 ^ 8 * 3 ^ 10 * 5 ^ 1) :=
  hp235_4_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_8_11_0 : HalfPair4 (2 ^ 8 * 3 ^ 11 * 5 ^ 0) :=
  hp235_4_5_0.cone235_mul_three rfl rfl rfl

private theorem hp235_9_0_10 : HalfPair4 (2 ^ 9 * 3 ^ 0 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 4, 3, 2, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1, 1, 3, 1, 4, 3, 1, 2, 1, 3, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 3, 1, 4, 2, 4, 1, 1, 3, 4, 1, 3, 3, 3, 2, 3]) rfl

private theorem hp235_9_2_8 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 4, 1, 2, 3, 1, 3, 1, 2, 1, 4, 3, 1, 1, 4, 2, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 4, 4, 3, 2, 1, 3, 4, 4, 4, 1, 3, 1, 1, 2, 1, 1, 1, 3, 2, 1, 3]) rfl

private theorem hp235_9_8_2 : HalfPair4 (2 ^ 9 * 3 ^ 8 * 5 ^ 2) :=
  hp235_4_4_1.cone235_mul_two rfl rfl rfl

private theorem hp235_9_10_0 : HalfPair4 (2 ^ 9 * 3 ^ 10 * 5 ^ 0) :=
  hp235_4_5_0.cone235_mul_two rfl rfl rfl

private theorem hp235_10_0_9 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 1, 1, 2, 1, 1, 4, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 1, 2, 1, 4, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 1, 4, 1, 1, 2, 1, 2, 4, 1, 3, 1, 1, 4, 3, 4, 4, 1, 3]) rfl

private theorem hp235_10_1_8 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 1, 2, 1, 3, 3, 2, 2, 1, 2, 1, 2, 1, 2, 3, 1, 1, 3, 2, 2, 2, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 4, 3, 1, 3, 1, 4, 3, 4, 2, 1, 3, 1, 1, 3, 1, 4, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp235_10_8_1 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 1) :=
  hp235_5_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_10_9_0 : HalfPair4 (2 ^ 10 * 3 ^ 9 * 5 ^ 0) :=
  hp235_5_4_0.cone235_mul_three rfl rfl rfl

private theorem hp235_11_0_8 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 2, 1, 2, 1, 3, 1, 3, 4, 1, 2, 1, 4, 3, 1, 3, 1, 3, 3, 1]) (v := [1, 3, 1, 3, 1, 3, 4, 3, 3, 2, 4, 3, 3, 3, 4, 2, 3, 3, 1, 3]) rfl

private theorem hp235_11_8_0 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 0) :=
  hp235_5_4_0.cone235_mul_two rfl rfl rfl

private theorem hp235_12_0_7 : HalfPair4 (2 ^ 12 * 3 ^ 0 * 5 ^ 7) :=
  hp235_6_0_3.cone235_mul_five rfl rfl rfl

private theorem hp235_12_1_6 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 6) :=
  hp235_6_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_12_2_5 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 5) :=
  hp235_6_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_12_3_4 : HalfPair4 (2 ^ 12 * 3 ^ 3 * 5 ^ 4) :=
  hp235_6_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_12_4_3 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 3) :=
  hp235_6_2_1.cone235_mul_five rfl rfl rfl

private theorem hp235_12_5_2 : HalfPair4 (2 ^ 12 * 3 ^ 5 * 5 ^ 2) :=
  hp235_6_2_1.cone235_mul_three rfl rfl rfl

private theorem hp235_12_6_1 : HalfPair4 (2 ^ 12 * 3 ^ 6 * 5 ^ 1) :=
  hp235_6_3_0.cone235_mul_five rfl rfl rfl

private theorem hp235_12_7_0 : HalfPair4 (2 ^ 12 * 3 ^ 7 * 5 ^ 0) :=
  hp235_6_3_0.cone235_mul_three rfl rfl rfl

private theorem hp235_13_0_6 : HalfPair4 (2 ^ 13 * 3 ^ 0 * 5 ^ 6) :=
  hp235_6_0_3.cone235_mul_two rfl rfl rfl

private theorem hp235_13_2_4 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 4) :=
  hp235_6_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_13_4_2 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 2) :=
  hp235_6_2_1.cone235_mul_two rfl rfl rfl

private theorem hp235_13_6_0 : HalfPair4 (2 ^ 13 * 3 ^ 6 * 5 ^ 0) :=
  hp235_6_3_0.cone235_mul_two rfl rfl rfl

private theorem hp235_14_0_5 : HalfPair4 (2 ^ 14 * 3 ^ 0 * 5 ^ 5) :=
  hp235_7_0_2.cone235_mul_five rfl rfl rfl

private theorem hp235_14_1_4 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 4) :=
  hp235_7_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_14_4_1 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 1) :=
  hp235_7_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_14_5_0 : HalfPair4 (2 ^ 14 * 3 ^ 5 * 5 ^ 0) :=
  hp235_7_2_0.cone235_mul_three rfl rfl rfl

private theorem hp235_15_0_4 : HalfPair4 (2 ^ 15 * 3 ^ 0 * 5 ^ 4) :=
  hp235_7_0_2.cone235_mul_two rfl rfl rfl

private theorem hp235_15_4_0 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 0) :=
  hp235_7_2_0.cone235_mul_two rfl rfl rfl

private theorem hp235_16_0_3 : HalfPair4 (2 ^ 16 * 3 ^ 0 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 2, 1, 3, 1, 3, 4, 1, 2, 3, 1, 2, 1, 2, 1]) (v := [1, 3, 1, 1, 4, 3, 3, 3, 2, 4, 3, 2, 1, 3, 3, 4]) rfl

private theorem hp235_16_1_2 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 3, 2, 1, 2, 1, 1, 3, 1, 1, 3, 4, 2, 2, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 4, 1, 1, 3, 1, 1, 4, 3, 1, 4]) rfl

private theorem hp235_17_0_2 : HalfPair4 (2 ^ 17 * 3 ^ 0 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 3, 2, 3, 4, 2, 3, 1, 1, 2, 1, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 1, 1, 1, 4, 3, 1, 3, 1, 1, 4, 1, 1, 3]) rfl

private theorem hp235_18_1_0 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 0) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 4, 4, 3, 1, 3, 2, 2, 1, 1, 4]) (v := [1, 2, 2, 3, 1, 3, 4, 4, 2, 3, 1, 4, 1, 1, 2, 1]) rfl

private theorem hp235_6_2_12 : HalfPair4 (2 ^ 6 * 3 ^ 2 * 5 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 3, 1, 3, 4, 2, 1, 2, 1, 2, 1, 3, 4, 1, 3, 2, 1, 3]) (v := [1, 3, 1, 4, 1, 4, 1, 4, 1, 4, 1, 4, 1, 1, 3, 3, 1, 2, 1, 2, 4, 3, 3, 1, 4, 3, 1, 2, 3, 1]) rfl

private theorem hp235_6_4_10 : HalfPair4 (2 ^ 6 * 3 ^ 4 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 4, 4, 3, 3, 4, 2, 1, 3, 3, 3, 1, 4, 3, 2, 2, 1, 3, 3, 1]) (v := [1, 2, 2, 4, 3, 1, 3, 4, 4, 1, 2, 1, 2, 1, 2, 3, 1, 2, 1, 3, 4, 1, 3, 1, 4, 3, 1, 3]) rfl

private theorem hp235_6_6_8 : HalfPair4 (2 ^ 6 * 3 ^ 6 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 3, 1, 2, 1, 1, 1, 3, 2, 4, 2, 3, 1, 2, 1, 2, 1, 1, 1, 3, 2, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 4, 3, 1, 3, 4, 2, 3, 1, 1, 1, 2, 1, 1, 1, 3, 3, 4, 2, 3, 1, 1, 1, 3, 2, 4]) rfl

private theorem hp235_6_8_6 : HalfPair4 (2 ^ 6 * 3 ^ 8 * 5 ^ 6) :=
  hp235_2_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_6_10_4 : HalfPair4 (2 ^ 6 * 3 ^ 10 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 3, 3, 1, 2, 3, 2, 2, 2, 2, 1, 3, 4, 2, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 2, 1, 3, 1, 4, 1, 4, 3, 1, 2, 1, 1, 1, 3, 4, 4]) rfl

private theorem hp235_6_12_2 : HalfPair4 (2 ^ 6 * 3 ^ 12 * 5 ^ 2) :=
  hp235_2_6_1.cone235_mul_four rfl rfl rfl

private theorem hp235_7_0_13 : HalfPair4 (2 ^ 7 * 3 ^ 0 * 5 ^ 13) :=
  by simpa using halfPair4_cone5_ge20 (a := 7) (b := 13) (by decide) (by decide) (by decide)

private theorem hp235_7_1_12 : HalfPair4 (2 ^ 7 * 3 ^ 1 * 5 ^ 12) :=
  hp235_4_0_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_7_4_9 : HalfPair4 (2 ^ 7 * 3 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 2, 3, 2, 3, 1, 3, 4, 4, 4, 1, 4, 4, 1, 1, 4, 3, 3, 3, 1]) (v := [1, 2, 1, 3, 4, 2, 1, 3, 1, 3, 2, 4, 4, 4, 3, 4, 1, 2, 1, 1, 3, 4, 1, 2, 1, 3]) rfl

private theorem hp235_7_5_8 : HalfPair4 (2 ^ 7 * 3 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 1, 3, 1, 2, 2, 3, 3, 1, 3, 3, 1, 2, 1, 4, 4, 4, 3, 1, 2, 4]) (v := [1, 2, 2, 4, 3, 4, 4, 1, 3, 1, 3, 3, 1, 3, 4, 4, 1, 2, 1, 3, 1, 3, 2, 1, 2, 1]) rfl

private theorem hp235_7_8_5 : HalfPair4 (2 ^ 7 * 3 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 1, 4, 3, 3, 1, 3, 2, 1, 2, 1, 2, 3, 2, 4, 3, 2, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 3, 4, 1, 3, 3, 1, 2, 4, 2, 1, 3, 1, 3, 4, 1, 2, 3, 1]) rfl

private theorem hp235_7_9_4 : HalfPair4 (2 ^ 7 * 3 ^ 9 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 3, 1, 3, 1, 2, 1, 2, 2, 3, 3, 1, 2, 2, 3, 1, 1, 3, 2, 1, 3, 1, 1, 2, 1]) (v := [1, 3, 2, 3, 2, 3, 3, 4, 1, 3, 1, 3, 4, 1, 3, 1, 1, 3, 1, 2, 3, 1, 1, 4]) rfl

private theorem hp235_7_12_1 : HalfPair4 (2 ^ 7 * 3 ^ 12 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 1, 4, 3, 1, 2, 3, 1, 4, 4, 2, 1, 3, 2, 3, 1, 2, 3, 1]) (v := [1, 3, 2, 1, 3, 4, 1, 3, 2, 1, 3, 4, 1, 2, 1, 2, 3, 1, 1, 1, 3, 2, 1, 3]) rfl

private theorem hp235_7_13_0 : HalfPair4 (2 ^ 7 * 3 ^ 13 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 7) (b := 13) (by decide) (by decide) (by decide)

private theorem hp235_8_0_12 : HalfPair4 (2 ^ 8 * 3 ^ 0 * 5 ^ 12) :=
  by simpa using halfPair4_cone5_ge20 (a := 8) (b := 12) (by decide) (by decide) (by decide)

private theorem hp235_8_4_8 : HalfPair4 (2 ^ 8 * 3 ^ 4 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 1, 4, 2, 1, 2, 1, 4, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 3, 1, 1, 4, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 2, 4, 4, 1, 3, 3, 4, 2, 4, 2, 1, 3, 1, 1, 2, 1, 1, 4]) rfl

private theorem hp235_8_8_4 : HalfPair4 (2 ^ 8 * 3 ^ 8 * 5 ^ 4) :=
  hp235_3_4_2.cone235_mul_four rfl rfl rfl

private theorem hp235_8_12_0 : HalfPair4 (2 ^ 8 * 3 ^ 12 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 8) (b := 12) (by decide) (by decide) (by decide)

private theorem hp235_9_0_11 : HalfPair4 (2 ^ 9 * 3 ^ 0 * 5 ^ 11) :=
  by simpa using halfPair4_cone5_ge20 (a := 9) (b := 11) (by decide) (by decide) (by decide)

private theorem hp235_9_1_10 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 3, 4, 2, 4, 2, 3, 1, 1, 3, 1, 1, 4, 4, 3, 1, 2, 4, 3, 1, 3]) (v := [1, 2, 1, 2, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 1, 1, 3, 1, 1, 2, 1, 3, 1, 3, 2, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp235_9_2_9 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 4, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 3, 1, 3, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 3, 1]) (v := [1, 3, 2, 1, 2, 1, 4, 4, 3, 4, 3, 3, 1, 3, 3, 1, 1, 4, 1, 4, 1, 1, 3, 1, 1, 3]) rfl

private theorem hp235_9_3_8 : HalfPair4 (2 ^ 9 * 3 ^ 3 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 4, 3, 1, 3, 4, 1, 3, 1, 1, 2, 1, 1, 4, 2, 3, 1, 1, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 2, 2, 1, 3, 3, 1, 4, 3, 1, 1, 4, 1, 1, 2, 1, 1, 1, 3, 2, 3, 1, 1, 3, 1]) rfl

private theorem hp235_9_8_3 : HalfPair4 (2 ^ 9 * 3 ^ 8 * 5 ^ 3) :=
  hp235_5_4_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_9_2 : HalfPair4 (2 ^ 9 * 3 ^ 9 * 5 ^ 2) :=
  hp235_5_4_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_10_1 : HalfPair4 (2 ^ 9 * 3 ^ 10 * 5 ^ 1) :=
  hp235_5_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_11_0 : HalfPair4 (2 ^ 9 * 3 ^ 11 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 9) (b := 11) (by decide) (by decide) (by decide)

private theorem hp235_10_0_10 : HalfPair4 (2 ^ 10 * 3 ^ 0 * 5 ^ 10) :=
  by simpa using halfPair4_cone5_ge20 (a := 10) (b := 10) (by decide) (by decide) (by decide)

private theorem hp235_10_2_8 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 2, 3, 1, 3, 4, 1, 1, 2, 1, 3, 3, 2, 2, 1, 1, 1, 3, 3, 1, 3]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 1, 1, 3, 3, 1, 2, 1, 1, 4, 3, 1, 3, 1, 4, 2, 3, 1, 3, 3, 1]) rfl

private theorem hp235_10_8_2 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 2) :=
  hp235_4_4_1.cone235_mul_four rfl rfl rfl

private theorem hp235_10_10_0 : HalfPair4 (2 ^ 10 * 3 ^ 10 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 10) (b := 10) (by decide) (by decide) (by decide)

private theorem hp235_11_0_9 : HalfPair4 (2 ^ 11 * 3 ^ 0 * 5 ^ 9) :=
  by simpa using halfPair4_cone5_ge20 (a := 11) (b := 9) (by decide) (by decide) (by decide)

private theorem hp235_11_1_8 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 3, 2, 2, 1, 2, 1, 3, 2, 3, 1, 1, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 3, 1, 4, 3, 3, 1, 1, 1, 3, 2, 4, 4, 3, 2, 2, 2, 2, 1]) rfl

private theorem hp235_11_8_1 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 1) :=
  hp235_6_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_9_0 : HalfPair4 (2 ^ 11 * 3 ^ 9 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 11) (b := 9) (by decide) (by decide) (by decide)

private theorem hp235_12_0_8 : HalfPair4 (2 ^ 12 * 3 ^ 0 * 5 ^ 8) :=
  by simpa using halfPair4_cone5_ge20 (a := 12) (b := 8) (by decide) (by decide) (by decide)

private theorem hp235_12_8_0 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 12) (b := 8) (by decide) (by decide) (by decide)

private theorem hp235_13_0_7 : HalfPair4 (2 ^ 13 * 3 ^ 0 * 5 ^ 7) :=
  by simpa using halfPair4_cone5_ge20 (a := 13) (b := 7) (by decide) (by decide) (by decide)

private theorem hp235_13_1_6 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 6) :=
  hp235_7_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_2_5 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 5) :=
  hp235_7_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_3_4 : HalfPair4 (2 ^ 13 * 3 ^ 3 * 5 ^ 4) :=
  hp235_7_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_4_3 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 3) :=
  hp235_7_2_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_5_2 : HalfPair4 (2 ^ 13 * 3 ^ 5 * 5 ^ 2) :=
  hp235_7_2_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_6_1 : HalfPair4 (2 ^ 13 * 3 ^ 6 * 5 ^ 1) :=
  hp235_7_3_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_7_0 : HalfPair4 (2 ^ 13 * 3 ^ 7 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 13) (b := 7) (by decide) (by decide) (by decide)

private theorem hp235_14_0_6 : HalfPair4 (2 ^ 14 * 3 ^ 0 * 5 ^ 6) :=
  by simpa using halfPair4_cone5_ge20 (a := 14) (b := 6) (by decide) (by decide) (by decide)

private theorem hp235_14_2_4 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 4) :=
  hp235_6_1_2.cone235_mul_four rfl rfl rfl

private theorem hp235_14_4_2 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 2) :=
  hp235_6_2_1.cone235_mul_four rfl rfl rfl

private theorem hp235_14_6_0 : HalfPair4 (2 ^ 14 * 3 ^ 6 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 14) (b := 6) (by decide) (by decide) (by decide)

private theorem hp235_15_0_5 : HalfPair4 (2 ^ 15 * 3 ^ 0 * 5 ^ 5) :=
  by simpa using halfPair4_cone5_ge20 (a := 15) (b := 5) (by decide) (by decide) (by decide)

private theorem hp235_15_1_4 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 4) :=
  hp235_8_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_4_1 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 1) :=
  hp235_8_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_5_0 : HalfPair4 (2 ^ 15 * 3 ^ 5 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 15) (b := 5) (by decide) (by decide) (by decide)

private theorem hp235_16_0_4 : HalfPair4 (2 ^ 16 * 3 ^ 0 * 5 ^ 4) :=
  by simpa using halfPair4_cone5_ge20 (a := 16) (b := 4) (by decide) (by decide) (by decide)

private theorem hp235_16_4_0 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 16) (b := 4) (by decide) (by decide) (by decide)

private theorem hp235_17_0_3 : HalfPair4 (2 ^ 17 * 3 ^ 0 * 5 ^ 3) :=
  by simpa using halfPair4_cone5_ge20 (a := 17) (b := 3) (by decide) (by decide) (by decide)

private theorem hp235_17_1_2 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 2) :=
  hp235_9_0_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_2_1 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 1) :=
  hp235_9_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_3_0 : HalfPair4 (2 ^ 17 * 3 ^ 3 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 17) (b := 3) (by decide) (by decide) (by decide)

private theorem hp235_18_0_2 : HalfPair4 (2 ^ 18 * 3 ^ 0 * 5 ^ 2) :=
  by simpa using halfPair4_cone5_ge20 (a := 18) (b := 2) (by decide) (by decide) (by decide)

private theorem hp235_18_2_0 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 18) (b := 2) (by decide) (by decide) (by decide)

private theorem hp235_19_0_1 : HalfPair4 (2 ^ 19 * 3 ^ 0 * 5 ^ 1) :=
  by simpa using halfPair4_cone5_ge20 (a := 19) (b := 1) (by decide) (by decide) (by decide)

private theorem hp235_19_1_0 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 0) :=
  by simpa using halfPair4_cone3_ge20 (a := 19) (b := 1) (by decide) (by decide) (by decide)

private theorem hp235_6_1_14 : HalfPair4 (2 ^ 6 * 3 ^ 1 * 5 ^ 14) :=
  hp235_3_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_6_2_13 : HalfPair4 (2 ^ 6 * 3 ^ 2 * 5 ^ 13) :=
  hp235_3_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_6_3_12 : HalfPair4 (2 ^ 6 * 3 ^ 3 * 5 ^ 12) :=
  hp235_3_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_6_4_11 : HalfPair4 (2 ^ 6 * 3 ^ 4 * 5 ^ 11) :=
  hp235_3_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_6_5_10 : HalfPair4 (2 ^ 6 * 3 ^ 5 * 5 ^ 10) :=
  hp235_3_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_6_6_9 : HalfPair4 (2 ^ 6 * 3 ^ 6 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 3, 4, 2, 3, 3, 4, 2, 1, 2, 1, 4, 3, 1, 2, 3, 1, 1, 4, 1, 4, 1, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 1, 1, 4, 3, 1, 3, 1, 2, 1, 2, 1, 2, 4, 4, 1, 3, 2, 1, 3, 1, 1, 2, 2, 2, 1, 1, 4]) rfl

private theorem hp235_6_7_8 : HalfPair4 (2 ^ 6 * 3 ^ 7 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 4, 1, 2, 1, 2, 1, 3, 3, 4, 1, 3, 1, 1, 4, 4, 3, 1, 4, 3, 1, 1, 1, 2, 1]) (v := [1, 3, 4, 1, 2, 1, 4, 4, 3, 3, 1, 2, 1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 3, 4, 1, 3, 2, 4]) rfl

private theorem hp235_6_8_7 : HalfPair4 (2 ^ 6 * 3 ^ 8 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 4, 4, 1, 3, 2, 3, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 3, 4, 1, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1, 4, 3, 1, 1, 1, 3, 2, 4, 3, 4, 3, 3, 1, 2, 1, 2, 2, 2, 1]) rfl

private theorem hp235_6_9_6 : HalfPair4 (2 ^ 6 * 3 ^ 9 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 3, 3, 3, 2, 3, 2, 1, 3, 4, 3, 1, 1, 3, 1, 3, 1, 2, 1, 1, 3, 1, 3, 3, 1]) (v := [1, 3, 3, 3, 1, 2, 1, 3, 1, 3, 1, 2, 3, 1, 3, 1, 3, 1, 1, 3, 4, 4, 1, 1, 3, 3, 1, 3]) rfl

private theorem hp235_6_10_5 : HalfPair4 (2 ^ 6 * 3 ^ 10 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 3, 1, 3, 4, 2, 1, 2, 1, 2, 1, 4, 3, 3, 1, 2, 1, 1, 1, 3, 2, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 3, 3, 1, 2, 1, 2, 4, 3, 3, 4, 1, 3, 4, 2, 3, 1, 2, 3, 1]) rfl

private theorem hp235_6_11_4 : HalfPair4 (2 ^ 6 * 3 ^ 11 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 3, 3, 3, 2, 2, 1, 2, 4, 2, 1, 3, 2, 4, 3, 1, 3, 1, 1, 3, 1, 1, 3]) (v := [1, 3, 3, 3, 1, 2, 1, 3, 1, 4, 2, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1, 3, 3, 1, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp235_6_12_3 : HalfPair4 (2 ^ 6 * 3 ^ 12 * 5 ^ 3) :=
  hp235_3_6_1.cone235_mul_five rfl rfl rfl

private theorem hp235_6_13_2 : HalfPair4 (2 ^ 6 * 3 ^ 13 * 5 ^ 2) :=
  hp235_3_6_1.cone235_mul_three rfl rfl rfl

private theorem hp235_6_14_1 : HalfPair4 (2 ^ 6 * 3 ^ 14 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 4, 3, 4, 3, 1, 4, 3, 1, 3, 2, 2, 1, 1, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 3, 4, 2, 3, 1, 4, 1, 1, 3, 2, 3, 1]) rfl

private theorem hp235_7_2_12 : HalfPair4 (2 ^ 7 * 3 ^ 2 * 5 ^ 12) :=
  hp235_3_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_7_4_10 : HalfPair4 (2 ^ 7 * 3 ^ 4 * 5 ^ 10) :=
  hp235_3_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_7_6_8 : HalfPair4 (2 ^ 7 * 3 ^ 6 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 4, 2, 3, 2, 2, 1, 1, 1, 3, 1, 3, 1, 1, 3, 1, 2, 4, 1, 3, 2, 3, 1, 1, 3]) (v := [1, 3, 1, 3, 1, 2, 1, 2, 1, 1, 1, 3, 1, 4, 2, 3, 2, 3, 1, 1, 3, 2, 1, 2, 2, 3, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp235_7_8_6 : HalfPair4 (2 ^ 7 * 3 ^ 8 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 3, 2, 2, 2, 3, 1, 3, 1, 1, 3, 2, 2, 1, 1, 4, 1, 3, 1, 1, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 3, 1, 3, 1, 3, 1, 4, 1, 3, 2, 3, 1, 1, 3, 1, 4, 1, 1, 2, 2, 3, 2, 4, 1, 4]) rfl

private theorem hp235_7_10_4 : HalfPair4 (2 ^ 7 * 3 ^ 10 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 1, 4, 2, 3, 1, 3, 3, 1, 3, 1, 2, 2, 2, 1, 1, 4, 1, 1, 2, 1, 3, 4]) (v := [1, 3, 2, 1, 2, 2, 2, 1, 1, 1, 3, 3, 1, 3, 4, 4, 1, 4, 1, 1, 2, 1, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp235_7_12_2 : HalfPair4 (2 ^ 7 * 3 ^ 12 * 5 ^ 2) :=
  hp235_3_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_8_1_12 : HalfPair4 (2 ^ 8 * 3 ^ 1 * 5 ^ 12) :=
  hp235_4_0_6.cone235_mul_three rfl rfl rfl

private theorem hp235_8_4_9 : HalfPair4 (2 ^ 8 * 3 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 3, 4, 1, 1, 3, 2, 4, 3, 1, 1, 2, 1, 1, 1, 3, 4, 3, 4, 1, 2, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 4, 3, 1, 1, 3, 1, 3, 4, 1, 1, 4, 2, 3, 1, 3, 1, 4, 3, 3, 3, 1]) rfl

private theorem hp235_8_5_8 : HalfPair4 (2 ^ 8 * 3 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 3, 3, 3, 4, 1, 1, 1, 2, 1, 3, 1, 4, 4, 3, 4, 3, 2, 3, 1, 1, 2, 1]) (v := [1, 2, 2, 3, 1, 3, 1, 2, 1, 4, 3, 2, 4, 4, 3, 4, 4, 1, 3, 1, 3, 1, 3, 1, 1, 4]) rfl

private theorem hp235_8_8_5 : HalfPair4 (2 ^ 8 * 3 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 4, 4, 3, 2, 2, 1, 3, 4, 2, 3, 2, 2, 1, 3, 3, 1, 1, 4, 2, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 1, 3, 1, 4, 3, 1, 2, 1, 1, 1, 3, 1, 4, 3, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_8_9_4 : HalfPair4 (2 ^ 8 * 3 ^ 9 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 1, 1, 2, 2, 2, 2, 3, 1, 4, 1, 1, 2, 1, 2, 1, 3, 4, 1, 3, 2, 1, 3]) (v := [1, 2, 1, 2, 1, 3, 2, 4, 1, 4, 1, 3, 2, 2, 1, 1, 4, 3, 3, 1, 4, 3, 1, 2, 3, 1]) rfl

private theorem hp235_8_12_1 : HalfPair4 (2 ^ 8 * 3 ^ 12 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 4, 3, 3, 3, 1, 1, 3, 1, 3, 3, 4, 1, 1, 3, 1, 2, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 1, 3, 4, 1, 2, 1, 3, 1, 1, 3, 3, 1, 4, 3, 1, 1, 3, 3, 4]) rfl

private theorem hp235_9_4_8 : HalfPair4 (2 ^ 9 * 3 ^ 4 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 1, 3, 2, 2, 1, 1, 4, 1, 3, 1, 1, 4, 4, 4, 1, 3, 4, 1, 3, 1, 3]) (v := [1, 3, 1, 3, 2, 2, 2, 3, 1, 4, 1, 1, 2, 2, 3, 1, 1, 2, 1, 3, 1, 2, 2, 4, 3, 4, 3, 1]) rfl

private theorem hp235_9_8_4 : HalfPair4 (2 ^ 9 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 3, 2, 2, 1, 3, 1, 2, 1, 2, 3, 1, 1, 4, 2, 4, 1, 3, 2, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 1, 4, 4, 4, 2, 1, 3, 1, 1, 2, 1, 1, 1, 2, 2, 3, 1, 4]) rfl

private theorem hp235_10_1_10 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 10) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 1, 2, 2, 2, 1, 2, 4, 3, 1, 2, 1, 3, 3, 1, 1, 1, 2, 1, 1, 3, 4, 4, 2, 3]) (v := [1, 3, 1, 3, 1, 1, 4, 1, 4, 2, 1, 2, 1, 3, 4, 3, 1, 3, 2, 4, 1, 1, 4, 4, 3, 1, 3, 1]) rfl

private theorem hp235_10_2_9 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 4, 3, 2, 3, 1, 1, 4, 3, 4, 1, 1, 2, 1, 1, 1, 4, 3, 1, 1, 3, 2, 4]) (v := [1, 3, 1, 4, 1, 3, 4, 1, 1, 1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 4, 2, 3, 4, 1, 1, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp235_10_3_8 : HalfPair4 (2 ^ 10 * 3 ^ 3 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 1, 2, 2, 2, 1, 2, 3, 1, 4, 4, 3, 1, 3, 1, 1, 2, 1, 1, 4, 1, 4]) (v := [1, 2, 1, 3, 3, 1, 4, 4, 1, 4, 2, 1, 3, 4, 1, 2, 1, 3, 3, 1, 1, 4, 1, 1, 2, 2, 2, 1]) rfl

private theorem hp235_10_8_3 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 3) :=
  hp235_5_4_1.cone235_mul_five rfl rfl rfl

private theorem hp235_10_9_2 : HalfPair4 (2 ^ 10 * 3 ^ 9 * 5 ^ 2) :=
  hp235_5_4_1.cone235_mul_three rfl rfl rfl

private theorem hp235_10_10_1 : HalfPair4 (2 ^ 10 * 3 ^ 10 * 5 ^ 1) :=
  hp235_5_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_11_2_8 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 4, 1, 1, 2, 1, 4, 3, 1, 1, 3, 1, 2, 1, 2, 1, 4, 3, 1, 1, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 3, 1, 2, 1, 2, 1, 1, 4, 4, 1, 3, 1, 1, 3, 3, 4, 4, 1, 3, 2, 4, 1, 4]) rfl

private theorem hp235_11_8_2 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 2) :=
  hp235_5_4_1.cone235_mul_two rfl rfl rfl

private theorem hp235_12_1_8 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 4, 1, 3, 2, 2, 1, 3, 3, 2, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 3, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 3, 1, 4, 3, 1, 3, 1, 4, 3, 4, 2, 4, 4, 3, 1]) rfl

private theorem hp235_12_8_1 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 1) :=
  hp235_6_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_14_1_6 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 6) :=
  hp235_7_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_14_2_5 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 5) :=
  hp235_7_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_14_3_4 : HalfPair4 (2 ^ 14 * 3 ^ 3 * 5 ^ 4) :=
  hp235_7_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_14_4_3 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 3) :=
  hp235_7_2_1.cone235_mul_five rfl rfl rfl

private theorem hp235_14_5_2 : HalfPair4 (2 ^ 14 * 3 ^ 5 * 5 ^ 2) :=
  hp235_7_2_1.cone235_mul_three rfl rfl rfl

private theorem hp235_14_6_1 : HalfPair4 (2 ^ 14 * 3 ^ 6 * 5 ^ 1) :=
  hp235_7_3_0.cone235_mul_five rfl rfl rfl

private theorem hp235_15_2_4 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 4) :=
  hp235_7_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_15_4_2 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 2) :=
  hp235_7_2_1.cone235_mul_two rfl rfl rfl

private theorem hp235_16_1_4 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 4) :=
  hp235_8_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_16_4_1 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 1) :=
  hp235_8_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_18_1_2 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 2) :=
  hp235_9_0_1.cone235_mul_three rfl rfl rfl

private theorem hp235_18_2_1 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 1) :=
  hp235_9_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_7_1_14 : HalfPair4 (2 ^ 7 * 3 ^ 1 * 5 ^ 14) :=
  hp235_4_0_7.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_7_2_13 : HalfPair4 (2 ^ 7 * 3 ^ 2 * 5 ^ 13) :=
  hp235_4_1_6.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_3_12 : HalfPair4 (2 ^ 7 * 3 ^ 3 * 5 ^ 12) :=
  hp235_4_1_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_7_4_11 : HalfPair4 (2 ^ 7 * 3 ^ 4 * 5 ^ 11) :=
  hp235_4_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_5_10 : HalfPair4 (2 ^ 7 * 3 ^ 5 * 5 ^ 10) :=
  hp235_4_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_7_6_9 : HalfPair4 (2 ^ 7 * 3 ^ 6 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 2, 4, 2, 3, 1, 2, 4, 1, 1, 2, 2, 3, 2, 3, 4, 1, 3, 3, 1, 2, 3, 1, 2, 1, 2, 1]) (v := [1, 3, 1, 4, 2, 1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 1, 4, 1, 3, 1, 1, 1, 4, 3, 3, 1, 3, 2, 1, 3, 3, 4]) rfl

private theorem hp235_7_7_8 : HalfPair4 (2 ^ 7 * 3 ^ 7 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 4, 4, 4, 1, 3, 2, 3, 1, 3, 2, 4, 3, 2, 1, 2, 1, 4, 4, 1, 3, 1, 3, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 2, 3, 1, 3, 2, 3, 1, 3, 4, 1, 2, 4, 4, 1, 2, 2, 3, 4, 3, 1]) rfl

private theorem hp235_7_8_7 : HalfPair4 (2 ^ 7 * 3 ^ 8 * 5 ^ 7) :=
  hp235_4_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_9_6 : HalfPair4 (2 ^ 7 * 3 ^ 9 * 5 ^ 6) :=
  hp235_4_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_7_10_5 : HalfPair4 (2 ^ 7 * 3 ^ 10 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 3, 4, 4, 2, 2, 2, 3, 2, 1, 3, 2, 4, 3, 3, 4, 1, 3, 4, 1, 4]) (v := [1, 2, 1, 2, 1, 4, 4, 3, 1, 4, 1, 3, 1, 2, 3, 1, 1, 1, 2, 1, 2, 1, 4, 3, 3, 1, 2, 2, 2, 1]) rfl

private theorem hp235_7_11_4 : HalfPair4 (2 ^ 7 * 3 ^ 11 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 1, 4, 2, 3, 1, 1, 3, 4, 4, 2, 2, 2, 3, 2, 1, 2, 1, 2, 4, 1, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 3, 1, 1, 4, 4, 3, 1, 4, 1, 3, 1, 2, 4, 2, 1, 2, 2, 3]) rfl

private theorem hp235_7_12_3 : HalfPair4 (2 ^ 7 * 3 ^ 12 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 4, 3, 3, 2, 4, 3, 1, 3, 4, 1, 3, 1, 2, 2, 4, 3, 1, 4]) (v := [1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 3, 1, 3, 4, 2, 4, 3, 4, 4, 1, 3, 4, 2, 2, 1]) rfl

private theorem hp235_7_13_2 : HalfPair4 (2 ^ 7 * 3 ^ 13 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 4, 2, 1, 3, 1, 3, 1, 1, 3, 1, 1, 4, 4, 1, 2, 1, 1, 4, 3, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 2, 3, 2, 3, 1, 1, 3, 1, 1, 2, 1, 4, 4, 1, 1, 2, 1, 2, 1, 3]) rfl

private theorem hp235_7_14_1 : HalfPair4 (2 ^ 7 * 3 ^ 14 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 1, 4, 3, 3, 3, 2, 2, 2, 3, 3, 1, 2, 1, 2, 4, 4, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 2, 3, 4, 1, 2, 1, 3, 1, 4, 1, 3, 1, 3, 4, 2, 1, 2, 1, 4, 3, 1, 1, 4]) rfl

private theorem hp235_8_2_12 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 12) :=
  hp235_3_1_6.cone235_mul_four rfl rfl rfl

private theorem hp235_8_4_10 : HalfPair4 (2 ^ 8 * 3 ^ 4 * 5 ^ 10) :=
  hp235_3_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_8_6_8 : HalfPair4 (2 ^ 8 * 3 ^ 6 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 2, 1, 2, 2, 2, 1, 2, 4, 4, 1, 2, 1, 1, 3, 4, 1, 3, 1, 2, 2, 4, 3, 1, 4]) (v := [1, 2, 1, 1, 1, 3, 3, 4, 1, 4, 2, 1, 2, 1, 4, 4, 1, 1, 4, 3, 4, 4, 1, 3, 4, 2, 2, 1]) rfl

private theorem hp235_8_8_6 : HalfPair4 (2 ^ 8 * 3 ^ 8 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 1, 2, 1, 4, 4, 3, 2, 1, 3, 4, 3, 4, 1, 1, 4]) (v := [1, 3, 1, 4, 4, 4, 1, 4, 1, 4, 3, 3, 4, 4, 1, 2, 3, 1, 3, 1, 4, 3, 1, 1, 2, 1]) rfl

private theorem hp235_8_10_4 : HalfPair4 (2 ^ 8 * 3 ^ 10 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 4, 2, 4, 1, 4, 2, 3, 4, 4, 1, 1, 4]) (v := [1, 3, 3, 4, 1, 4, 1, 4, 1, 3, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 4, 4, 3, 1, 1, 2, 1]) rfl

private theorem hp235_8_12_2 : HalfPair4 (2 ^ 8 * 3 ^ 12 * 5 ^ 2) :=
  hp235_3_6_1.cone235_mul_four rfl rfl rfl

private theorem hp235_9_1_12 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 12) :=
  hp235_5_0_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_4_9 : HalfPair4 (2 ^ 9 * 3 ^ 4 * 5 ^ 9) :=
  hp235_5_2_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_5_8 : HalfPair4 (2 ^ 9 * 3 ^ 5 * 5 ^ 8) :=
  hp235_5_2_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_8_5 : HalfPair4 (2 ^ 9 * 3 ^ 8 * 5 ^ 5) :=
  hp235_5_4_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_9_4 : HalfPair4 (2 ^ 9 * 3 ^ 9 * 5 ^ 4) :=
  hp235_5_4_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_12_1 : HalfPair4 (2 ^ 9 * 3 ^ 12 * 5 ^ 1) :=
  hp235_5_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_10_4_8 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 1, 3, 3, 4, 3, 4, 3, 1, 3, 1, 1, 2, 1, 2, 4, 2, 1, 2, 1, 3, 1, 2, 1]) (v := [1, 3, 1, 1, 2, 1, 3, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 3, 1, 1, 4, 2, 1, 2, 1, 2, 4, 4, 4]) rfl

private theorem hp235_10_8_4 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 1, 2, 3, 1, 1, 4, 1, 3, 1, 3, 3, 2, 2, 1, 2, 1, 3, 2, 1, 3, 1, 1, 3]) (v := [1, 3, 3, 4, 2, 1, 3, 1, 1, 2, 2, 3, 3, 1, 3, 1, 4, 3, 3, 1, 2, 3, 1, 1, 3, 1]) rfl

private theorem hp235_11_1_10 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 10) :=
  hp235_6_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_2_9 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 9) :=
  hp235_6_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_3_8 : HalfPair4 (2 ^ 11 * 3 ^ 3 * 5 ^ 8) :=
  hp235_6_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_8_3 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 3) :=
  hp235_6_4_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_9_2 : HalfPair4 (2 ^ 11 * 3 ^ 9 * 5 ^ 2) :=
  hp235_6_4_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_10_1 : HalfPair4 (2 ^ 11 * 3 ^ 10 * 5 ^ 1) :=
  hp235_6_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_12_2_8 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 4, 3, 1, 1, 3, 1, 4, 1, 1, 4, 3, 2, 1, 2, 1, 3, 1, 2, 2, 2, 2, 2, 1]) (v := [1, 2, 2, 2, 1, 2, 3, 4, 1, 1, 3, 2, 2, 1, 1, 3, 4, 1, 2, 4, 4, 4, 1, 4, 1, 4]) rfl

private theorem hp235_12_8_2 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 2) :=
  hp235_5_4_1.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_8 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 1, 2, 1, 2, 1, 2, 2, 3, 1, 3, 1, 2, 1, 2, 1, 2, 1, 4, 3, 4, 4]) (v := [1, 2, 1, 3, 3, 1, 4, 4, 3, 4, 1, 3, 2, 3, 3, 4, 3, 3, 4, 1, 3, 1, 2, 1]) rfl

private theorem hp235_13_8_1 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 1) :=
  hp235_7_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_1_6 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 6) :=
  hp235_8_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_2_5 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 5) :=
  hp235_8_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_3_4 : HalfPair4 (2 ^ 15 * 3 ^ 3 * 5 ^ 4) :=
  hp235_8_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_4_3 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 3) :=
  hp235_8_2_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_5_2 : HalfPair4 (2 ^ 15 * 3 ^ 5 * 5 ^ 2) :=
  hp235_8_2_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_6_1 : HalfPair4 (2 ^ 15 * 3 ^ 6 * 5 ^ 1) :=
  hp235_8_3_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_16_2_4 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 4) :=
  hp235_7_1_2.cone235_mul_four rfl rfl rfl

private theorem hp235_16_4_2 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 2) :=
  hp235_7_2_1.cone235_mul_four rfl rfl rfl

private theorem hp235_17_1_4 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 4) :=
  hp235_9_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_4_1 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 1) :=
  hp235_9_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_1_2 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 2) :=
  hp235_10_0_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_2_1 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 1) :=
  hp235_10_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_8_1_14 : HalfPair4 (2 ^ 8 * 3 ^ 1 * 5 ^ 14) :=
  hp235_4_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_8_2_13 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 13) :=
  hp235_4_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_8_3_12 : HalfPair4 (2 ^ 8 * 3 ^ 3 * 5 ^ 12) :=
  hp235_4_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_8_4_11 : HalfPair4 (2 ^ 8 * 3 ^ 4 * 5 ^ 11) :=
  hp235_4_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_8_5_10 : HalfPair4 (2 ^ 8 * 3 ^ 5 * 5 ^ 10) :=
  hp235_4_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_8_6_9 : HalfPair4 (2 ^ 8 * 3 ^ 6 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 3, 2, 3, 2, 1, 3, 1, 1, 2, 1, 1, 1, 3, 3, 1, 3, 1, 1, 3, 1, 3, 1, 3, 1, 3, 4, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 1, 3, 1, 3, 1, 2, 3, 1, 1, 4, 2, 3, 1, 3, 3, 1, 1, 3, 2, 3, 4, 3, 1, 3, 1, 3]) rfl

private theorem hp235_8_7_8 : HalfPair4 (2 ^ 8 * 3 ^ 7 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 1, 3, 2, 3, 2, 4, 3, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 3, 2, 2, 1, 3, 1, 3, 1, 1, 2, 1]) (v := [1, 3, 4, 1, 2, 2, 3, 1, 3, 1, 1, 1, 2, 1, 3, 4, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 4, 4, 3, 1, 1, 4]) rfl

private theorem hp235_8_8_7 : HalfPair4 (2 ^ 8 * 3 ^ 8 * 5 ^ 7) :=
  hp235_4_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_8_9_6 : HalfPair4 (2 ^ 8 * 3 ^ 9 * 5 ^ 6) :=
  hp235_4_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_8_10_5 : HalfPair4 (2 ^ 8 * 3 ^ 10 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 3, 1, 3, 4, 1, 4, 2, 3, 1, 1, 4]) (v := [1, 2, 1, 2, 1, 3, 1, 4, 1, 4, 1, 4, 1, 4, 1, 4, 3, 1, 3, 3, 1, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp235_8_11_4 : HalfPair4 (2 ^ 8 * 3 ^ 11 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 4, 4, 4, 3, 1, 2, 1, 3, 4, 2, 1, 3, 3, 1, 4, 3, 2, 4, 3, 4]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 1, 2, 1, 3, 4, 3, 1, 2, 1, 2, 3, 1, 3, 3, 4, 1, 1, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp235_8_12_3 : HalfPair4 (2 ^ 8 * 3 ^ 12 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 4, 1, 3, 1, 1, 4, 1, 3, 1, 2, 4, 2, 1, 4, 4, 4, 3, 3, 3, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 3, 1, 1, 2, 2, 3, 2, 1, 2, 1, 2, 3, 4, 4, 4, 1, 2, 1, 3]) rfl

private theorem hp235_8_13_2 : HalfPair4 (2 ^ 8 * 3 ^ 13 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 4, 2, 1, 3, 2, 3, 1, 2, 3, 1, 1, 1, 2, 2, 3, 4, 1, 3, 2, 1, 3]) (v := [1, 2, 2, 3, 4, 1, 2, 1, 2, 3, 1, 1, 1, 3, 2, 1, 3, 2, 4, 1, 3, 1, 4, 3, 1, 2, 3, 1]) rfl

private theorem hp235_8_14_1 : HalfPair4 (2 ^ 8 * 3 ^ 14 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 1, 2, 2, 4, 3, 2, 1, 3, 3, 1, 3, 4, 3, 1, 2, 3, 2, 2, 1, 2, 3, 1]) (v := [1, 2, 1, 4, 4, 1, 3, 4, 1, 2, 3, 1, 3, 3, 1, 3, 1, 3, 2, 1, 3, 1, 4, 2, 1, 3]) rfl

private theorem hp235_9_2_12 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 12) :=
  hp235_4_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_9_4_10 : HalfPair4 (2 ^ 9 * 3 ^ 4 * 5 ^ 10) :=
  hp235_4_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_9_6_8 : HalfPair4 (2 ^ 9 * 3 ^ 6 * 5 ^ 8) :=
  hp235_5_2_4.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_9_8_6 : HalfPair4 (2 ^ 9 * 3 ^ 8 * 5 ^ 6) :=
  hp235_4_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_9_10_4 : HalfPair4 (2 ^ 9 * 3 ^ 10 * 5 ^ 4) :=
  hp235_5_4_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_9_12_2 : HalfPair4 (2 ^ 9 * 3 ^ 12 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 1, 1, 2, 2, 3, 4, 1, 2, 1, 4, 4, 2, 1, 2, 1, 1, 1, 3, 1, 4, 1, 1, 2, 1]) (v := [1, 3, 3, 1, 2, 1, 1, 4, 1, 3, 1, 4, 4, 4, 1, 2, 1, 2, 4, 2, 3, 2, 2, 1, 1, 4]) rfl

private theorem hp235_10_1_12 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 12) :=
  hp235_5_0_6.cone235_mul_three rfl rfl rfl

private theorem hp235_10_4_9 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 9) :=
  hp235_5_2_4.cone235_mul_five rfl rfl rfl

private theorem hp235_10_5_8 : HalfPair4 (2 ^ 10 * 3 ^ 5 * 5 ^ 8) :=
  hp235_5_2_4.cone235_mul_three rfl rfl rfl

private theorem hp235_10_8_5 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 5) :=
  hp235_5_4_2.cone235_mul_five rfl rfl rfl

private theorem hp235_10_9_4 : HalfPair4 (2 ^ 10 * 3 ^ 9 * 5 ^ 4) :=
  hp235_5_4_2.cone235_mul_three rfl rfl rfl

private theorem hp235_10_12_1 : HalfPair4 (2 ^ 10 * 3 ^ 12 * 5 ^ 1) :=
  hp235_5_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_11_4_8 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 8) :=
  hp235_5_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_11_8_4 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 4) :=
  hp235_5_4_2.cone235_mul_two rfl rfl rfl

private theorem hp235_12_1_10 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 10) :=
  hp235_6_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_12_2_9 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 9) :=
  hp235_6_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_12_3_8 : HalfPair4 (2 ^ 12 * 3 ^ 3 * 5 ^ 8) :=
  hp235_6_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_12_8_3 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 3) :=
  hp235_6_4_1.cone235_mul_five rfl rfl rfl

private theorem hp235_12_9_2 : HalfPair4 (2 ^ 12 * 3 ^ 9 * 5 ^ 2) :=
  hp235_6_4_1.cone235_mul_three rfl rfl rfl

private theorem hp235_12_10_1 : HalfPair4 (2 ^ 12 * 3 ^ 10 * 5 ^ 1) :=
  hp235_6_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_13_2_8 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 8) :=
  hp235_6_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_13_8_2 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 2) :=
  hp235_6_4_1.cone235_mul_two rfl rfl rfl

private theorem hp235_14_1_8 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 4, 2, 1, 2, 1, 3, 3, 1, 2, 1, 3, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3]) (v := [1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 4, 3, 1, 3, 3, 3, 1, 2, 4, 2, 4, 2, 4, 3, 3, 1]) rfl

private theorem hp235_14_8_1 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 1) :=
  hp235_7_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_16_1_6 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 6) :=
  hp235_8_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_16_2_5 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 5) :=
  hp235_8_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_16_3_4 : HalfPair4 (2 ^ 16 * 3 ^ 3 * 5 ^ 4) :=
  hp235_8_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_16_4_3 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 3) :=
  hp235_8_2_1.cone235_mul_five rfl rfl rfl

private theorem hp235_16_5_2 : HalfPair4 (2 ^ 16 * 3 ^ 5 * 5 ^ 2) :=
  hp235_8_2_1.cone235_mul_three rfl rfl rfl

private theorem hp235_16_6_1 : HalfPair4 (2 ^ 16 * 3 ^ 6 * 5 ^ 1) :=
  hp235_8_3_0.cone235_mul_five rfl rfl rfl

private theorem hp235_17_2_4 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 4) :=
  hp235_8_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_17_4_2 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 2) :=
  hp235_8_2_1.cone235_mul_two rfl rfl rfl

private theorem hp235_18_1_4 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 4) :=
  hp235_9_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_18_4_1 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 1) :=
  hp235_9_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_20_1_2 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 2) :=
  hp235_10_0_1.cone235_mul_three rfl rfl rfl

private theorem hp235_20_2_1 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 1) :=
  hp235_10_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_7_1_16 : HalfPair4 (2 ^ 7 * 3 ^ 1 * 5 ^ 16) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 4, 3, 2, 2, 2, 3, 3, 1, 2, 1, 3, 3, 2, 2, 2, 2, 1, 2, 4, 2, 1, 2, 1, 1, 4, 4, 4, 1, 1, 3]) (v := [1, 3, 3, 1, 2, 1, 3, 1, 3, 1, 4, 1, 3, 1, 3, 4, 3, 1, 3, 1, 4, 1, 4, 2, 1, 2, 1, 2, 4, 1, 1, 2, 1, 3, 1, 2, 1, 1, 3, 1]) rfl

private theorem hp235_7_16_1 : HalfPair4 (2 ^ 7 * 3 ^ 16 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 4, 1, 4, 1, 3, 1, 1, 4, 4, 1, 3, 2, 4, 1, 1, 4, 4, 3, 1, 4, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 2, 2, 2, 3, 1, 1, 2, 1, 4, 3, 1, 1, 1, 2, 1, 1, 3, 4, 4, 2, 2, 1, 1, 4]) rfl

private theorem hp235_9_1_14 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 14) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 3, 4, 2, 2, 2, 2, 1, 1, 4, 2, 4, 3, 3, 1, 2, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 4, 2, 1, 3]) (v := [1, 3, 1, 3, 1, 1, 1, 4, 3, 1, 4, 1, 4, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3, 2, 1, 3, 3, 4, 2, 4, 2, 1, 2, 1, 2, 3, 1]) rfl

private theorem hp235_9_2_13 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 4, 2, 3, 1, 3, 4, 1, 4, 4, 3, 1, 2, 4, 1, 4, 3, 1, 2, 1, 1, 3, 4, 2, 3, 1, 4]) (v := [1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 1, 3, 1, 3, 2, 1, 2, 2, 2, 1, 3, 4, 1, 1, 4, 3, 1, 3, 2, 2, 1]) rfl

private theorem hp235_9_3_12 : HalfPair4 (2 ^ 9 * 3 ^ 3 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 4, 3, 2, 3, 4, 1, 3, 2, 1, 2, 1, 4, 3, 1, 4, 4, 2, 3, 4, 1, 2, 4, 2, 3, 1, 3, 4]) (v := [1, 2, 1, 3, 1, 3, 1, 3, 1, 4, 3, 1, 2, 4, 4, 1, 3, 4, 1, 2, 1, 1, 1, 4, 3, 2, 1, 2, 1, 1, 1, 3, 3, 1, 2, 1]) rfl

private theorem hp235_9_4_11 : HalfPair4 (2 ^ 9 * 3 ^ 4 * 5 ^ 11) :=
  hp235_5_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_5_10 : HalfPair4 (2 ^ 9 * 3 ^ 5 * 5 ^ 10) :=
  hp235_5_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_6_9 : HalfPair4 (2 ^ 9 * 3 ^ 6 * 5 ^ 9) :=
  hp235_5_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_7_8 : HalfPair4 (2 ^ 9 * 3 ^ 7 * 5 ^ 8) :=
  hp235_5_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_8_7 : HalfPair4 (2 ^ 9 * 3 ^ 8 * 5 ^ 7) :=
  hp235_5_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_9_6 : HalfPair4 (2 ^ 9 * 3 ^ 9 * 5 ^ 6) :=
  hp235_5_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_10_5 : HalfPair4 (2 ^ 9 * 3 ^ 10 * 5 ^ 5) :=
  hp235_5_5_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_11_4 : HalfPair4 (2 ^ 9 * 3 ^ 11 * 5 ^ 4) :=
  hp235_5_5_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_12_3 : HalfPair4 (2 ^ 9 * 3 ^ 12 * 5 ^ 3) :=
  hp235_5_6_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_13_2 : HalfPair4 (2 ^ 9 * 3 ^ 13 * 5 ^ 2) :=
  hp235_5_6_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_14_1 : HalfPair4 (2 ^ 9 * 3 ^ 14 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 3, 4, 4, 1, 2, 1, 2, 1, 3, 4, 4, 1, 1, 2, 1, 2, 3, 4, 1, 2, 1, 2, 1, 1, 4]) (v := [1, 2, 1, 2, 1, 2, 1, 4, 4, 3, 3, 1, 3, 1, 2, 1, 1, 4, 2, 1, 4, 3, 3, 4, 1, 1, 2, 1]) rfl

private theorem hp235_10_2_12 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 12) :=
  hp235_4_1_6.cone235_mul_four rfl rfl rfl

private theorem hp235_10_4_10 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 10) :=
  hp235_4_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_10_6_8 : HalfPair4 (2 ^ 10 * 3 ^ 6 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 4, 4, 1, 2, 1, 1, 1, 4, 3, 2, 4, 1, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 3, 2, 3, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 4, 4, 2, 3, 4, 1, 1, 1, 2, 1, 1, 4, 2, 3, 1, 1, 4, 2, 3, 1, 1, 1, 3]) rfl

private theorem hp235_10_8_6 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 6) :=
  hp235_4_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_10_10_4 : HalfPair4 (2 ^ 10 * 3 ^ 10 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 3, 3, 2, 3, 1, 1, 3, 2, 3, 1, 3, 1, 3, 3, 1, 3, 4, 4, 3, 1, 2, 1]) (v := [1, 2, 1, 3, 3, 1, 2, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3, 4, 3, 1, 3, 3, 1, 3, 1, 2, 1, 3, 4]) rfl

private theorem hp235_10_12_2 : HalfPair4 (2 ^ 10 * 3 ^ 12 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 1, 2, 2, 2, 2, 2, 1, 1, 4, 1, 4, 1, 4, 1, 1, 3, 1, 1, 3, 2, 1, 3, 1, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 4, 1, 4, 1, 4, 1, 1, 2, 2, 2, 2, 2, 1, 1, 3, 1, 1, 3, 1, 2, 3, 2, 2, 1]) rfl

private theorem hp235_11_1_12 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 12) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 1, 4, 2, 3, 2, 3, 2, 3, 1, 2, 3, 4, 1, 1, 1, 4, 3, 2, 3, 2, 3, 1, 1, 3, 1, 4]) (v := [1, 3, 3, 1, 2, 2, 2, 1, 1, 1, 3, 1, 3, 1, 1, 1, 3, 2, 1, 4, 3, 2, 3, 4, 1, 1, 1, 3, 1, 3, 1, 1, 3, 2, 2, 1]) rfl

private theorem hp235_11_4_9 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 3, 1, 2, 1, 2, 1, 4, 4, 1, 4, 2, 1, 4, 3, 1, 1, 3, 1, 1, 2, 2, 3, 2, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 3, 4, 4, 1, 2, 2, 2, 1, 2, 3, 4, 1, 1, 3, 1, 1, 4, 1, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp235_11_5_8 : HalfPair4 (2 ^ 11 * 3 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 3, 3, 2, 2, 1, 2, 1, 2, 1, 1, 3, 1, 1, 3, 1, 4, 4, 4, 4, 1, 3, 1, 1, 3, 1]) (v := [1, 3, 1, 3, 2, 2, 1, 2, 1, 3, 1, 4, 3, 4, 1, 1, 3, 1, 1, 3, 4, 1, 2, 1, 3, 1, 2, 2, 3, 1, 1, 3]) rfl

private theorem hp235_11_8_5 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 5) :=
  hp235_6_4_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_9_4 : HalfPair4 (2 ^ 11 * 3 ^ 9 * 5 ^ 4) :=
  hp235_6_4_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_12_1 : HalfPair4 (2 ^ 11 * 3 ^ 12 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 3, 2, 1, 3, 1, 1, 2, 1, 4, 3, 1, 2, 1, 3, 1, 4, 1, 4, 4, 1, 3]) (v := [1, 2, 2, 2, 1, 2, 3, 1, 2, 3, 1, 1, 4, 4, 1, 3, 3, 3, 2, 2, 2, 2, 1, 4, 3, 1]) rfl

private theorem hp235_12_4_8 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 8) :=
  hp235_5_2_4.cone235_mul_four rfl rfl rfl

private theorem hp235_12_8_4 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 4) :=
  hp235_5_4_2.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_10 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 10) :=
  hp235_7_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_2_9 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 9) :=
  hp235_7_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_3_8 : HalfPair4 (2 ^ 13 * 3 ^ 3 * 5 ^ 8) :=
  hp235_7_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_8_3 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 2, 2, 2, 2, 1, 2, 3, 1, 2, 1, 2, 2, 3, 3, 3, 1, 2, 3, 1, 2, 1, 3]) (v := [1, 3, 4, 1, 3, 1, 4, 1, 4, 2, 1, 3, 3, 4, 1, 3, 1, 2, 1, 3, 2, 1, 3, 3, 3, 1]) rfl

private theorem hp235_13_9_2 : HalfPair4 (2 ^ 13 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 4, 1, 3, 1, 3, 3, 2, 2, 1, 4, 4, 1, 3, 1, 1, 1, 2, 1, 2, 3, 1]) (v := [1, 2, 2, 3, 4, 1, 2, 2, 3, 3, 1, 3, 1, 4, 4, 1, 2, 2, 3, 2, 4, 2, 1, 3]) rfl

private theorem hp235_13_10_1 : HalfPair4 (2 ^ 13 * 3 ^ 10 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 4, 3, 2, 2, 1, 1, 3, 2, 3, 1, 1, 3, 3, 1, 2, 1, 2, 1, 2, 1, 1, 4]) (v := [1, 3, 1, 1, 2, 1, 3, 1, 3, 1, 4, 1, 1, 3, 1, 3, 1, 1, 3, 1, 3, 4, 3, 4, 1, 1, 2, 1]) rfl

private theorem hp235_14_2_8 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 8) :=
  hp235_6_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_14_8_2 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 2) :=
  hp235_6_4_1.cone235_mul_four rfl rfl rfl

private theorem hp235_15_1_8 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 8) :=
  hp235_8_0_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_8_1 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 1) :=
  hp235_8_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_1_6 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 1, 4, 2, 3, 1, 2, 4, 3, 1, 2, 2, 3, 4, 1, 3, 2, 1, 2, 2, 3]) (v := [1, 3, 3, 1, 2, 2, 2, 1, 1, 1, 3, 2, 1, 2, 1, 3, 4, 1, 3, 1, 4, 3, 1, 2, 4, 1, 3, 1]) rfl

private theorem hp235_17_2_5 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 3, 2, 2, 1, 2, 3, 1, 2, 3, 1, 1, 3, 1, 4, 4, 2, 4, 1, 1, 3]) (v := [1, 2, 2, 2, 1, 2, 1, 3, 1, 4, 2, 1, 3, 2, 1, 3, 1, 1, 3, 4, 1, 2, 1, 1, 1, 2, 1, 1, 3, 1]) rfl

private theorem hp235_17_3_4 : HalfPair4 (2 ^ 17 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 3, 4, 2, 1, 2, 1, 2, 1, 3, 1, 4, 1, 4, 1, 1, 3, 1, 3, 1, 2, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 3, 1, 2, 1, 2, 4, 3, 3, 2, 2, 2, 2, 1, 1, 3, 2, 3, 2, 1, 3]) rfl

private theorem hp235_17_4_3 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 2, 2, 2, 2, 1, 3, 4, 3, 1, 2, 1, 1, 4, 3, 4, 2, 4]) (v := [1, 3, 1, 1, 4, 3, 1, 4, 1, 4, 3, 1, 2, 1, 3, 4, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_17_5_2 : HalfPair4 (2 ^ 17 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 4, 4, 3, 2, 1, 3, 2, 1, 2, 1, 3, 3, 2, 3, 1, 1, 3, 3, 1, 3]) (v := [1, 3, 1, 3, 4, 4, 1, 2, 3, 1, 2, 4, 3, 1, 3, 1, 3, 1, 1, 3, 1, 3, 3, 1]) rfl

private theorem hp235_17_6_1 : HalfPair4 (2 ^ 17 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 3, 1, 2, 2, 2, 2, 3, 1, 3, 2, 2, 2, 3, 2, 1, 2, 1, 2, 3, 1]) (v := [1, 3, 1, 4, 4, 4, 1, 4, 1, 3, 2, 3, 1, 4, 1, 3, 1, 2, 4, 2, 1, 3]) rfl

private theorem hp235_18_2_4 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 4) :=
  hp235_8_1_2.cone235_mul_four rfl rfl rfl

private theorem hp235_18_4_2 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 2) :=
  hp235_8_2_1.cone235_mul_four rfl rfl rfl

private theorem hp235_19_1_4 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 4) :=
  hp235_10_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_4_1 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 1) :=
  hp235_10_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_1_2 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 2) :=
  hp235_11_0_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_2_1 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 1) :=
  hp235_11_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_7_2_16 : HalfPair4 (2 ^ 7 * 3 ^ 2 * 5 ^ 16) :=
  hp235_3_1_8.cone235_mul_two rfl rfl rfl

private theorem hp235_7_16_2 : HalfPair4 (2 ^ 7 * 3 ^ 16 * 5 ^ 2) :=
  hp235_3_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_8_1_16 : HalfPair4 (2 ^ 8 * 3 ^ 1 * 5 ^ 16) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 4, 4, 1, 3, 1, 2, 3, 1, 2, 4, 2, 1, 2, 1, 2, 4, 1, 1, 2, 1, 3, 1, 4, 3, 3, 1, 2, 2, 2, 1, 4, 4]) (v := [1, 3, 2, 1, 2, 1, 3, 1, 2, 2, 3, 2, 1, 3, 2, 1, 2, 1, 2, 4, 2, 1, 2, 1, 1, 4, 4, 3, 4, 1, 3, 4, 1, 4, 4, 1, 2, 1]) rfl

private theorem hp235_8_16_1 : HalfPair4 (2 ^ 8 * 3 ^ 16 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 1, 2, 3, 2, 3, 1, 3, 2, 3, 2, 1, 2, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 2, 2, 1]) (v := [1, 3, 3, 4, 2, 1, 3, 1, 3, 2, 3, 1, 3, 1, 2, 4, 2, 4, 1, 4, 1, 3, 1, 2, 1, 3, 1, 4]) rfl

private theorem hp235_10_1_14 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 14) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 4, 4, 2, 3, 1, 2, 3, 1, 1, 3, 2, 2, 2, 3, 2, 1, 3, 2, 4, 3, 1, 2, 1, 1, 1, 4, 3, 3, 3, 1]) (v := [1, 3, 1, 4, 4, 1, 2, 1, 1, 1, 3, 2, 1, 3, 1, 1, 3, 1, 4, 1, 3, 1, 2, 3, 1, 1, 1, 2, 1, 3, 4, 2, 3, 4, 1, 2, 1, 3]) rfl

private theorem hp235_10_2_13 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 4, 2, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 4, 1, 3, 4, 1, 4, 3, 1, 4, 4, 3, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 1, 4, 1, 4, 1, 4, 2, 3, 1, 1, 1, 2, 2, 4, 3, 4, 1, 3, 4, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp235_10_3_12 : HalfPair4 (2 ^ 10 * 3 ^ 3 * 5 ^ 12) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 4, 1, 2, 2, 2, 1, 1, 1, 4, 4, 3, 1, 3, 1, 1, 1, 3, 1, 4, 2, 3, 1, 1, 3, 1, 2, 4, 3, 3, 1]) (v := [1, 3, 3, 1, 2, 1, 4, 4, 1, 4, 2, 3, 4, 4, 2, 3, 2, 3, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 1, 2, 1, 2, 1, 3]) rfl

private theorem hp235_10_4_11 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 11) :=
  hp235_5_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_10_5_10 : HalfPair4 (2 ^ 10 * 3 ^ 5 * 5 ^ 10) :=
  hp235_5_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_10_6_9 : HalfPair4 (2 ^ 10 * 3 ^ 6 * 5 ^ 9) :=
  hp235_5_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_10_7_8 : HalfPair4 (2 ^ 10 * 3 ^ 7 * 5 ^ 8) :=
  hp235_5_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_10_8_7 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 7) :=
  hp235_5_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_10_9_6 : HalfPair4 (2 ^ 10 * 3 ^ 9 * 5 ^ 6) :=
  hp235_5_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_10_10_5 : HalfPair4 (2 ^ 10 * 3 ^ 10 * 5 ^ 5) :=
  hp235_5_5_2.cone235_mul_five rfl rfl rfl

private theorem hp235_10_11_4 : HalfPair4 (2 ^ 10 * 3 ^ 11 * 5 ^ 4) :=
  hp235_5_5_2.cone235_mul_three rfl rfl rfl

private theorem hp235_10_12_3 : HalfPair4 (2 ^ 10 * 3 ^ 12 * 5 ^ 3) :=
  hp235_5_6_1.cone235_mul_five rfl rfl rfl

private theorem hp235_10_13_2 : HalfPair4 (2 ^ 10 * 3 ^ 13 * 5 ^ 2) :=
  hp235_5_6_1.cone235_mul_three rfl rfl rfl

private theorem hp235_10_14_1 : HalfPair4 (2 ^ 10 * 3 ^ 14 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 4, 1, 2, 2, 2, 1, 3, 1, 2, 1, 2, 4, 1, 1, 2, 1, 1, 1, 3, 3, 1, 3, 3, 1, 2, 1]) (v := [1, 3, 2, 1, 2, 1, 4, 4, 1, 4, 4, 4, 2, 1, 2, 1, 1, 4, 2, 3, 1, 3, 3, 1, 3, 4]) rfl

private theorem hp235_11_2_12 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 4, 4, 1, 4, 3, 1, 1, 2, 2, 2, 1, 1, 3, 2, 3]) (v := [1, 2, 1, 3, 3, 1, 4, 4, 1, 4, 1, 4, 1, 4, 1, 4, 3, 1, 2, 1, 4, 3, 4, 1, 1, 4, 1, 4, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp235_11_4_10 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 10) :=
  hp235_5_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_11_6_8 : HalfPair4 (2 ^ 11 * 3 ^ 6 * 5 ^ 8) :=
  hp235_5_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_11_8_6 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 6) :=
  hp235_5_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_11_10_4 : HalfPair4 (2 ^ 11 * 3 ^ 10 * 5 ^ 4) :=
  hp235_5_5_2.cone235_mul_two rfl rfl rfl

private theorem hp235_11_12_2 : HalfPair4 (2 ^ 11 * 3 ^ 12 * 5 ^ 2) :=
  hp235_5_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_12_1_12 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 12) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 3, 3, 1, 3, 3, 4, 2, 1, 3, 1, 4, 1, 3, 1, 1, 4]) (v := [1, 3, 3, 4, 1, 4, 1, 4, 1, 4, 1, 4, 2, 4, 1, 3, 1, 3, 3, 1, 2, 1, 2, 1, 2, 3, 2, 2, 2, 3, 1, 1, 2, 1]) rfl

private theorem hp235_12_4_9 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 3, 1, 2, 2, 2, 1, 3, 1, 3, 2, 1, 2, 2, 3, 2, 3, 4, 1, 3, 3, 1, 3, 3, 2, 2, 1]) (v := [1, 2, 1, 3, 1, 3, 4, 4, 1, 4, 4, 3, 1, 2, 4, 1, 3, 1, 1, 1, 4, 3, 3, 1, 3, 3, 1, 3, 1, 4]) rfl

private theorem hp235_12_5_8 : HalfPair4 (2 ^ 12 * 3 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 1, 3, 2, 3, 2, 3, 1, 4, 1, 1, 3, 1, 4, 1, 3, 4, 1, 1, 4, 1, 3, 1, 1, 1, 3, 1, 3, 1]) (v := [1, 3, 1, 3, 1, 2, 3, 1, 1, 1, 3, 1, 3, 2, 2, 1, 1, 3, 2, 2, 2, 4, 3, 1, 1, 2, 2, 3, 2, 3, 2, 3]) rfl

private theorem hp235_12_8_5 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 5) :=
  hp235_6_4_2.cone235_mul_five rfl rfl rfl

private theorem hp235_12_9_4 : HalfPair4 (2 ^ 12 * 3 ^ 9 * 5 ^ 4) :=
  hp235_6_4_2.cone235_mul_three rfl rfl rfl

private theorem hp235_12_12_1 : HalfPair4 (2 ^ 12 * 3 ^ 12 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 4, 2, 3, 2, 2, 1, 1, 1, 2, 1, 2, 1, 3, 2, 1, 2, 1, 2, 1, 3, 3, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 1, 4, 2, 4, 3, 3, 1, 2, 4, 3, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp235_13_4_8 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 8) :=
  hp235_7_1_4.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_13_8_4 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 4) :=
  hp235_6_4_2.cone235_mul_two rfl rfl rfl

private theorem hp235_14_1_10 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 10) :=
  hp235_7_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_14_2_9 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 9) :=
  hp235_7_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_14_3_8 : HalfPair4 (2 ^ 14 * 3 ^ 3 * 5 ^ 8) :=
  hp235_7_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_14_8_3 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 4, 1, 3, 2, 2, 2, 2, 1, 4, 3, 2, 2, 2, 3, 1, 3, 1, 1, 1, 2, 2, 3]) (v := [1, 3, 1, 3, 1, 1, 1, 2, 2, 3, 1, 4, 1, 4, 4, 1, 3, 1, 4, 1, 3, 2, 3, 2, 4, 1, 3, 1]) rfl

private theorem hp235_14_9_2 : HalfPair4 (2 ^ 14 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 4, 4, 4, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 3, 2, 1, 3, 1, 1, 2, 1, 2, 4, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 4, 4, 1, 4, 3, 4, 2, 3, 1, 2, 3, 1, 1, 4, 2, 1, 2, 2, 3]) rfl

private theorem hp235_14_10_1 : HalfPair4 (2 ^ 14 * 3 ^ 10 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 4, 4, 2, 1, 3, 1, 1, 2, 2, 2, 1, 3, 3, 1, 1, 4, 1, 1, 2, 2, 2, 1]) (v := [1, 2, 1, 4, 3, 1, 3, 1, 2, 1, 2, 3, 1, 1, 4, 1, 4, 3, 1, 3, 1, 1, 2, 1, 1, 4, 1, 4]) rfl

private theorem hp235_15_2_8 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 8) :=
  hp235_7_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_15_8_2 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 1, 3, 2, 3, 2, 2, 1, 3, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 4, 1, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 3, 1, 1, 1, 3, 1, 4, 4, 4, 1, 4, 2, 4, 2, 1, 2, 1, 1, 3, 1]) rfl

private theorem hp235_16_1_8 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 8) :=
  hp235_8_0_4.cone235_mul_three rfl rfl rfl

private theorem hp235_16_8_1 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 1) :=
  hp235_8_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_18_1_6 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 4, 1, 2, 1, 3, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 1, 4, 3, 4, 1, 4, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 4, 4, 3, 1, 3, 3, 4, 3, 4, 4, 3, 4, 1, 4, 3, 4, 1, 1, 4]) rfl

private theorem hp235_18_2_5 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 1, 3, 2, 4, 3, 1, 2, 2, 2, 2, 2, 1, 2, 4, 4, 3, 1, 2, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 3, 4, 1, 4, 1, 4, 2, 1, 2, 1, 3, 1, 3, 3, 3, 1]) rfl

private theorem hp235_18_3_4 : HalfPair4 (2 ^ 18 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 2, 1, 2, 2, 3, 2, 3, 1, 2, 4, 4, 3, 1, 2, 4, 1, 1, 3, 1, 4]) (v := [1, 2, 1, 2, 3, 1, 2, 4, 1, 3, 1, 1, 1, 3, 2, 1, 2, 1, 3, 1, 3, 2, 1, 2, 1, 1, 3, 2, 2, 1]) rfl

private theorem hp235_18_4_3 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 3, 4, 4, 1, 3, 4, 4, 1, 3, 4, 3, 1, 1, 4, 2, 4, 1, 4]) (v := [1, 2, 1, 2, 1, 4, 4, 3, 3, 1, 2, 1, 4, 3, 1, 3, 1, 3, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1]) rfl

private theorem hp235_18_5_2 : HalfPair4 (2 ^ 18 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 3, 2, 3, 1, 2, 1, 2, 1, 2, 4, 3, 3, 1, 1, 3, 4, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 1, 3, 3, 4, 2, 1, 2, 1, 2, 1, 3, 1, 1, 4, 3, 1, 1, 3]) rfl

private theorem hp235_18_6_1 : HalfPair4 (2 ^ 18 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 1, 2, 2, 2, 1, 3, 1, 3, 1, 3, 4, 2, 3, 1, 1, 2, 1, 1, 3, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 4, 1, 4, 4, 3, 2, 4, 3, 1, 3, 1, 1, 4, 1, 1, 3]) rfl

private theorem hp235_19_2_4 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 4) :=
  hp235_10_0_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_19_4_2 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 4, 3, 2, 3, 1, 4, 3, 2, 3, 1, 1, 3, 3, 1, 2, 1, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 3, 4, 1, 1, 1, 3, 4, 1, 3, 1, 3, 1, 1, 3, 1, 3, 4, 1, 1, 3]) rfl

private theorem hp235_20_1_4 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 4) :=
  hp235_10_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_20_4_1 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 1) :=
  hp235_10_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_22_1_2 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 2) :=
  hp235_11_0_1.cone235_mul_three rfl rfl rfl

private theorem hp235_22_2_1 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 1) :=
  hp235_11_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_8_2_16 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 16) :=
  hp235_3_1_8.cone235_mul_four rfl rfl rfl

private theorem hp235_8_16_2 : HalfPair4 (2 ^ 8 * 3 ^ 16 * 5 ^ 2) :=
  hp235_3_8_1.cone235_mul_four rfl rfl rfl

private theorem hp235_9_1_16 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 16) :=
  hp235_5_0_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_16_1 : HalfPair4 (2 ^ 9 * 3 ^ 16 * 5 ^ 1) :=
  hp235_5_8_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_1_14 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 14) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 3, 1, 2, 3, 2, 2, 1, 2, 3, 1, 1, 3, 4, 2, 2, 1, 2, 1, 2, 1, 2, 3, 1, 1, 3, 1, 3, 1, 3, 4, 1, 3]) (v := [1, 2, 2, 2, 1, 3, 1, 3, 2, 1, 3, 1, 4, 2, 1, 3, 1, 1, 4, 3, 1, 4, 3, 4, 2, 1, 3, 1, 1, 3, 4, 3, 1, 4, 3, 1]) rfl

private theorem hp235_11_2_13 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 1, 2, 2, 2, 2, 3, 1, 1, 3, 3, 4, 4, 4, 1, 1, 2, 2, 4, 3, 3, 1, 2, 1, 4, 4, 3, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 4, 1, 4, 1, 3, 1, 1, 3, 1, 2, 1, 2, 1, 3, 1, 2, 1, 1, 4, 1, 3, 4, 1, 3, 4, 4, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp235_11_3_12 : HalfPair4 (2 ^ 11 * 3 ^ 3 * 5 ^ 12) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 4, 3, 2, 2, 2, 2, 2, 3, 1, 1, 2, 1, 3, 1, 2, 1, 2, 3, 4, 1, 2, 1, 2, 1, 3, 4, 3, 1, 3]) (v := [1, 3, 1, 4, 1, 3, 1, 3, 1, 3, 1, 4, 1, 4, 1, 3, 1, 1, 4, 4, 4, 2, 1, 4, 3, 3, 4, 3, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp235_11_4_11 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 11) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 1, 3, 2, 3, 2, 2, 1, 4, 3, 2, 2, 2, 2, 1, 3, 1, 3, 2, 3, 4, 2, 2, 1, 1, 4, 1, 3, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 3, 1, 1, 1, 3, 1, 4, 4, 1, 3, 1, 4, 1, 4, 4, 3, 1, 1, 1, 4, 3, 1, 4, 1, 1, 2, 2, 3]) rfl

private theorem hp235_11_5_10 : HalfPair4 (2 ^ 11 * 3 ^ 5 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 3, 3, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 3, 4, 4, 1, 3, 3, 1, 2, 3, 4, 1, 1, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 2, 1, 3, 1, 4, 2, 4, 2, 4, 3, 1, 4, 4, 3, 3, 1, 3, 2, 1, 4, 3, 2, 3, 1, 1, 4]) rfl

private theorem hp235_11_6_9 : HalfPair4 (2 ^ 11 * 3 ^ 6 * 5 ^ 9) :=
  hp235_6_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_7_8 : HalfPair4 (2 ^ 11 * 3 ^ 7 * 5 ^ 8) :=
  hp235_6_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_8_7 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 7) :=
  hp235_6_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_9_6 : HalfPair4 (2 ^ 11 * 3 ^ 9 * 5 ^ 6) :=
  hp235_6_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_10_5 : HalfPair4 (2 ^ 11 * 3 ^ 10 * 5 ^ 5) :=
  hp235_6_5_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_11_4 : HalfPair4 (2 ^ 11 * 3 ^ 11 * 5 ^ 4) :=
  hp235_6_5_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_12_3 : HalfPair4 (2 ^ 11 * 3 ^ 12 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 3, 4, 2, 1, 3, 1, 4, 1, 1, 3, 3, 1, 4, 4, 3, 2, 3, 4, 1, 3, 1, 3]) (v := [1, 2, 1, 4, 3, 1, 2, 1, 2, 1, 2, 3, 2, 2, 1, 1, 3, 1, 3, 3, 4, 4, 1, 1, 1, 4, 3, 4, 3, 1]) rfl

private theorem hp235_11_13_2 : HalfPair4 (2 ^ 11 * 3 ^ 13 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 4, 1, 2, 3, 2, 2, 1, 1, 1, 2, 1, 3, 1, 2, 1, 4, 4, 1, 4, 1, 1, 4, 3, 1, 3, 1]) (v := [1, 3, 3, 1, 4, 3, 2, 1, 3, 1, 4, 2, 4, 4, 4, 4, 1, 2, 2, 2, 1, 1, 3, 4, 2, 3]) rfl

private theorem hp235_11_14_1 : HalfPair4 (2 ^ 11 * 3 ^ 14 * 5 ^ 1) :=
  hp235_6_7_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_12_2_12 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 4, 3, 2, 2, 2, 3, 2, 3, 1, 1, 1, 4, 3, 4, 4, 2, 1, 2, 1, 1, 1, 3, 1, 4, 3, 3, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 4, 1, 3, 1, 4, 1, 3, 1, 1, 1, 3, 2, 3, 4, 1, 3, 1, 2, 1, 2, 4, 2, 3, 2, 2, 1, 2, 1, 3]) rfl

private theorem hp235_12_4_10 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 10) :=
  hp235_5_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_12_6_8 : HalfPair4 (2 ^ 12 * 3 ^ 6 * 5 ^ 8) :=
  hp235_5_3_4.cone235_mul_four rfl rfl rfl

private theorem hp235_12_8_6 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 6) :=
  hp235_5_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_12_10_4 : HalfPair4 (2 ^ 12 * 3 ^ 10 * 5 ^ 4) :=
  hp235_5_5_2.cone235_mul_four rfl rfl rfl

private theorem hp235_12_12_2 : HalfPair4 (2 ^ 12 * 3 ^ 12 * 5 ^ 2) :=
  hp235_5_6_1.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_12 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 12) :=
  hp235_7_0_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_4_9 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [4, 4, 3, 2, 3, 3, 4, 2, 1, 2, 1, 1, 3, 1, 2, 3, 2, 3, 4, 3, 1, 4, 4, 3, 4, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1, 2, 4, 1, 1, 3, 2, 1, 3, 1, 3, 1, 3, 1, 3, 4, 1, 2, 1, 2, 1, 2, 2, 3]) rfl

private theorem hp235_13_5_8 : HalfPair4 (2 ^ 13 * 3 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 3, 3, 3, 2, 2, 1, 2, 3, 1, 2, 1, 4, 3, 4, 4, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 1, 1, 3]) (v := [1, 3, 3, 3, 1, 2, 1, 3, 1, 4, 2, 1, 3, 3, 3, 4, 1, 3, 1, 2, 1, 2, 3, 2, 3, 4, 4, 2, 3, 1]) rfl

private theorem hp235_13_8_5 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 4, 4, 2, 3, 2, 2, 1, 1, 1, 2, 1, 1, 4, 1, 3, 1, 2, 1, 3, 4, 1, 3, 1, 3, 2, 3]) (v := [1, 3, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 4, 2, 4, 1, 1, 2, 2, 3, 3, 3, 1, 4, 3, 2, 3, 1, 3, 1]) rfl

private theorem hp235_13_9_4 : HalfPair4 (2 ^ 13 * 3 ^ 9 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 4, 4, 3, 4, 3, 1, 4, 3, 1, 1, 4, 1, 4, 2, 4, 2, 4, 3, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 4, 4, 1, 3, 1, 3, 4, 1, 3, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3]) rfl

private theorem hp235_13_12_1 : HalfPair4 (2 ^ 13 * 3 ^ 12 * 5 ^ 1) :=
  hp235_7_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_14_4_8 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 3, 1, 1, 2, 1, 1, 1, 3, 3, 1, 3, 3, 4, 2, 4, 2, 4, 1, 3, 1, 4, 4, 2, 4]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 4, 2, 3, 1, 3, 3, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 3, 4, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_14_8_4 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 4) :=
  hp235_6_4_2.cone235_mul_four rfl rfl rfl

private theorem hp235_15_1_10 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 10) :=
  hp235_8_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_2_9 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 9) :=
  hp235_8_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_3_8 : HalfPair4 (2 ^ 15 * 3 ^ 3 * 5 ^ 8) :=
  hp235_8_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_8_3 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 1, 2, 2, 2, 2, 2, 1, 2, 3, 2, 2, 1, 2, 3, 1, 2, 3, 2, 4, 3, 1, 4]) (v := [1, 2, 2, 2, 1, 4, 4, 1, 4, 1, 4, 2, 1, 3, 1, 4, 2, 1, 3, 2, 1, 3, 1, 3, 4, 2, 2, 1]) rfl

private theorem hp235_15_9_2 : HalfPair4 (2 ^ 15 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 4, 1, 2, 1, 1, 3, 2, 3, 2, 1, 2, 1, 2, 3, 1, 3, 1, 3, 2, 4, 1, 1, 2, 1, 4, 3, 1]) (v := [1, 2, 1, 4, 4, 1, 1, 3, 1, 3, 1, 2, 4, 2, 1, 3, 4, 3, 1, 1, 1, 2, 1, 1, 4, 4, 1, 3]) rfl

private theorem hp235_15_10_1 : HalfPair4 (2 ^ 15 * 3 ^ 10 * 5 ^ 1) :=
  hp235_8_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_16_2_8 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 8) :=
  hp235_7_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_16_8_2 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 3, 1, 3, 4, 2, 3, 1, 1, 1, 2, 1, 1, 3, 1, 2, 3, 1, 1, 3, 1, 4, 4]) (v := [1, 2, 2, 2, 1, 3, 1, 3, 3, 1, 2, 1, 1, 1, 3, 2, 4, 1, 1, 3, 2, 1, 3, 1, 1, 3, 4, 1, 2, 1]) rfl

private theorem hp235_17_1_8 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 4, 4, 2, 3, 2, 3, 1, 4, 4, 1, 3, 1, 1, 2, 1, 1, 3, 2, 3, 2, 3, 2, 2, 1]) (v := [1, 3, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 3, 2, 2, 1, 4, 3, 1, 1, 4, 1, 1, 3, 1, 3, 1, 1, 1, 3, 1, 4]) rfl

private theorem hp235_17_8_1 : HalfPair4 (2 ^ 17 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 4, 3, 1, 1, 4, 3, 2, 1, 3, 2, 4, 1, 1, 3, 1, 3, 1, 1, 4]) (v := [1, 2, 2, 4, 3, 1, 3, 4, 1, 1, 3, 4, 1, 2, 3, 1, 1, 1, 2, 1, 1, 3, 2, 3, 1, 1, 2, 1]) rfl

private theorem hp235_19_1_6 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 3, 2, 3, 1, 4, 1, 3, 4, 2, 4, 3, 4, 1, 4, 3, 3, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 1, 3, 2, 2, 2, 4, 3, 1, 3, 4, 1, 4, 3, 4, 1, 3, 3, 1]) rfl

private theorem hp235_19_2_5 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 4, 1, 2, 2, 2, 2, 2, 1, 1, 1, 4, 3, 1, 3, 2, 3, 1, 4, 1, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 4, 4, 1, 4, 1, 4, 2, 3, 4, 2, 3, 1, 3, 2, 2, 2, 2, 1, 2, 4]) rfl

private theorem hp235_19_3_4 : HalfPair4 (2 ^ 19 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 4, 2, 3, 1, 1, 1, 3, 2, 4, 2, 1, 3, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 2, 3, 1, 1, 1, 2, 1, 2, 3, 1, 2, 4, 2, 3, 2, 3]) rfl

private theorem hp235_19_4_3 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 4, 4, 3, 4, 4, 1, 3, 1, 3, 3, 3, 2, 3, 3, 3, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 1, 4, 4, 3, 4, 3, 1, 2, 1, 3, 1, 3, 1, 2, 1, 3]) rfl

private theorem hp235_19_5_2 : HalfPair4 (2 ^ 19 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 4, 3, 1, 1, 3, 1, 3, 4, 3, 4, 1, 1, 4, 3, 1, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 3, 4, 1, 3, 1, 1, 3, 3, 1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 1, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp235_19_6_1 : HalfPair4 (2 ^ 19 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 4, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 3, 1, 3, 3, 4, 2, 3, 1]) (v := [1, 2, 2, 3, 4, 1, 2, 1, 1, 4, 1, 4, 1, 4, 1, 4, 4, 3, 1, 2, 1, 2, 1, 1, 1, 3]) rfl

private theorem hp235_20_2_4 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 3, 1, 2, 3, 1, 3, 1, 3, 2, 4, 3, 4, 2, 1, 3, 1, 4, 1, 1, 3]) (v := [1, 3, 1, 3, 1, 2, 1, 3, 2, 1, 3, 4, 3, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 3, 2, 2, 1, 1, 3, 1]) rfl

private theorem hp235_20_4_2 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 1, 2, 2, 2, 1, 4, 3, 4, 2, 3, 1, 3, 1, 1, 1, 2, 1, 3, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 4, 1, 4, 4, 1, 4, 3, 1, 3, 2, 3, 2, 4, 4, 3, 1]) rfl

private theorem hp235_21_1_4 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 4) :=
  hp235_11_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_4_1 : HalfPair4 (2 ^ 21 * 3 ^ 4 * 5 ^ 1) :=
  hp235_11_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_1_2 : HalfPair4 (2 ^ 23 * 3 ^ 1 * 5 ^ 2) :=
  hp235_12_0_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_2_1 : HalfPair4 (2 ^ 23 * 3 ^ 2 * 5 ^ 1) :=
  hp235_12_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_8_1_18 : HalfPair4 (2 ^ 8 * 3 ^ 1 * 5 ^ 18) :=
  hp235_4_0_9.cone235_mul_three rfl rfl rfl

private theorem hp235_8_2_17 : HalfPair4 (2 ^ 8 * 3 ^ 2 * 5 ^ 17) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 3, 1, 2, 1, 2, 3, 2, 3, 3, 3, 2, 2, 1, 2, 3, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 1, 1, 3, 1, 1, 4, 1, 1, 2, 1, 1, 1, 3]) (v := [1, 2, 1, 4, 3, 1, 3, 4, 2, 1, 3, 1, 3, 1, 2, 1, 3, 1, 4, 2, 1, 3, 1, 4, 1, 4, 1, 4, 4, 4, 1, 1, 3, 1, 1, 2, 1, 1, 4, 2, 3, 1]) rfl

private theorem hp235_8_3_16 : HalfPair4 (2 ^ 8 * 3 ^ 3 * 5 ^ 16) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 1, 4, 2, 1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 3, 3, 1, 3, 1, 3, 1, 4, 1, 1, 3, 1, 1, 2, 1, 2, 1, 3, 1, 1, 3, 1, 4, 1, 4]) (v := [1, 3, 4, 1, 2, 2, 2, 1, 2, 4, 1, 4, 1, 4, 3, 3, 1, 2, 1, 3, 4, 3, 2, 2, 1, 1, 3, 1, 1, 4, 3, 3, 1, 1, 3, 2, 2, 2, 2, 1]) rfl

private theorem hp235_8_16_3 : HalfPair4 (2 ^ 8 * 3 ^ 16 * 5 ^ 3) :=
  hp235_4_8_1.cone235_mul_five rfl rfl rfl

private theorem hp235_8_17_2 : HalfPair4 (2 ^ 8 * 3 ^ 17 * 5 ^ 2) :=
  hp235_4_8_1.cone235_mul_three rfl rfl rfl

private theorem hp235_8_18_1 : HalfPair4 (2 ^ 8 * 3 ^ 18 * 5 ^ 1) :=
  hp235_4_9_0.cone235_mul_five rfl rfl rfl

private theorem hp235_9_2_16 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 16) :=
  hp235_5_0_8.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_9_16_2 : HalfPair4 (2 ^ 9 * 3 ^ 16 * 5 ^ 2) :=
  hp235_4_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_10_1_16 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 16) :=
  hp235_5_0_8.cone235_mul_three rfl rfl rfl

private theorem hp235_10_16_1 : HalfPair4 (2 ^ 10 * 3 ^ 16 * 5 ^ 1) :=
  hp235_5_8_0.cone235_mul_five rfl rfl rfl

private theorem hp235_12_1_14 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 14) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 4, 4, 2, 3, 2, 2, 2, 2, 1, 2, 1, 3, 4, 1, 2, 1, 2, 4, 2, 1, 3, 1, 1, 3, 4, 3, 4, 2, 2, 1]) (v := [1, 2, 1, 4, 3, 1, 3, 1, 2, 1, 1, 1, 3, 1, 4, 1, 4, 3, 3, 1, 4, 4, 2, 1, 2, 1, 2, 3, 1, 1, 3, 1, 3, 1, 4, 3, 1, 4]) rfl

private theorem hp235_12_2_13 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 13) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 1, 1, 2, 2, 2, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1, 2, 4, 4, 1, 2, 1, 2, 1, 2, 1, 3, 3, 2, 3, 2, 1, 2, 1]) (v := [1, 2, 1, 3, 3, 1, 1, 4, 1, 4, 1, 3, 1, 1, 3, 1, 1, 4, 2, 4, 2, 1, 2, 1, 4, 4, 3, 4, 3, 1, 3, 1, 3, 1, 2, 4]) rfl

private theorem hp235_12_3_12 : HalfPair4 (2 ^ 12 * 3 ^ 3 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 3, 2, 2, 1, 2, 4, 2, 3, 4, 1, 3, 3, 1, 2, 1, 2, 1, 1, 3, 1, 3, 1, 4, 3, 3, 1, 2, 2, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 4, 2, 1, 2, 1, 1, 1, 4, 3, 3, 1, 3, 3, 4, 1, 1, 3, 4, 3, 4, 1, 3, 4, 1, 4]) rfl

private theorem hp235_12_4_11 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 11) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 1, 3, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 4, 3, 3, 1, 1, 4, 4, 1, 3, 2, 1, 3, 2, 4, 1, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 2, 3, 1, 1, 3, 1, 4, 1, 4, 3, 4, 1, 1, 2, 1, 2, 1, 3, 1, 1, 2, 1, 4, 3, 1, 2, 3, 1, 1, 1, 2, 1, 1, 4, 2, 4]) rfl

private theorem hp235_12_5_10 : HalfPair4 (2 ^ 12 * 3 ^ 5 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 4, 4, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 4, 1, 3, 1, 1, 1, 3, 3, 4, 1, 3, 2, 3, 2, 1, 3, 2, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 4, 1, 4, 1, 4, 3, 4, 1, 1, 2, 2, 3, 2, 3, 1, 2, 1, 2, 2, 3, 1, 3, 1, 2, 3, 1, 2, 4]) rfl

private theorem hp235_12_6_9 : HalfPair4 (2 ^ 12 * 3 ^ 6 * 5 ^ 9) :=
  hp235_6_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_12_7_8 : HalfPair4 (2 ^ 12 * 3 ^ 7 * 5 ^ 8) :=
  hp235_6_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_12_8_7 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 7) :=
  hp235_6_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_12_9_6 : HalfPair4 (2 ^ 12 * 3 ^ 9 * 5 ^ 6) :=
  hp235_6_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_12_10_5 : HalfPair4 (2 ^ 12 * 3 ^ 10 * 5 ^ 5) :=
  hp235_6_5_2.cone235_mul_five rfl rfl rfl

private theorem hp235_12_11_4 : HalfPair4 (2 ^ 12 * 3 ^ 11 * 5 ^ 4) :=
  hp235_6_5_2.cone235_mul_three rfl rfl rfl

private theorem hp235_12_12_3 : HalfPair4 (2 ^ 12 * 3 ^ 12 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 4, 4, 4, 2, 3, 1, 3, 3, 1, 2, 1, 2, 1, 2, 1, 4, 3, 1, 1, 4, 3, 2, 3, 2, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 3, 1, 3, 3, 4, 3, 3, 4, 1, 1, 3, 4, 1, 1, 1, 3, 1, 4]) rfl

private theorem hp235_12_13_2 : HalfPair4 (2 ^ 12 * 3 ^ 13 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 3, 2, 3, 4, 3, 4, 1, 3, 3, 1, 2, 3, 1, 1, 4, 1, 1, 3, 1, 3, 2, 2, 1, 2, 1, 3]) (v := [1, 2, 1, 2, 1, 3, 1, 3, 1, 3, 1, 4, 3, 3, 1, 3, 2, 1, 3, 1, 1, 2, 1, 1, 3, 2, 3, 1, 4, 3, 3, 1]) rfl

private theorem hp235_12_14_1 : HalfPair4 (2 ^ 12 * 3 ^ 14 * 5 ^ 1) :=
  hp235_6_7_0.cone235_mul_five rfl rfl rfl

private theorem hp235_13_2_12 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 12) :=
  hp235_7_0_6.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_13_4_10 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 10) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 4, 3, 2, 3, 2, 2, 1, 3, 4, 2, 3, 1, 2, 1, 3, 1, 4, 1, 3, 1, 1, 1, 2, 1, 3, 3, 4, 1, 2, 4]) (v := [1, 3, 2, 3, 4, 1, 1, 1, 3, 1, 4, 3, 1, 2, 1, 1, 1, 3, 3, 3, 2, 2, 2, 3, 2, 4, 3, 1, 4, 3, 2, 1, 2, 1]) rfl

private theorem hp235_13_6_8 : HalfPair4 (2 ^ 13 * 3 ^ 6 * 5 ^ 8) :=
  hp235_6_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_13_8_6 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 6) :=
  hp235_6_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_13_10_4 : HalfPair4 (2 ^ 13 * 3 ^ 10 * 5 ^ 4) :=
  hp235_6_5_2.cone235_mul_two rfl rfl rfl

private theorem hp235_13_12_2 : HalfPair4 (2 ^ 13 * 3 ^ 12 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 1, 1, 2, 2, 2, 1, 1, 4, 1, 3, 1, 4, 3, 1, 2, 1, 2, 1, 1, 3, 1, 1, 4, 1, 4, 1, 3, 1]) (v := [1, 2, 1, 4, 3, 1, 1, 4, 1, 4, 1, 1, 2, 2, 3, 4, 1, 3, 3, 4, 1, 1, 3, 1, 1, 2, 2, 2, 2, 3]) rfl

private theorem hp235_14_1_12 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 12) :=
  hp235_7_0_6.cone235_mul_three rfl rfl rfl

private theorem hp235_14_4_9 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 9) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 1, 4, 3, 1, 3, 1, 2, 4, 1, 3, 1, 4, 4, 1, 3, 1, 1, 4, 1, 3, 4, 1, 4, 3, 2, 3]) (v := [1, 3, 1, 3, 1, 4, 3, 4, 2, 3, 2, 1, 2, 2, 3, 4, 1, 2, 2, 3, 1, 1, 2, 2, 4, 3, 4, 1, 3, 1, 3, 1]) rfl

private theorem hp235_14_5_8 : HalfPair4 (2 ^ 14 * 3 ^ 5 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 4, 3, 1, 3, 1, 3, 1, 3, 2, 3, 1, 3, 4, 1, 2, 1, 3, 2, 1, 2, 1, 1, 4, 1, 3, 2, 2, 1]) (v := [1, 3, 1, 3, 4, 1, 3, 1, 3, 4, 3, 2, 3, 1, 3, 2, 4, 3, 3, 3, 1, 2, 4, 1, 1, 2, 2, 3, 1, 4]) rfl

private theorem hp235_14_8_5 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 4, 3, 3, 2, 2, 1, 2, 4, 1, 4, 4, 4, 1, 3, 1, 3, 3, 1, 3, 3, 2, 3]) (v := [1, 3, 1, 3, 1, 2, 1, 2, 1, 2, 1, 3, 1, 4, 2, 1, 2, 2, 2, 1, 3, 1, 2, 2, 3, 3, 1, 3, 3, 1, 3, 1, 3, 1]) rfl

private theorem hp235_14_9_4 : HalfPair4 (2 ^ 14 * 3 ^ 9 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 1, 2, 2, 2, 1, 2, 3, 1, 2, 1, 2, 1, 2, 4, 4, 4, 2, 1, 4, 3, 1, 3, 2, 2, 1]) (v := [1, 3, 1, 1, 2, 1, 3, 4, 1, 4, 2, 1, 3, 3, 4, 2, 1, 2, 1, 3, 1, 2, 1, 2, 3, 4, 2, 3, 1, 4]) rfl

private theorem hp235_14_12_1 : HalfPair4 (2 ^ 14 * 3 ^ 12 * 5 ^ 1) :=
  hp235_7_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_15_4_8 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 8) :=
  hp235_8_1_4.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_15_8_4 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 4, 1, 2, 1, 1, 3, 2, 2, 2, 2, 2, 3, 4, 1, 2, 1, 1, 1, 2, 2, 3, 1, 1, 2, 2, 2, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 4, 4, 1, 1, 3, 1, 4, 1, 4, 1, 3, 1, 4, 4, 2, 4, 1, 3, 1, 1, 4, 1, 4, 4, 4]) rfl

private theorem hp235_16_1_10 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 10) :=
  hp235_8_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_16_2_9 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 9) :=
  hp235_8_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_16_3_8 : HalfPair4 (2 ^ 16 * 3 ^ 3 * 5 ^ 8) :=
  hp235_8_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_16_8_3 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 4, 4, 3, 2, 3, 4, 4, 4, 1, 4, 3, 1, 4, 3, 1, 1, 1, 3, 3, 4]) (v := [1, 3, 4, 3, 4, 4, 1, 1, 1, 4, 4, 4, 3, 4, 1, 3, 4, 1, 3, 2, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp235_16_9_2 : HalfPair4 (2 ^ 16 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 2, 1, 1, 1, 2, 2, 3, 1, 3, 2, 2, 1, 2, 1, 4, 3, 1, 1, 3, 3, 4, 3, 1, 3]) (v := [1, 3, 1, 4, 1, 4, 2, 4, 1, 3, 2, 3, 1, 4, 3, 3, 4, 1, 1, 3, 1, 2, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp235_16_10_1 : HalfPair4 (2 ^ 16 * 3 ^ 10 * 5 ^ 1) :=
  hp235_8_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_17_2_8 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 8) :=
  hp235_8_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_17_8_2 : HalfPair4 (2 ^ 17 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 4, 2, 1, 2, 1, 2, 3, 1, 1, 1, 3, 2, 3, 1, 3, 4, 3, 1, 2, 1, 2, 3, 1]) (v := [1, 2, 2, 3, 4, 1, 2, 1, 2, 4, 2, 1, 3, 2, 3, 1, 1, 1, 3, 3, 1, 2, 1, 3, 4, 2, 1, 3]) rfl

private theorem hp235_18_1_8 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 3, 1, 2, 3, 2, 2, 1, 2, 1, 3, 1, 4, 1, 1, 3, 3, 3, 2, 3, 2, 1, 2, 1, 3, 1, 3]) (v := [1, 3, 1, 3, 1, 2, 1, 3, 2, 1, 3, 1, 4, 3, 3, 2, 2, 1, 1, 3, 1, 2, 1, 3, 1, 3, 1, 2, 4, 4, 3, 1]) rfl

private theorem hp235_18_8_1 : HalfPair4 (2 ^ 18 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 3, 2, 2, 2, 3, 3, 4, 2, 1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 2, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 1, 4, 1, 3, 1, 2, 1, 2, 1, 2, 4, 2, 3, 1, 2, 4, 2, 1, 2, 1]) rfl

private theorem hp235_20_1_6 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 3, 3, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 1, 3, 1, 3, 2, 3, 2, 4, 1, 1, 3, 1, 3, 1]) (v := [1, 3, 2, 1, 2, 1, 2, 1, 3, 1, 3, 1, 1, 3, 1, 1, 4, 2, 3, 2, 3, 1, 3, 1, 1, 1, 2, 1, 1, 3, 2, 3]) rfl

private theorem hp235_20_2_5 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 1, 4, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 3, 4, 2, 3, 1, 3, 1, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 3, 4, 1, 1, 1, 3, 1, 4, 3, 3, 1, 1, 1, 4, 3, 1, 3, 2, 3, 1, 1, 3, 2, 4]) rfl

private theorem hp235_20_3_4 : HalfPair4 (2 ^ 20 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 4, 4, 1, 2, 1, 4, 4, 3, 1, 3, 1, 1, 3, 1, 1, 3, 4, 4, 1, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 4, 4, 4, 1, 2, 1, 3, 3, 1, 1, 3, 1, 1, 3, 1, 3, 1, 2, 2, 2, 1]) rfl

private theorem hp235_20_4_3 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 4, 4, 1, 2, 1, 2, 3, 1, 1, 3, 4, 4, 1, 3, 1, 2, 1, 2, 3, 1, 4, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 4, 4, 2, 1, 3, 1, 1, 4, 4, 3, 4, 4, 2, 1, 3, 4, 1, 2, 1]) rfl

private theorem hp235_20_5_2 : HalfPair4 (2 ^ 20 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 4, 4, 4, 4, 1, 3, 2, 2, 1, 2, 4, 4, 4, 4, 3, 2, 2, 2, 3]) (v := [1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 2, 3, 1, 4, 2, 1, 2, 1, 3, 1, 2, 1, 3, 1, 3, 1, 4, 1, 3, 1]) rfl

private theorem hp235_20_6_1 : HalfPair4 (2 ^ 20 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 4, 4, 4, 3, 3, 1, 2, 2, 3, 4, 3, 4, 2, 3, 1, 1, 2, 2, 2, 1]) (v := [1, 3, 1, 3, 4, 4, 4, 1, 3, 4, 1, 3, 1, 3, 1, 4, 3, 1, 3, 1, 1, 4, 1, 4]) rfl

private theorem hp235_21_2_4 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 4) :=
  hp235_11_0_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_21_4_2 : HalfPair4 (2 ^ 21 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 1, 2, 3, 2, 3, 4, 3, 1, 2, 4, 2, 4, 2, 3, 1, 4, 4]) (v := [1, 3, 1, 1, 4, 3, 2, 1, 3, 1, 3, 1, 3, 1, 3, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 4, 1, 2, 1]) rfl

private theorem hp235_22_1_4 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 4) :=
  hp235_11_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_22_4_1 : HalfPair4 (2 ^ 22 * 3 ^ 4 * 5 ^ 1) :=
  hp235_11_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_24_1_2 : HalfPair4 (2 ^ 24 * 3 ^ 1 * 5 ^ 2) :=
  hp235_12_0_1.cone235_mul_three rfl rfl rfl

private theorem hp235_24_2_1 : HalfPair4 (2 ^ 24 * 3 ^ 2 * 5 ^ 1) :=
  hp235_12_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_8_4_16 : HalfPair4 (2 ^ 8 * 3 ^ 4 * 5 ^ 16) :=
  hp235_3_2_8.cone235_mul_four rfl rfl rfl

private theorem hp235_8_16_4 : HalfPair4 (2 ^ 8 * 3 ^ 16 * 5 ^ 4) :=
  hp235_3_8_2.cone235_mul_four rfl rfl rfl

private theorem hp235_9_1_18 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 18) :=
  hp235_5_0_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_2_17 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 17) :=
  hp235_5_1_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_3_16 : HalfPair4 (2 ^ 9 * 3 ^ 3 * 5 ^ 16) :=
  hp235_5_1_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_16_3 : HalfPair4 (2 ^ 9 * 3 ^ 16 * 5 ^ 3) :=
  hp235_5_8_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_17_2 : HalfPair4 (2 ^ 9 * 3 ^ 17 * 5 ^ 2) :=
  hp235_5_8_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_18_1 : HalfPair4 (2 ^ 9 * 3 ^ 18 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 1, 4, 2, 3, 2, 2, 1, 1, 1, 2, 1, 2, 4, 4, 3, 1, 1, 4, 1, 4, 3, 1, 3, 4, 3, 1]) (v := [1, 2, 1, 3, 1, 3, 1, 1, 2, 1, 1, 1, 3, 1, 4, 2, 4, 2, 1, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 1, 3, 3, 1, 3, 1, 3]) rfl

private theorem hp235_10_2_16 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 3, 1, 3, 4, 2, 3, 2, 3, 1, 1, 3, 1, 3, 1, 3, 3, 1, 2, 1, 4, 3, 2, 1, 3, 1, 4, 4, 1, 3, 1, 3, 1, 1, 4]) (v := [1, 2, 2, 2, 1, 3, 1, 3, 3, 1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 3, 2, 3, 3, 1, 3, 3, 3, 4, 1, 2, 3, 2, 2, 1, 4, 3, 2, 3, 1, 1, 2, 1]) rfl

private theorem hp235_10_16_2 : HalfPair4 (2 ^ 10 * 3 ^ 16 * 5 ^ 2) :=
  hp235_4_8_1.cone235_mul_four rfl rfl rfl

private theorem hp235_11_1_16 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 16) :=
  hp235_6_0_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_16_1 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 1) :=
  hp235_6_8_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_1_14 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 14) :=
  hp235_7_0_7.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_2_13 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 13) :=
  hp235_7_1_6.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_3_12 : HalfPair4 (2 ^ 13 * 3 ^ 3 * 5 ^ 12) :=
  hp235_7_1_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_4_11 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 11) :=
  hp235_7_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_5_10 : HalfPair4 (2 ^ 13 * 3 ^ 5 * 5 ^ 10) :=
  hp235_7_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_6_9 : HalfPair4 (2 ^ 13 * 3 ^ 6 * 5 ^ 9) :=
  hp235_7_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_7_8 : HalfPair4 (2 ^ 13 * 3 ^ 7 * 5 ^ 8) :=
  hp235_7_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_8_7 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 4, 2, 3, 2, 2, 2, 4, 3, 1, 1, 2, 1, 2, 1, 2, 1, 3, 3, 2, 2, 1, 1, 1, 2, 1, 2, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 3, 1, 4, 1, 3, 4, 1, 1, 4, 3, 4, 3, 1, 3, 1, 4, 2, 4, 3, 3, 1, 1, 4]) rfl

private theorem hp235_13_9_6 : HalfPair4 (2 ^ 13 * 3 ^ 9 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 2, 3, 2, 2, 1, 1, 3, 2, 4, 3, 3, 4, 2, 4, 1, 1, 3, 2, 4, 1, 1, 2, 1, 3, 4]) (v := [1, 3, 1, 3, 2, 2, 1, 1, 1, 3, 1, 4, 1, 1, 3, 1, 3, 4, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp235_13_10_5 : HalfPair4 (2 ^ 13 * 3 ^ 10 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 3, 2, 2, 1, 1, 4, 1, 4, 1, 4, 1, 1, 3, 2, 3, 1, 2, 4, 2, 3, 2, 2, 2, 3, 1, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 2, 1, 3, 1, 4, 1, 1, 2, 2, 2, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 1, 2, 1, 1, 1, 3, 1, 4, 1, 3, 2, 3]) rfl

private theorem hp235_13_11_4 : HalfPair4 (2 ^ 13 * 3 ^ 11 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 4, 4, 1, 4, 1, 3, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 1, 4, 4, 3, 4, 4, 1, 4, 1, 3, 1, 1, 4]) (v := [1, 2, 1, 3, 1, 2, 2, 2, 2, 3, 1, 3, 1, 1, 3, 1, 1, 4, 2, 3, 4, 4, 1, 3, 1, 2, 2, 2, 2, 3, 1, 1, 2, 1]) rfl

private theorem hp235_13_12_3 : HalfPair4 (2 ^ 13 * 3 ^ 12 * 5 ^ 3) :=
  hp235_7_6_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_13_2 : HalfPair4 (2 ^ 13 * 3 ^ 13 * 5 ^ 2) :=
  hp235_7_6_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_14_1 : HalfPair4 (2 ^ 13 * 3 ^ 14 * 5 ^ 1) :=
  hp235_7_7_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_14_2_12 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 3, 1, 2, 3, 2, 2, 2, 2, 1, 3, 3, 2, 2, 1, 2, 1, 4, 4, 4, 3, 1, 4, 1, 3, 2, 3, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 2, 2, 3, 2, 1, 3, 1, 4, 1, 4, 3, 1, 3, 1, 4, 3, 3, 4, 4, 4, 2, 2, 2, 3, 1, 3, 1, 3, 4]) rfl

private theorem hp235_14_4_10 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 10) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 4, 1, 3, 1, 2, 1, 3, 1, 3, 1, 4, 4, 1, 1, 2, 1, 1, 1, 4, 3, 2, 1, 2, 1, 1, 1, 3, 2, 3, 1, 1, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 3, 3, 3, 2, 3, 4, 1, 2, 1, 1, 4, 2, 3, 4, 1, 2, 4, 2, 3, 1, 1, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp235_14_6_8 : HalfPair4 (2 ^ 14 * 3 ^ 6 * 5 ^ 8) :=
  hp235_6_3_4.cone235_mul_four rfl rfl rfl

private theorem hp235_14_8_6 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 6) :=
  hp235_6_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_14_10_4 : HalfPair4 (2 ^ 14 * 3 ^ 10 * 5 ^ 4) :=
  hp235_6_5_2.cone235_mul_four rfl rfl rfl

private theorem hp235_14_12_2 : HalfPair4 (2 ^ 14 * 3 ^ 12 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 1, 4, 2, 3, 2, 2, 2, 3, 4, 1, 2, 1, 3, 1, 2, 1, 1, 4, 1, 1, 2, 1, 2, 3, 2, 3]) (v := [1, 3, 3, 1, 2, 2, 2, 1, 1, 1, 3, 1, 4, 1, 3, 1, 4, 4, 4, 4, 1, 1, 2, 1, 1, 4, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp235_15_1_12 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 3, 1, 2, 3, 1, 2, 3, 1, 1, 1, 4, 4, 3, 2, 4, 4, 4, 1, 3, 1, 4, 3, 1, 3, 1, 2, 1, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 2, 3, 2, 1, 3, 2, 1, 3, 2, 3, 4, 4, 1, 1, 1, 2, 1, 3, 1, 2, 2, 3, 4, 1, 3, 4, 4, 2, 3, 1]) rfl

private theorem hp235_15_4_9 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 9) :=
  hp235_8_2_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_5_8 : HalfPair4 (2 ^ 15 * 3 ^ 5 * 5 ^ 8) :=
  hp235_8_2_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_8_5 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 5) :=
  hp235_8_4_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_9_4 : HalfPair4 (2 ^ 15 * 3 ^ 9 * 5 ^ 4) :=
  hp235_8_4_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_12_1 : HalfPair4 (2 ^ 15 * 3 ^ 12 * 5 ^ 1) :=
  hp235_8_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_16_4_8 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 8) :=
  halfPair4_of_check (w := [4, 3, 1, 4, 3, 2, 3, 1, 3, 1, 2, 1, 1, 1, 2, 2, 3, 3, 1, 2, 1, 2, 1, 3, 4, 3, 1, 1, 1, 2, 1, 3, 1, 3]) (v := [1, 2, 1, 3, 3, 4, 1, 1, 1, 3, 4, 4, 2, 4, 1, 3, 1, 3, 4, 3, 3, 1, 3, 1, 3, 2, 4, 4, 3, 1]) rfl

private theorem hp235_16_8_4 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 1, 4, 3, 2, 1, 2, 1, 1, 4, 3, 3, 1, 3, 3, 1, 1, 1, 3, 1, 1, 2, 2, 3, 3, 3, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 1, 2, 4, 1, 1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 3, 1, 1, 4, 1, 3, 1, 2, 1, 3]) rfl

private theorem hp235_17_1_10 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 10) :=
  hp235_9_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_2_9 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 9) :=
  hp235_9_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_3_8 : HalfPair4 (2 ^ 17 * 3 ^ 3 * 5 ^ 8) :=
  hp235_9_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_8_3 : HalfPair4 (2 ^ 17 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 1, 4, 2, 3, 1, 2, 4, 2, 1, 3, 1, 1, 4, 3, 1, 4, 1, 1, 2, 1, 2, 3, 1, 1, 1, 3]) (v := [1, 2, 1, 3, 3, 2, 2, 1, 1, 1, 3, 2, 1, 2, 1, 2, 3, 1, 1, 3, 4, 2, 2, 1, 1, 4, 2, 1, 3, 2, 3, 1]) rfl

private theorem hp235_17_9_2 : HalfPair4 (2 ^ 17 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 4, 4, 2, 3, 2, 2, 1, 2, 3, 2, 2, 1, 1, 3, 4, 1, 2, 4, 1, 4, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 1, 3, 4, 1, 2, 1, 1, 1, 3, 1, 4, 2, 1, 3, 1, 4, 1, 1, 4, 3, 2, 1, 2, 2, 2, 1, 1, 4]) rfl

private theorem hp235_17_10_1 : HalfPair4 (2 ^ 17 * 3 ^ 10 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 3, 4, 3, 3, 2, 3, 3, 1, 3, 3, 1, 3, 4, 4, 2, 1, 3, 2, 1, 3]) (v := [1, 2, 1, 2, 3, 1, 2, 1, 2, 1, 2, 1, 3, 1, 3, 1, 3, 3, 1, 3, 3, 1, 3, 1, 2, 1, 2, 3, 1, 2, 3, 1]) rfl

private theorem hp235_18_2_8 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 8) :=
  hp235_8_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_18_8_2 : HalfPair4 (2 ^ 18 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 2, 4, 3, 1, 3, 1, 4, 4, 2, 1, 2, 1, 1, 4, 4, 3, 2, 2, 1, 1, 3, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 1, 3, 4, 2, 3, 4, 1, 2, 1, 2, 4, 1, 1, 2, 1, 3, 1, 3, 1, 4, 1, 1, 3]) rfl

private theorem hp235_19_1_8 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 8) :=
  hp235_10_0_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_8_1 : HalfPair4 (2 ^ 19 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 3, 1, 2, 1, 2, 2, 3, 4, 3, 1, 2, 1, 4, 4, 3, 1, 3, 2, 3, 1, 1, 3]) (v := [1, 3, 1, 3, 2, 3, 3, 4, 1, 3, 1, 3, 1, 3, 3, 3, 4, 4, 2, 3, 1, 3, 1, 1, 3, 1]) rfl

private theorem hp235_21_1_6 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 6) :=
  hp235_11_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_2_5 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 5) :=
  hp235_11_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_3_4 : HalfPair4 (2 ^ 21 * 3 ^ 3 * 5 ^ 4) :=
  hp235_11_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_4_3 : HalfPair4 (2 ^ 21 * 3 ^ 4 * 5 ^ 3) :=
  hp235_11_2_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_5_2 : HalfPair4 (2 ^ 21 * 3 ^ 5 * 5 ^ 2) :=
  hp235_11_2_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_6_1 : HalfPair4 (2 ^ 21 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 3, 2, 4, 4, 3, 1, 1, 3, 1, 4, 2, 1, 2, 1, 1, 3, 2, 4, 3, 1, 1, 3]) (v := [1, 2, 1, 3, 1, 3, 1, 3, 4, 4, 1, 1, 3, 2, 2, 1, 2, 4, 1, 1, 3, 1, 3, 4, 1, 1, 3, 1]) rfl

private theorem hp235_22_2_4 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 4, 3, 1, 1, 3, 4, 3, 1, 2, 3, 2, 3]) (v := [1, 2, 1, 1, 3, 1, 1, 4, 1, 4, 2, 4, 1, 4, 1, 3, 4, 1, 1, 3, 1, 3, 1, 3, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp235_22_4_2 : HalfPair4 (2 ^ 22 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 3, 2, 4, 2, 3, 1, 4, 4, 1, 4, 4, 4, 3, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 2, 3, 1, 1, 1, 2, 1, 1, 1, 3, 4, 1, 2, 2, 2, 1, 3, 1, 2, 1, 2, 1, 3, 2, 4]) rfl

private theorem hp235_23_1_4 : HalfPair4 (2 ^ 23 * 3 ^ 1 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 4, 3, 2, 3, 1, 1, 4, 1, 1, 3, 1, 4, 1, 1, 4, 3, 1, 1, 4, 3, 2, 1, 2, 1]) (v := [1, 3, 4, 3, 4, 1, 1, 1, 3, 1, 1, 2, 1, 1, 3, 2, 2, 1, 1, 3, 4, 1, 1, 3, 4, 1, 2, 4]) rfl

private theorem hp235_23_4_1 : HalfPair4 (2 ^ 23 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 3, 3, 4, 4, 2, 2, 1, 1, 1, 2, 1, 3, 3, 1, 3, 3, 1, 2, 1, 2, 1, 3, 4]) (v := [1, 2, 1, 2, 1, 4, 4, 3, 1, 4, 2, 4, 3, 1, 3, 3, 1, 3, 3, 4, 3, 1, 2, 1]) rfl

private theorem hp235_25_1_2 : HalfPair4 (2 ^ 25 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 3, 1, 3, 4, 2, 3, 1, 3, 1, 2, 1, 1, 3, 4, 1, 1, 3, 1, 1, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 3, 1, 2, 1, 1, 1, 3, 4, 4, 1, 1, 4, 3, 1, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp235_25_2_1 : HalfPair4 (2 ^ 25 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 3, 1, 2, 1, 2, 3, 4, 1, 1, 3, 2, 4, 3, 1, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 3, 4, 4, 2, 1, 4, 3, 1, 1, 3, 1, 3, 4, 2, 3, 4, 4]) rfl

private theorem hp235_9_4_16 : HalfPair4 (2 ^ 9 * 3 ^ 4 * 5 ^ 16) :=
  hp235_4_2_8.cone235_mul_two rfl rfl rfl

private theorem hp235_9_16_4 : HalfPair4 (2 ^ 9 * 3 ^ 16 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 3, 4, 2, 2, 2, 3, 4, 4, 2, 1, 2, 1, 2, 3, 1, 2, 4, 2, 3, 1, 1, 3, 1, 1, 3, 1, 1, 4]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 1, 4, 3, 1, 4, 1, 3, 1, 3, 1, 2, 1, 2, 4, 2, 1, 3, 2, 1, 2, 1, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp235_10_1_18 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 18) :=
  hp235_5_0_9.cone235_mul_three rfl rfl rfl

private theorem hp235_10_2_17 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 17) :=
  hp235_5_1_8.cone235_mul_five rfl rfl rfl

private theorem hp235_10_3_16 : HalfPair4 (2 ^ 10 * 3 ^ 3 * 5 ^ 16) :=
  hp235_5_1_8.cone235_mul_three rfl rfl rfl

private theorem hp235_10_16_3 : HalfPair4 (2 ^ 10 * 3 ^ 16 * 5 ^ 3) :=
  hp235_5_8_1.cone235_mul_five rfl rfl rfl

private theorem hp235_10_17_2 : HalfPair4 (2 ^ 10 * 3 ^ 17 * 5 ^ 2) :=
  hp235_5_8_1.cone235_mul_three rfl rfl rfl

private theorem hp235_10_18_1 : HalfPair4 (2 ^ 10 * 3 ^ 18 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 3, 1, 2, 1, 2, 2, 2, 2, 3, 3, 1, 3, 1, 1, 3, 1, 4, 2, 4, 1, 3, 2, 2, 1, 1, 1, 3, 1, 3, 1]) (v := [1, 2, 1, 1, 1, 2, 2, 3, 3, 4, 1, 4, 1, 3, 1, 3, 3, 1, 1, 3, 2, 2, 1, 1, 1, 2, 2, 3, 1, 4, 2, 3, 2, 3]) rfl

private theorem hp235_11_2_16 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 16) :=
  hp235_5_1_8.cone235_mul_two rfl rfl rfl

private theorem hp235_11_16_2 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 2) :=
  hp235_5_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_12_1_16 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 16) :=
  hp235_6_0_8.cone235_mul_three rfl rfl rfl

private theorem hp235_12_16_1 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 1) :=
  hp235_6_8_0.cone235_mul_five rfl rfl rfl

private theorem hp235_14_1_14 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 14) :=
  hp235_7_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_14_2_13 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 13) :=
  hp235_7_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_14_3_12 : HalfPair4 (2 ^ 14 * 3 ^ 3 * 5 ^ 12) :=
  hp235_7_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_14_4_11 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 11) :=
  hp235_7_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_14_5_10 : HalfPair4 (2 ^ 14 * 3 ^ 5 * 5 ^ 10) :=
  hp235_7_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_14_6_9 : HalfPair4 (2 ^ 14 * 3 ^ 6 * 5 ^ 9) :=
  hp235_7_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_14_7_8 : HalfPair4 (2 ^ 14 * 3 ^ 7 * 5 ^ 8) :=
  hp235_7_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_14_8_7 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 7) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 4, 2, 3, 2, 2, 1, 1, 1, 3, 1, 4, 2, 4, 1, 1, 2, 1, 2, 3, 4, 1, 1, 1, 2, 1, 1, 1, 3, 3, 4]) (v := [1, 2, 2, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 4, 2, 3, 2, 2, 1, 1, 1, 2, 1, 1, 4, 2, 1, 4, 3, 2, 4, 2, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp235_14_9_6 : HalfPair4 (2 ^ 14 * 3 ^ 9 * 5 ^ 6) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 3, 3, 2, 2, 1, 3, 4, 1, 1, 3, 3, 4, 1, 1, 4, 3, 1, 4, 1, 1, 2, 1, 1, 4, 2, 4, 2, 4]) (v := [1, 3, 1, 4, 3, 1, 3, 1, 4, 3, 1, 2, 1, 1, 3, 1, 2, 1, 2, 1, 1, 3, 4, 2, 2, 1, 1, 4, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_14_10_5 : HalfPair4 (2 ^ 14 * 3 ^ 10 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 4, 2, 3, 1, 3, 3, 1, 1, 4, 2, 1, 2, 2, 3, 2, 1, 3, 4, 1, 2, 2, 2, 1, 4, 4]) (v := [1, 2, 1, 3, 3, 1, 3, 1, 2, 1, 1, 1, 3, 3, 1, 3, 1, 1, 2, 1, 2, 4, 1, 3, 1, 2, 3, 1, 4, 4, 1, 4, 4, 1, 2, 1]) rfl

private theorem hp235_14_11_4 : HalfPair4 (2 ^ 14 * 3 ^ 11 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 4, 3, 2, 2, 2, 2, 2, 3, 2, 3, 1, 1, 3, 2, 3, 2, 4, 1, 3, 1, 2, 3, 4, 1, 1, 1, 2, 1]) (v := [1, 3, 1, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4, 1, 3, 1, 1, 1, 3, 1, 1, 3, 1, 3, 1, 1, 1, 2, 2, 3, 2, 1, 4, 3, 2, 4]) rfl

private theorem hp235_14_12_3 : HalfPair4 (2 ^ 14 * 3 ^ 12 * 5 ^ 3) :=
  hp235_7_6_1.cone235_mul_five rfl rfl rfl

private theorem hp235_14_13_2 : HalfPair4 (2 ^ 14 * 3 ^ 13 * 5 ^ 2) :=
  hp235_7_6_1.cone235_mul_three rfl rfl rfl

private theorem hp235_14_14_1 : HalfPair4 (2 ^ 14 * 3 ^ 14 * 5 ^ 1) :=
  hp235_7_7_0.cone235_mul_five rfl rfl rfl

private theorem hp235_15_2_12 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 12) :=
  hp235_7_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_15_4_10 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 10) :=
  hp235_7_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_15_6_8 : HalfPair4 (2 ^ 15 * 3 ^ 6 * 5 ^ 8) :=
  hp235_7_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_15_8_6 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 1, 3, 2, 2, 1, 3, 3, 2, 3, 1, 3, 2, 2, 2, 3, 2, 1, 3, 3, 1, 2, 1, 2, 3, 2, 3, 1, 4]) (v := [1, 2, 1, 2, 3, 2, 3, 1, 4, 3, 1, 3, 1, 3, 2, 3, 1, 4, 1, 3, 1, 2, 3, 1, 3, 4, 2, 1, 3, 1, 3, 2, 2, 1]) rfl

private theorem hp235_15_10_4 : HalfPair4 (2 ^ 15 * 3 ^ 10 * 5 ^ 4) :=
  hp235_8_4_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_15_12_2 : HalfPair4 (2 ^ 15 * 3 ^ 12 * 5 ^ 2) :=
  hp235_7_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_16_1_12 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 4, 4, 1, 1, 2, 1, 4, 4, 3, 3, 1, 2, 3, 2, 4, 3, 2, 3, 1, 2, 1, 3, 1, 4, 2, 1, 2, 1, 1, 4]) (v := [1, 2, 1, 2, 3, 1, 3, 1, 2, 1, 1, 4, 4, 1, 2, 1, 2, 1, 3, 2, 1, 3, 1, 3, 4, 1, 1, 1, 3, 3, 3, 2, 2, 1, 2, 4, 1, 1, 2, 1]) rfl

private theorem hp235_16_4_9 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 9) :=
  hp235_8_2_4.cone235_mul_five rfl rfl rfl

private theorem hp235_16_5_8 : HalfPair4 (2 ^ 16 * 3 ^ 5 * 5 ^ 8) :=
  hp235_8_2_4.cone235_mul_three rfl rfl rfl

private theorem hp235_16_8_5 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 5) :=
  hp235_8_4_2.cone235_mul_five rfl rfl rfl

private theorem hp235_16_9_4 : HalfPair4 (2 ^ 16 * 3 ^ 9 * 5 ^ 4) :=
  hp235_8_4_2.cone235_mul_three rfl rfl rfl

private theorem hp235_16_12_1 : HalfPair4 (2 ^ 16 * 3 ^ 12 * 5 ^ 1) :=
  hp235_8_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_17_4_8 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 8) :=
  hp235_8_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_17_8_4 : HalfPair4 (2 ^ 17 * 3 ^ 8 * 5 ^ 4) :=
  hp235_8_4_2.cone235_mul_two rfl rfl rfl

private theorem hp235_18_1_10 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 10) :=
  hp235_9_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_18_2_9 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 9) :=
  hp235_9_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_18_3_8 : HalfPair4 (2 ^ 18 * 3 ^ 3 * 5 ^ 8) :=
  hp235_9_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_18_8_3 : HalfPair4 (2 ^ 18 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 2, 1, 2, 2, 2, 2, 2, 2, 3, 3, 1, 3, 3, 3, 1, 3, 4, 1, 1, 2, 1, 1, 3, 2, 2, 1]) (v := [1, 3, 3, 1, 2, 1, 2, 4, 1, 4, 1, 4, 1, 3, 1, 3, 3, 1, 2, 1, 3, 3, 1, 2, 1, 1, 4, 1, 1, 3, 1, 4]) rfl

private theorem hp235_18_9_2 : HalfPair4 (2 ^ 18 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 1, 3, 2, 3, 2, 2, 1, 3, 1, 2, 2, 3, 2, 3, 1, 2, 3, 2, 4, 3, 3, 4]) (v := [1, 2, 1, 2, 1, 2, 1, 1, 3, 1, 1, 1, 3, 1, 4, 4, 4, 1, 3, 1, 1, 1, 3, 2, 1, 3, 1, 3, 4, 1, 2, 1, 2, 1]) rfl

private theorem hp235_18_10_1 : HalfPair4 (2 ^ 18 * 3 ^ 10 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 1, 3, 2, 3, 2, 3, 3, 3, 1, 3, 1, 2, 2, 4, 4, 3, 2, 3, 1, 3, 3, 1]) (v := [1, 2, 2, 2, 1, 2, 3, 1, 1, 1, 3, 1, 3, 1, 2, 1, 3, 4, 4, 1, 3, 4, 4, 1, 1, 1, 3, 3, 1, 3]) rfl

private theorem hp235_19_2_8 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 8) :=
  hp235_9_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_19_8_2 : HalfPair4 (2 ^ 19 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 4, 4, 2, 2, 2, 2, 2, 3, 1, 4, 2, 3, 4, 1, 1, 3, 4, 1, 3, 4]) (v := [1, 2, 1, 1, 1, 4, 4, 4, 3, 1, 4, 1, 4, 1, 3, 2, 2, 1, 1, 1, 4, 3, 1, 1, 4, 3, 3, 1, 2, 1]) rfl

private theorem hp235_20_1_8 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 8) :=
  hp235_10_0_4.cone235_mul_three rfl rfl rfl

private theorem hp235_20_8_1 : HalfPair4 (2 ^ 20 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 1, 3, 2, 2, 1, 2, 1, 3, 1, 3, 4, 1, 1, 3, 1, 2, 4, 1, 1, 2, 1, 1, 4, 1, 4]) (v := [1, 3, 4, 3, 2, 3, 1, 4, 3, 3, 2, 4, 3, 1, 1, 3, 2, 1, 2, 1, 1, 4, 1, 1, 2, 2, 2, 1]) rfl

private theorem hp235_22_1_6 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 6) :=
  hp235_11_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_22_2_5 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 5) :=
  hp235_11_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_22_3_4 : HalfPair4 (2 ^ 22 * 3 ^ 3 * 5 ^ 4) :=
  hp235_11_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_22_4_3 : HalfPair4 (2 ^ 22 * 3 ^ 4 * 5 ^ 3) :=
  hp235_11_2_1.cone235_mul_five rfl rfl rfl

private theorem hp235_22_5_2 : HalfPair4 (2 ^ 22 * 3 ^ 5 * 5 ^ 2) :=
  hp235_11_2_1.cone235_mul_three rfl rfl rfl

private theorem hp235_22_6_1 : HalfPair4 (2 ^ 22 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 4, 4, 1, 4, 3, 4, 3, 4, 3, 1, 2, 1, 1, 1, 4, 3, 3, 4]) (v := [1, 2, 1, 4, 3, 1, 3, 1, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 4, 2, 3, 4, 1, 2, 1, 2, 1]) rfl

private theorem hp235_23_2_4 : HalfPair4 (2 ^ 23 * 3 ^ 2 * 5 ^ 4) :=
  hp235_11_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_23_4_2 : HalfPair4 (2 ^ 23 * 3 ^ 4 * 5 ^ 2) :=
  hp235_11_2_1.cone235_mul_two rfl rfl rfl

private theorem hp235_24_1_4 : HalfPair4 (2 ^ 24 * 3 ^ 1 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 4, 2, 3, 2, 3, 1, 1, 1, 4, 3, 3, 4, 2, 3, 1, 4, 4, 2, 3, 1]) (v := [1, 2, 2, 4, 4, 3, 1, 3, 1, 1, 1, 3, 2, 3, 4, 1, 2, 1, 2, 1, 1, 1, 3, 4, 1, 2, 1, 1, 1, 3]) rfl

private theorem hp235_24_4_1 : HalfPair4 (2 ^ 24 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 2, 3, 1, 2, 4, 2, 1, 3, 3, 1, 2, 1, 4, 3, 1, 1, 4, 2, 3, 1]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 1, 1, 3, 2, 1, 2, 1, 2, 3, 1, 3, 4, 4, 1, 3, 1, 1, 2, 1, 1, 1, 3]) rfl

private theorem hp235_26_1_2 : HalfPair4 (2 ^ 26 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 2, 2, 2, 2, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 2, 3, 1, 4, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 3, 4, 1, 4, 1, 4, 1, 1, 3, 1, 1, 3, 1, 1, 3, 2, 1, 3, 4, 1, 3, 4, 4]) rfl

private theorem hp235_26_2_1 : HalfPair4 (2 ^ 26 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 3, 3, 4, 1, 1, 3, 1, 3, 1, 2, 3, 1, 2, 3, 1, 4, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 2, 3, 1, 3, 1, 2, 1, 2, 1, 1, 3, 2, 3, 2, 1, 3, 2, 1, 3, 4, 1, 3, 2, 4]) rfl

private theorem hp235_9_1_20 : HalfPair4 (2 ^ 9 * 3 ^ 1 * 5 ^ 20) :=
  hp235_5_0_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_4_17 : HalfPair4 (2 ^ 9 * 3 ^ 4 * 5 ^ 17) :=
  hp235_5_2_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_5_16 : HalfPair4 (2 ^ 9 * 3 ^ 5 * 5 ^ 16) :=
  hp235_5_2_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_16_5 : HalfPair4 (2 ^ 9 * 3 ^ 16 * 5 ^ 5) :=
  hp235_5_8_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_9_17_4 : HalfPair4 (2 ^ 9 * 3 ^ 17 * 5 ^ 4) :=
  hp235_5_8_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_9_20_1 : HalfPair4 (2 ^ 9 * 3 ^ 20 * 5 ^ 1) :=
  hp235_5_10_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_10_4_16 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 16) :=
  hp235_4_2_8.cone235_mul_four rfl rfl rfl

private theorem hp235_10_16_4 : HalfPair4 (2 ^ 10 * 3 ^ 16 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 4, 3, 2, 3, 1, 3, 1, 2, 4, 2, 4, 2, 4, 2, 3, 1, 2, 4, 4, 4, 1, 1, 2, 1, 4, 4]) (v := [1, 3, 1, 3, 4, 1, 3, 1, 3, 1, 3, 2, 3, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 2, 1, 3, 1, 2, 1, 1, 4, 4, 1, 2, 1]) rfl

private theorem hp235_11_1_18 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 18) :=
  halfPair4_of_check (w := [4, 4, 1, 2, 1, 2, 4, 4, 3, 2, 2, 2, 3, 1, 3, 2, 3, 2, 1, 2, 1, 1, 3, 2, 4, 3, 2, 4, 2, 3, 2, 3, 1, 4, 1, 1, 2, 1, 2, 1, 2, 1]) (v := [1, 2, 1, 4, 4, 2, 1, 2, 1, 3, 1, 3, 1, 4, 1, 3, 2, 3, 1, 3, 1, 2, 4, 1, 1, 3, 1, 3, 4, 1, 1, 1, 2, 1, 1, 1, 3, 1, 3, 2, 2, 1, 1, 4, 3, 4]) rfl

private theorem hp235_11_2_17 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 17) :=
  hp235_6_1_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_3_16 : HalfPair4 (2 ^ 11 * 3 ^ 3 * 5 ^ 16) :=
  hp235_6_1_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_16_3 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 3) :=
  hp235_6_8_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_17_2 : HalfPair4 (2 ^ 11 * 3 ^ 17 * 5 ^ 2) :=
  hp235_6_8_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_18_1 : HalfPair4 (2 ^ 11 * 3 ^ 18 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 1, 1, 2, 2, 2, 2, 4, 3, 1, 4, 4, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 1, 3, 1, 3, 1, 4, 3, 4, 1, 2, 1]) (v := [1, 3, 1, 4, 2, 4, 1, 4, 1, 3, 4, 2, 2, 1, 4, 4, 1, 1, 3, 2, 4, 1, 1, 3, 4, 3, 4, 1, 4, 4]) rfl

private theorem hp235_12_2_16 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 16) :=
  hp235_5_1_8.cone235_mul_four rfl rfl rfl

private theorem hp235_12_16_2 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 2) :=
  hp235_5_8_1.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_16 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 16) :=
  hp235_7_0_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_16_1 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 1) :=
  hp235_7_8_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_1_14 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 14) :=
  hp235_8_0_7.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_2_13 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 13) :=
  hp235_8_1_6.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_3_12 : HalfPair4 (2 ^ 15 * 3 ^ 3 * 5 ^ 12) :=
  hp235_8_1_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_4_11 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 11) :=
  hp235_8_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_5_10 : HalfPair4 (2 ^ 15 * 3 ^ 5 * 5 ^ 10) :=
  hp235_8_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_6_9 : HalfPair4 (2 ^ 15 * 3 ^ 6 * 5 ^ 9) :=
  hp235_8_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_7_8 : HalfPair4 (2 ^ 15 * 3 ^ 7 * 5 ^ 8) :=
  hp235_8_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_8_7 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 7) :=
  hp235_8_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_9_6 : HalfPair4 (2 ^ 15 * 3 ^ 9 * 5 ^ 6) :=
  hp235_8_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_10_5 : HalfPair4 (2 ^ 15 * 3 ^ 10 * 5 ^ 5) :=
  hp235_8_5_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_11_4 : HalfPair4 (2 ^ 15 * 3 ^ 11 * 5 ^ 4) :=
  hp235_8_5_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_12_3 : HalfPair4 (2 ^ 15 * 3 ^ 12 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 2, 2, 2, 2, 2, 2, 1, 2, 4, 2, 1, 2, 1, 1, 1, 3, 4, 3, 2, 4, 3, 1, 1, 2, 1, 2, 3, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 1, 4, 1, 4, 1, 4, 2, 1, 2, 1, 2, 4, 2, 3, 1, 3, 1, 3, 1, 3, 4, 1, 1, 4, 2, 1, 3]) rfl

private theorem hp235_15_13_2 : HalfPair4 (2 ^ 15 * 3 ^ 13 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 4, 4, 3, 1, 3, 3, 4, 1, 2, 1, 2, 2, 2, 2, 3, 4, 1, 2, 1, 1, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 1, 3, 3, 1, 4, 3, 3, 4, 1, 4, 1, 3, 1, 4, 4, 1, 1, 3, 4, 4]) rfl

private theorem hp235_15_14_1 : HalfPair4 (2 ^ 15 * 3 ^ 14 * 5 ^ 1) :=
  hp235_8_7_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_16_2_12 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 12) :=
  hp235_7_1_6.cone235_mul_four rfl rfl rfl

private theorem hp235_16_4_10 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 10) :=
  hp235_7_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_16_6_8 : HalfPair4 (2 ^ 16 * 3 ^ 6 * 5 ^ 8) :=
  hp235_7_3_4.cone235_mul_four rfl rfl rfl

private theorem hp235_16_8_6 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 6) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 3, 1, 2, 3, 1, 1, 3, 4, 1, 4, 4, 3, 1, 4, 3, 3, 4, 3, 4, 1, 1, 4, 3, 1, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 2, 3, 2, 1, 3, 1, 1, 4, 3, 4, 1, 2, 1, 3, 3, 4, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 1, 1, 3, 1]) rfl

private theorem hp235_16_10_4 : HalfPair4 (2 ^ 16 * 3 ^ 10 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 2, 4, 2, 3, 2, 2, 1, 3, 4, 2, 1, 3, 1, 4, 2, 1, 2, 2, 2, 1, 1, 4, 1, 3, 2, 3, 1, 4]) (v := [1, 3, 1, 4, 2, 1, 2, 1, 1, 1, 3, 1, 4, 3, 1, 2, 1, 2, 3, 2, 2, 1, 2, 4, 1, 4, 1, 1, 2, 2, 3, 1, 3, 2, 2, 1]) rfl

private theorem hp235_16_12_2 : HalfPair4 (2 ^ 16 * 3 ^ 12 * 5 ^ 2) :=
  hp235_7_6_1.cone235_mul_four rfl rfl rfl

private theorem hp235_17_1_12 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 4, 4, 2, 3, 1, 2, 1, 2, 2, 3, 1, 1, 3, 3, 4, 2, 1, 3, 3, 1, 3, 3, 1, 2, 2, 2, 2, 3, 3, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 3, 1, 2, 1, 1, 1, 3, 3, 4, 1, 3, 1, 1, 3, 1, 2, 1, 2, 1, 2, 3, 1, 3, 3, 1, 3, 4, 1, 4, 1, 3, 1, 3, 4]) rfl

private theorem hp235_17_4_9 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 9) :=
  hp235_9_2_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_5_8 : HalfPair4 (2 ^ 17 * 3 ^ 5 * 5 ^ 8) :=
  hp235_9_2_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_8_5 : HalfPair4 (2 ^ 17 * 3 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 4, 1, 2, 2, 2, 1, 2, 3, 4, 2, 3, 2, 4, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 3, 2, 2, 2, 3]) (v := [1, 2, 1, 3, 3, 1, 4, 4, 1, 4, 2, 1, 4, 3, 1, 3, 1, 1, 1, 2, 1, 1, 3, 2, 3, 1, 1, 3, 1, 1, 3, 1, 4, 1, 3, 1]) rfl

private theorem hp235_17_9_4 : HalfPair4 (2 ^ 17 * 3 ^ 9 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 4, 3, 3, 4, 1, 1, 3, 3, 3, 4, 1, 4, 4, 1, 3, 2, 4, 3, 1, 3, 1, 1, 4]) (v := [1, 3, 1, 3, 1, 3, 3, 4, 1, 2, 1, 2, 1, 1, 3, 1, 2, 1, 4, 3, 4, 1, 2, 2, 3, 1, 3, 4, 2, 3, 1, 1, 2, 1]) rfl

private theorem hp235_17_12_1 : HalfPair4 (2 ^ 17 * 3 ^ 12 * 5 ^ 1) :=
  hp235_9_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_18_4_8 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 8) :=
  hp235_8_2_4.cone235_mul_four rfl rfl rfl

private theorem hp235_18_8_4 : HalfPair4 (2 ^ 18 * 3 ^ 8 * 5 ^ 4) :=
  hp235_8_4_2.cone235_mul_four rfl rfl rfl

private theorem hp235_19_1_10 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 10) :=
  hp235_10_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_2_9 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 9) :=
  hp235_10_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_3_8 : HalfPair4 (2 ^ 19 * 3 ^ 3 * 5 ^ 8) :=
  hp235_10_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_8_3 : HalfPair4 (2 ^ 19 * 3 ^ 8 * 5 ^ 3) :=
  hp235_10_4_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_9_2 : HalfPair4 (2 ^ 19 * 3 ^ 9 * 5 ^ 2) :=
  hp235_10_4_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_10_1 : HalfPair4 (2 ^ 19 * 3 ^ 10 * 5 ^ 1) :=
  hp235_10_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_20_2_8 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 8) :=
  hp235_9_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_20_8_2 : HalfPair4 (2 ^ 20 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 1, 2, 3, 2, 2, 1, 1, 3, 1, 1, 1, 3, 1, 3, 2, 3, 1, 1, 3, 4, 1, 3, 2, 4, 2, 4]) (v := [1, 3, 2, 1, 3, 2, 1, 3, 1, 4, 1, 1, 3, 2, 3, 2, 3, 1, 3, 1, 1, 3, 1, 4, 3, 1, 1, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_21_1_8 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 8) :=
  hp235_11_0_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_8_1 : HalfPair4 (2 ^ 21 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 4, 1, 3, 1, 2, 3, 1, 2, 4, 1, 4, 2, 4, 2, 4, 1, 3, 1]) (v := [1, 2, 1, 2, 3, 2, 3, 2, 4, 1, 1, 2, 2, 3, 2, 1, 3, 2, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 3]) rfl

private theorem hp235_23_1_6 : HalfPair4 (2 ^ 23 * 3 ^ 1 * 5 ^ 6) :=
  hp235_12_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_2_5 : HalfPair4 (2 ^ 23 * 3 ^ 2 * 5 ^ 5) :=
  hp235_12_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_3_4 : HalfPair4 (2 ^ 23 * 3 ^ 3 * 5 ^ 4) :=
  hp235_12_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_4_3 : HalfPair4 (2 ^ 23 * 3 ^ 4 * 5 ^ 3) :=
  hp235_12_2_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_5_2 : HalfPair4 (2 ^ 23 * 3 ^ 5 * 5 ^ 2) :=
  hp235_12_2_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_6_1 : HalfPair4 (2 ^ 23 * 3 ^ 6 * 5 ^ 1) :=
  hp235_12_3_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_24_2_4 : HalfPair4 (2 ^ 24 * 3 ^ 2 * 5 ^ 4) :=
  hp235_11_1_2.cone235_mul_four rfl rfl rfl

private theorem hp235_24_4_2 : HalfPair4 (2 ^ 24 * 3 ^ 4 * 5 ^ 2) :=
  hp235_11_2_1.cone235_mul_four rfl rfl rfl

private theorem hp235_25_1_4 : HalfPair4 (2 ^ 25 * 3 ^ 1 * 5 ^ 4) :=
  hp235_13_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_4_1 : HalfPair4 (2 ^ 25 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 4, 4, 3, 2, 1, 4, 3, 1, 3, 2, 3, 3, 3, 1, 4, 3, 1, 1, 1, 3]) (v := [1, 3, 1, 4, 1, 3, 4, 4, 1, 2, 3, 4, 2, 3, 1, 3, 1, 2, 1, 3, 4, 1, 3, 2, 3, 1]) rfl

private theorem hp235_27_1_2 : HalfPair4 (2 ^ 27 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 3, 4, 2, 2, 1, 1, 4, 4, 1, 4, 3, 1, 3, 4, 2, 2, 2, 2, 1, 2, 3, 1]) (v := [1, 2, 1, 2, 1, 4, 3, 1, 4, 1, 1, 2, 1, 4, 3, 4, 2, 4, 3, 1, 4, 1, 4, 2, 1, 3]) rfl

private theorem hp235_27_2_1 : HalfPair4 (2 ^ 27 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 1, 2, 3, 2, 2, 1, 3, 4, 3, 1, 4, 3, 4, 1, 3, 1, 4, 2, 1, 2, 1]) (v := [1, 3, 3, 4, 2, 1, 3, 1, 4, 3, 1, 2, 1, 3, 3, 4, 1, 4, 3, 2, 2, 1, 2, 4]) rfl

private theorem hp235_9_2_20 : HalfPair4 (2 ^ 9 * 3 ^ 2 * 5 ^ 20) :=
  hp235_5_0_10.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_9_4_18 : HalfPair4 (2 ^ 9 * 3 ^ 4 * 5 ^ 18) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 2, 3, 4, 2, 3, 4, 3, 2, 2, 2, 3, 4, 4, 3, 1, 3, 4, 1, 2, 2, 2, 2, 2, 1, 2, 3, 1, 1, 1, 2, 1, 2, 3, 4, 1, 1, 1, 3]) (v := [1, 2, 1, 4, 3, 1, 1, 1, 4, 3, 1, 3, 1, 3, 1, 3, 1, 4, 1, 3, 1, 3, 1, 2, 1, 3, 3, 1, 4, 4, 1, 4, 1, 4, 2, 1, 3, 2, 4, 2, 1, 4, 3, 2, 3, 1]) rfl

private theorem hp235_9_6_16 : HalfPair4 (2 ^ 9 * 3 ^ 6 * 5 ^ 16) :=
  hp235_4_3_8.cone235_mul_two rfl rfl rfl

private theorem hp235_9_16_6 : HalfPair4 (2 ^ 9 * 3 ^ 16 * 5 ^ 6) :=
  hp235_4_8_3.cone235_mul_two rfl rfl rfl

private theorem hp235_9_18_4 : HalfPair4 (2 ^ 9 * 3 ^ 18 * 5 ^ 4) :=
  hp235_5_8_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_9_20_2 : HalfPair4 (2 ^ 9 * 3 ^ 20 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 4, 4, 3, 2, 2, 1, 3, 3, 1, 1, 4, 1, 3, 1, 1, 3, 1, 4, 4, 2, 1, 2, 1, 1, 4, 3, 4, 1, 3, 1]) (v := [1, 2, 2, 2, 1, 3, 1, 2, 1, 3, 1, 3, 1, 4, 3, 1, 3, 1, 1, 2, 2, 3, 1, 1, 3, 4, 1, 2, 1, 2, 4, 1, 1, 2, 1, 2, 1, 2, 2, 3]) rfl

private theorem hp235_10_1_20 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 20) :=
  hp235_5_0_10.cone235_mul_three rfl rfl rfl

private theorem hp235_10_4_17 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 17) :=
  hp235_5_2_8.cone235_mul_five rfl rfl rfl

private theorem hp235_10_5_16 : HalfPair4 (2 ^ 10 * 3 ^ 5 * 5 ^ 16) :=
  hp235_5_2_8.cone235_mul_three rfl rfl rfl

private theorem hp235_10_16_5 : HalfPair4 (2 ^ 10 * 3 ^ 16 * 5 ^ 5) :=
  hp235_5_8_2.cone235_mul_five rfl rfl rfl

private theorem hp235_10_17_4 : HalfPair4 (2 ^ 10 * 3 ^ 17 * 5 ^ 4) :=
  hp235_5_8_2.cone235_mul_three rfl rfl rfl

private theorem hp235_10_20_1 : HalfPair4 (2 ^ 10 * 3 ^ 20 * 5 ^ 1) :=
  hp235_5_10_0.cone235_mul_five rfl rfl rfl

private theorem hp235_11_4_16 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 16) :=
  hp235_5_2_8.cone235_mul_two rfl rfl rfl

private theorem hp235_11_16_4 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 4) :=
  hp235_5_8_2.cone235_mul_two rfl rfl rfl

private theorem hp235_12_1_18 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 18) :=
  halfPair4_of_check (w := [4, 4, 4, 3, 3, 4, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 1, 1, 3, 2, 3, 1, 2, 3, 1, 2, 3, 2, 3, 1, 3, 1, 1, 3, 1, 1, 4, 4, 4, 1, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 1, 4, 3, 1, 4, 1, 4, 3, 4, 1, 4, 2, 3, 1, 1, 1, 3, 2, 1, 3, 2, 1, 3, 1, 3, 2, 3, 1, 1, 3, 1, 1, 2, 1, 3, 1, 2, 2, 2, 1]) rfl

private theorem hp235_12_2_17 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 17) :=
  hp235_6_1_8.cone235_mul_five rfl rfl rfl

private theorem hp235_12_3_16 : HalfPair4 (2 ^ 12 * 3 ^ 3 * 5 ^ 16) :=
  hp235_6_1_8.cone235_mul_three rfl rfl rfl

private theorem hp235_12_16_3 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 3) :=
  hp235_6_8_1.cone235_mul_five rfl rfl rfl

private theorem hp235_12_17_2 : HalfPair4 (2 ^ 12 * 3 ^ 17 * 5 ^ 2) :=
  hp235_6_8_1.cone235_mul_three rfl rfl rfl

private theorem hp235_12_18_1 : HalfPair4 (2 ^ 12 * 3 ^ 18 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 4, 2, 2, 2, 4, 3, 4, 1, 3, 3, 1, 3, 2, 4, 3, 1, 2, 1, 2, 3, 1, 2, 3, 2, 2, 2, 2, 1]) (v := [1, 3, 2, 1, 4, 3, 1, 4, 1, 3, 4, 1, 4, 3, 1, 3, 3, 1, 1, 1, 2, 1, 3, 4, 2, 1, 3, 2, 1, 3, 1, 4, 1, 4]) rfl

private theorem hp235_13_2_16 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 16) :=
  hp235_6_1_8.cone235_mul_two rfl rfl rfl

private theorem hp235_13_16_2 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 2) :=
  hp235_6_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_14_1_16 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 16) :=
  hp235_7_0_8.cone235_mul_three rfl rfl rfl

private theorem hp235_14_16_1 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 1) :=
  hp235_7_8_0.cone235_mul_five rfl rfl rfl

private theorem hp235_16_1_14 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 14) :=
  hp235_8_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_16_2_13 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 13) :=
  hp235_8_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_16_3_12 : HalfPair4 (2 ^ 16 * 3 ^ 3 * 5 ^ 12) :=
  hp235_8_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_16_4_11 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 11) :=
  hp235_8_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_16_5_10 : HalfPair4 (2 ^ 16 * 3 ^ 5 * 5 ^ 10) :=
  hp235_8_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_16_6_9 : HalfPair4 (2 ^ 16 * 3 ^ 6 * 5 ^ 9) :=
  hp235_8_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_16_7_8 : HalfPair4 (2 ^ 16 * 3 ^ 7 * 5 ^ 8) :=
  hp235_8_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_16_8_7 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 7) :=
  hp235_8_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_16_9_6 : HalfPair4 (2 ^ 16 * 3 ^ 9 * 5 ^ 6) :=
  hp235_8_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_16_10_5 : HalfPair4 (2 ^ 16 * 3 ^ 10 * 5 ^ 5) :=
  hp235_8_5_2.cone235_mul_five rfl rfl rfl

private theorem hp235_16_11_4 : HalfPair4 (2 ^ 16 * 3 ^ 11 * 5 ^ 4) :=
  hp235_8_5_2.cone235_mul_three rfl rfl rfl

private theorem hp235_16_12_3 : HalfPair4 (2 ^ 16 * 3 ^ 12 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 4, 3, 3, 1, 3, 3, 2, 2, 1, 1, 1, 3, 1, 1, 2, 1, 2, 3, 4, 1, 1, 1, 2, 1, 1, 3, 1, 2, 3, 2, 2, 1]) (v := [1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 3, 1, 3, 1, 4, 2, 3, 1, 1, 4, 2, 1, 4, 3, 2, 4, 1, 1, 3, 2, 1, 3, 1, 4]) rfl

private theorem hp235_16_13_2 : HalfPair4 (2 ^ 16 * 3 ^ 13 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 3, 4, 2, 3, 1, 2, 3, 1, 2, 1, 2, 1, 2, 4, 3, 1, 2, 1, 4, 3, 1, 3, 1, 4, 3, 1, 3, 1]) (v := [1, 3, 3, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 2, 1, 3, 3, 4, 2, 1, 2, 1, 3, 4, 4, 1, 3, 4, 3, 4, 2, 3]) rfl

private theorem hp235_16_14_1 : HalfPair4 (2 ^ 16 * 3 ^ 14 * 5 ^ 1) :=
  hp235_8_7_0.cone235_mul_five rfl rfl rfl

private theorem hp235_17_2_12 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 12) :=
  hp235_8_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_17_4_10 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 10) :=
  hp235_8_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_17_6_8 : HalfPair4 (2 ^ 17 * 3 ^ 6 * 5 ^ 8) :=
  hp235_8_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_17_8_6 : HalfPair4 (2 ^ 17 * 3 ^ 8 * 5 ^ 6) :=
  hp235_8_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_17_10_4 : HalfPair4 (2 ^ 17 * 3 ^ 10 * 5 ^ 4) :=
  hp235_8_5_2.cone235_mul_two rfl rfl rfl

private theorem hp235_17_12_2 : HalfPair4 (2 ^ 17 * 3 ^ 12 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 1, 3, 2, 1, 4, 3, 4, 1, 3, 1, 1, 3, 4, 1, 3, 2, 1, 2, 1, 2, 3, 2, 2, 1, 2, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 3, 1, 2, 3, 4, 1, 4, 3, 1, 1, 3, 1, 4, 3, 1, 2, 4, 2, 1, 3, 1, 4, 3, 4]) rfl

private theorem hp235_18_1_12 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 12) :=
  halfPair4_of_check (w := [4, 3, 1, 4, 3, 2, 4, 3, 1, 2, 1, 2, 1, 3, 1, 3, 1, 2, 4, 1, 4, 1, 1, 4, 4, 3, 1, 1, 2, 2, 3, 1, 3, 1, 3, 1, 2, 1]) (v := [1, 2, 1, 3, 3, 4, 1, 1, 1, 2, 1, 3, 4, 3, 3, 2, 3, 2, 1, 2, 2, 2, 1, 1, 3, 4, 4, 1, 1, 4, 1, 3, 2, 3, 4, 4]) rfl

private theorem hp235_18_4_9 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 9) :=
  hp235_9_2_4.cone235_mul_five rfl rfl rfl

private theorem hp235_18_5_8 : HalfPair4 (2 ^ 18 * 3 ^ 5 * 5 ^ 8) :=
  hp235_9_2_4.cone235_mul_three rfl rfl rfl

private theorem hp235_18_8_5 : HalfPair4 (2 ^ 18 * 3 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 2, 1, 2, 2, 3, 2, 4, 3, 4, 1, 4, 4, 3, 4, 1, 3, 1, 4, 4, 3, 2, 4, 1, 4]) (v := [1, 2, 1, 2, 1, 3, 3, 4, 1, 3, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 1, 3, 1, 4, 3, 4, 3, 4, 4, 1, 1, 1, 2, 2, 2, 1]) rfl

private theorem hp235_18_9_4 : HalfPair4 (2 ^ 18 * 3 ^ 9 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 3, 2, 2, 1, 2, 3, 2, 3, 2, 4, 2, 1, 3, 2, 4, 1, 4, 2, 1, 3, 1, 4, 2, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 1, 1, 3, 1, 4, 2, 1, 3, 1, 3, 1, 1, 1, 2, 1, 2, 3, 1, 1, 1, 2, 2, 2, 1, 2, 3, 2, 2, 1, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp235_18_12_1 : HalfPair4 (2 ^ 18 * 3 ^ 12 * 5 ^ 1) :=
  hp235_9_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_19_4_8 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 8) :=
  hp235_9_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_19_8_4 : HalfPair4 (2 ^ 19 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 1, 3, 2, 1, 2, 1, 4, 3, 2, 2, 1, 3, 1, 3, 1, 3, 1, 4, 4, 2, 1, 3, 4, 1, 2, 2, 2, 1]) (v := [1, 2, 2, 2, 1, 4, 3, 1, 2, 4, 4, 1, 3, 1, 4, 4, 3, 2, 3, 4, 1, 2, 1, 2, 3, 1, 4, 4, 1, 4]) rfl

private theorem hp235_20_1_10 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 10) :=
  hp235_10_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_20_2_9 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 9) :=
  hp235_10_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_20_3_8 : HalfPair4 (2 ^ 20 * 3 ^ 3 * 5 ^ 8) :=
  hp235_10_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_20_8_3 : HalfPair4 (2 ^ 20 * 3 ^ 8 * 5 ^ 3) :=
  hp235_10_4_1.cone235_mul_five rfl rfl rfl

private theorem hp235_20_9_2 : HalfPair4 (2 ^ 20 * 3 ^ 9 * 5 ^ 2) :=
  hp235_10_4_1.cone235_mul_three rfl rfl rfl

private theorem hp235_20_10_1 : HalfPair4 (2 ^ 20 * 3 ^ 10 * 5 ^ 1) :=
  hp235_10_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_21_2_8 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 8) :=
  hp235_10_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_21_8_2 : HalfPair4 (2 ^ 21 * 3 ^ 8 * 5 ^ 2) :=
  hp235_10_4_1.cone235_mul_two rfl rfl rfl

private theorem hp235_22_1_8 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 8) :=
  hp235_11_0_4.cone235_mul_three rfl rfl rfl

private theorem hp235_22_8_1 : HalfPair4 (2 ^ 22 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 2, 4, 2, 3, 2, 2, 2, 3, 2, 1, 2, 2, 2, 2, 3, 3, 3, 1, 1, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 4, 3, 1, 1, 1, 2, 1, 1, 1, 3, 1, 4, 1, 3, 1, 2, 4, 1, 4, 1, 3, 1, 2, 1, 3, 2, 3, 1, 1, 3, 1]) rfl

private theorem hp235_24_1_6 : HalfPair4 (2 ^ 24 * 3 ^ 1 * 5 ^ 6) :=
  hp235_12_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_24_2_5 : HalfPair4 (2 ^ 24 * 3 ^ 2 * 5 ^ 5) :=
  hp235_12_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_24_3_4 : HalfPair4 (2 ^ 24 * 3 ^ 3 * 5 ^ 4) :=
  hp235_12_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_24_4_3 : HalfPair4 (2 ^ 24 * 3 ^ 4 * 5 ^ 3) :=
  hp235_12_2_1.cone235_mul_five rfl rfl rfl

private theorem hp235_24_5_2 : HalfPair4 (2 ^ 24 * 3 ^ 5 * 5 ^ 2) :=
  hp235_12_2_1.cone235_mul_three rfl rfl rfl

private theorem hp235_24_6_1 : HalfPair4 (2 ^ 24 * 3 ^ 6 * 5 ^ 1) :=
  hp235_12_3_0.cone235_mul_five rfl rfl rfl

private theorem hp235_25_2_4 : HalfPair4 (2 ^ 25 * 3 ^ 2 * 5 ^ 4) :=
  hp235_12_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_25_4_2 : HalfPair4 (2 ^ 25 * 3 ^ 4 * 5 ^ 2) :=
  hp235_12_2_1.cone235_mul_two rfl rfl rfl

private theorem hp235_26_1_4 : HalfPair4 (2 ^ 26 * 3 ^ 1 * 5 ^ 4) :=
  hp235_13_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_26_4_1 : HalfPair4 (2 ^ 26 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 3, 1, 1, 3, 4, 1, 3, 1, 4, 1, 3, 1, 2, 4, 1, 3, 1, 1, 4, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 4, 1, 1, 3, 1, 4, 3, 2, 2, 2, 3, 2, 1, 2, 2, 3, 1, 1, 2, 2, 3, 2, 4]) rfl

private theorem hp235_28_1_2 : HalfPair4 (2 ^ 28 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 3, 1, 2, 3, 1, 2, 3, 1, 1, 4, 1, 3, 1, 1, 4, 1, 1, 2, 1, 2, 3, 4, 2, 3]) (v := [1, 3, 1, 3, 2, 3, 2, 1, 3, 2, 1, 3, 1, 1, 2, 2, 3, 1, 1, 2, 1, 1, 4, 2, 1, 4, 3, 1, 3, 1]) rfl

private theorem hp235_28_2_1 : HalfPair4 (2 ^ 28 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 3, 4, 3, 1, 2, 2, 2, 1, 3, 4, 1, 1, 2, 1, 3, 4, 3, 1, 3, 1, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 4, 1, 4, 3, 1, 2, 1, 1, 4, 3, 1, 2, 1, 3, 3, 2, 2, 1, 2, 4]) rfl

private theorem hp235_10_2_20 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 20) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 3, 4, 1, 1, 3, 3, 3, 2, 2, 2, 2, 1, 2, 3, 4, 2, 2, 1, 1, 4, 2, 1, 2, 2, 2, 1, 2, 3, 1, 1, 3, 1, 1, 1, 3, 1, 1, 2, 2, 4, 3, 4, 3, 1]) (v := [1, 3, 1, 4, 3, 1, 2, 1, 1, 3, 1, 2, 1, 3, 1, 4, 1, 4, 2, 1, 4, 3, 1, 4, 1, 1, 2, 1, 2, 4, 1, 4, 2, 1, 3, 1, 1, 3, 2, 3, 1, 1, 4, 1, 3, 4, 1, 3, 1, 3]) rfl

private theorem hp235_10_4_18 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 18) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 4, 4, 4, 1, 3, 4, 2, 3, 1, 2, 1, 3, 3, 4, 1, 1, 3, 4, 4, 2, 4, 4, 4, 1, 1, 3, 1, 1, 3, 2, 4, 3, 4, 4, 3, 1]) (v := [1, 3, 1, 1, 4, 4, 4, 3, 3, 1, 2, 1, 1, 1, 3, 3, 3, 1, 2, 1, 2, 1, 1, 3, 1, 3, 1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 1, 2, 1, 2, 1, 2, 1, 3, 1, 3]) rfl

private theorem hp235_10_6_16 : HalfPair4 (2 ^ 10 * 3 ^ 6 * 5 ^ 16) :=
  hp235_4_3_8.cone235_mul_four rfl rfl rfl

private theorem hp235_10_16_6 : HalfPair4 (2 ^ 10 * 3 ^ 16 * 5 ^ 6) :=
  hp235_4_8_3.cone235_mul_four rfl rfl rfl

private theorem hp235_10_18_4 : HalfPair4 (2 ^ 10 * 3 ^ 18 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 1, 3, 4, 4, 2, 3, 2, 3, 2, 1, 4, 3, 1, 3, 1, 1, 4, 3, 4, 1, 3, 4, 2, 3, 4, 3, 2, 3]) (v := [1, 2, 2, 2, 1, 3, 3, 1, 3, 1, 2, 1, 1, 1, 3, 1, 3, 1, 2, 3, 4, 2, 3, 1, 1, 2, 1, 2, 1, 2, 2, 4, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1]) rfl

private theorem hp235_10_20_2 : HalfPair4 (2 ^ 10 * 3 ^ 20 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 2, 3, 2, 2, 2, 2, 1, 4, 4, 2, 1, 3, 2, 3, 4, 1, 1, 3, 4, 1, 2, 3, 4, 2, 3, 1, 3, 2, 2, 1]) (v := [1, 3, 3, 1, 2, 1, 1, 1, 3, 1, 4, 1, 4, 4, 1, 2, 1, 2, 3, 1, 1, 1, 4, 3, 1, 1, 4, 3, 2, 1, 4, 3, 1, 3, 2, 3, 1, 4]) rfl

private theorem hp235_11_1_20 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 20) :=
  hp235_6_0_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_4_17 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 17) :=
  halfPair4_of_check (w := [4, 2, 4, 1, 3, 1, 4, 3, 2, 3, 2, 3, 2, 2, 2, 2, 1, 3, 1, 3, 4, 4, 1, 4, 2, 4, 1, 1, 4, 3, 2, 4, 3, 1, 3, 2, 1, 3, 2, 4]) (v := [1, 2, 1, 1, 1, 2, 2, 3, 4, 1, 3, 1, 3, 1, 1, 1, 3, 1, 4, 1, 4, 4, 3, 1, 3, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 3, 4, 1, 1, 1, 2, 1, 3, 3, 1, 2, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp235_11_5_16 : HalfPair4 (2 ^ 11 * 3 ^ 5 * 5 ^ 16) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 1, 3, 4, 3, 3, 2, 2, 2, 2, 1, 2, 3, 2, 3, 4, 1, 4, 3, 1, 3, 1, 3, 3, 2, 2, 1, 2, 1, 4, 3, 1, 4, 3, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 3, 2, 1, 3, 3, 1, 2, 1, 2, 1, 3, 1, 4, 1, 4, 2, 1, 3, 1, 3, 1, 4, 3, 4, 2, 3, 3, 1, 3, 1, 4, 3, 3, 4, 2, 2, 1, 3, 4, 2, 4]) rfl

private theorem hp235_11_16_5 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 5) :=
  hp235_6_8_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_17_4 : HalfPair4 (2 ^ 11 * 3 ^ 17 * 5 ^ 4) :=
  hp235_6_8_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_20_1 : HalfPair4 (2 ^ 11 * 3 ^ 20 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 4, 1, 2, 3, 2, 3, 4, 1, 2, 1, 2, 3, 2, 2, 1, 1, 4, 3, 1, 3, 2, 3, 1, 3, 1, 3, 1, 3, 1, 2, 3, 1]) (v := [1, 3, 2, 1, 4, 3, 2, 1, 3, 1, 3, 1, 4, 4, 2, 1, 3, 1, 4, 1, 1, 2, 1, 3, 3, 1, 1, 1, 3, 4, 3, 2, 3, 2, 1, 3]) rfl

private theorem hp235_12_4_16 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 16) :=
  hp235_5_2_8.cone235_mul_four rfl rfl rfl

private theorem hp235_12_16_4 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 4) :=
  hp235_5_8_2.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_18 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 18) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 1, 2, 1, 2, 3, 2, 2, 2, 2, 1, 1, 3, 1, 1, 3, 1, 2, 3, 1, 3, 1, 2, 1, 3, 1, 2, 1, 1, 3, 4, 4, 1, 3, 1, 2, 1, 2, 1, 3, 1, 1, 2, 1, 3, 3, 1]) (v := [1, 3, 1, 3, 1, 1, 4, 2, 1, 3, 1, 4, 1, 4, 1, 1, 3, 1, 1, 3, 2, 1, 3, 4, 4, 4, 4, 1, 1, 4, 4, 3, 4, 4, 3, 3, 1, 1, 4, 3, 1, 3]) rfl

private theorem hp235_13_2_17 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 17) :=
  hp235_7_1_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_3_16 : HalfPair4 (2 ^ 13 * 3 ^ 3 * 5 ^ 16) :=
  hp235_7_1_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_16_3 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 3) :=
  hp235_7_8_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_17_2 : HalfPair4 (2 ^ 13 * 3 ^ 17 * 5 ^ 2) :=
  hp235_7_8_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_18_1 : HalfPair4 (2 ^ 13 * 3 ^ 18 * 5 ^ 1) :=
  hp235_7_9_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_14_2_16 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 16) :=
  hp235_6_1_8.cone235_mul_four rfl rfl rfl

private theorem hp235_14_16_2 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 2) :=
  hp235_6_8_1.cone235_mul_four rfl rfl rfl

private theorem hp235_15_1_16 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 16) :=
  hp235_8_0_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_16_1 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 4, 2, 3, 2, 2, 1, 4, 3, 4, 4, 1, 1, 1, 3, 3, 3, 4, 2, 3, 3, 1, 3, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 1, 4, 4, 1, 4, 4, 3, 2, 3, 1, 2, 1, 4, 3, 1, 3, 1, 3, 3, 1, 1, 4]) rfl

private theorem hp235_17_1_14 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 14) :=
  hp235_9_0_7.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_2_13 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 13) :=
  hp235_9_1_6.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_3_12 : HalfPair4 (2 ^ 17 * 3 ^ 3 * 5 ^ 12) :=
  hp235_9_1_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_4_11 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 11) :=
  hp235_9_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_5_10 : HalfPair4 (2 ^ 17 * 3 ^ 5 * 5 ^ 10) :=
  hp235_9_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_6_9 : HalfPair4 (2 ^ 17 * 3 ^ 6 * 5 ^ 9) :=
  hp235_9_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_7_8 : HalfPair4 (2 ^ 17 * 3 ^ 7 * 5 ^ 8) :=
  hp235_9_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_8_7 : HalfPair4 (2 ^ 17 * 3 ^ 8 * 5 ^ 7) :=
  hp235_9_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_9_6 : HalfPair4 (2 ^ 17 * 3 ^ 9 * 5 ^ 6) :=
  hp235_9_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_10_5 : HalfPair4 (2 ^ 17 * 3 ^ 10 * 5 ^ 5) :=
  hp235_9_5_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_11_4 : HalfPair4 (2 ^ 17 * 3 ^ 11 * 5 ^ 4) :=
  hp235_9_5_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_12_3 : HalfPair4 (2 ^ 17 * 3 ^ 12 * 5 ^ 3) :=
  hp235_9_6_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_13_2 : HalfPair4 (2 ^ 17 * 3 ^ 13 * 5 ^ 2) :=
  hp235_9_6_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_14_1 : HalfPair4 (2 ^ 17 * 3 ^ 14 * 5 ^ 1) :=
  hp235_9_7_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_18_2_12 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 12) :=
  hp235_8_1_6.cone235_mul_four rfl rfl rfl

private theorem hp235_18_4_10 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 10) :=
  hp235_8_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_18_6_8 : HalfPair4 (2 ^ 18 * 3 ^ 6 * 5 ^ 8) :=
  hp235_8_3_4.cone235_mul_four rfl rfl rfl

private theorem hp235_18_8_6 : HalfPair4 (2 ^ 18 * 3 ^ 8 * 5 ^ 6) :=
  hp235_8_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_18_10_4 : HalfPair4 (2 ^ 18 * 3 ^ 10 * 5 ^ 4) :=
  hp235_8_5_2.cone235_mul_four rfl rfl rfl

private theorem hp235_18_12_2 : HalfPair4 (2 ^ 18 * 3 ^ 12 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 4, 2, 1, 2, 1, 2, 3, 1, 2, 4, 2, 1, 3, 4, 1, 4, 3, 1, 3, 4, 4, 2, 2, 1, 1, 3, 1]) (v := [1, 2, 2, 3, 3, 1, 2, 1, 2, 4, 2, 1, 3, 2, 1, 2, 1, 2, 3, 1, 4, 3, 4, 2, 4, 4, 3, 1, 4, 1, 1, 3]) rfl

private theorem hp235_19_1_12 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 12) :=
  hp235_10_0_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_4_9 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 9) :=
  hp235_10_2_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_5_8 : HalfPair4 (2 ^ 19 * 3 ^ 5 * 5 ^ 8) :=
  hp235_10_2_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_8_5 : HalfPair4 (2 ^ 19 * 3 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 3, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 4, 4, 4, 1, 3, 4, 4, 1, 1, 1, 2, 2, 4, 3, 1, 3, 2, 2, 1]) (v := [1, 2, 2, 2, 2, 3, 1, 4, 1, 4, 2, 4, 2, 1, 2, 1, 3, 1, 2, 2, 4, 4, 3, 2, 4, 1, 3, 4, 2, 3, 1, 4]) rfl

private theorem hp235_19_9_4 : HalfPair4 (2 ^ 19 * 3 ^ 9 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 2, 1, 2, 3, 2, 2, 1, 2, 1, 2, 1, 1, 4, 2, 1, 3, 1, 1, 4, 3, 1, 1, 2, 2, 2, 1, 1, 1, 3, 2, 4, 1, 3, 1]) (v := [1, 3, 4, 4, 2, 1, 3, 1, 4, 3, 4, 1, 1, 2, 1, 2, 3, 1, 1, 3, 4, 1, 1, 4, 1, 4, 2, 3, 1, 1, 1, 2, 2, 3]) rfl

private theorem hp235_19_12_1 : HalfPair4 (2 ^ 19 * 3 ^ 12 * 5 ^ 1) :=
  hp235_10_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_20_4_8 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 8) :=
  hp235_9_2_4.cone235_mul_four rfl rfl rfl

private theorem hp235_20_8_4 : HalfPair4 (2 ^ 20 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 3, 1, 2, 2, 2, 1, 1, 3, 1, 2, 3, 4, 1, 1, 3, 1, 3, 1, 3, 3, 3, 4, 1, 1, 1, 4, 3, 2, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 3, 4, 1, 4, 1, 1, 3, 2, 1, 4, 3, 1, 1, 3, 4, 3, 1, 2, 1, 4, 3, 2, 3, 4, 1, 1, 1, 3]) rfl

private theorem hp235_21_1_10 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 10) :=
  hp235_11_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_2_9 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 9) :=
  hp235_11_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_3_8 : HalfPair4 (2 ^ 21 * 3 ^ 3 * 5 ^ 8) :=
  hp235_11_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_8_3 : HalfPair4 (2 ^ 21 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 2, 1, 2, 1, 2, 3, 1, 2, 3, 1, 2, 1, 3, 3, 3, 1, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 4, 3, 2, 4]) (v := [1, 3, 2, 1, 2, 1, 2, 4, 2, 1, 3, 2, 1, 3, 3, 3, 1, 2, 1, 3, 3, 4, 4, 4, 2, 3, 4, 1, 1, 1, 2, 1]) rfl

private theorem hp235_21_9_2 : HalfPair4 (2 ^ 21 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 3, 1, 2, 3, 2, 2, 2, 2, 1, 3, 1, 3, 2, 1, 2, 1, 3, 3, 1, 1, 4, 2, 4, 3, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 2, 1, 3, 2, 1, 3, 1, 4, 1, 4, 4, 3, 1, 2, 4, 3, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp235_21_10_1 : HalfPair4 (2 ^ 21 * 3 ^ 10 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 1, 1, 2, 1, 2, 3, 2, 2, 2, 3, 2, 3, 2, 4, 4, 3, 1, 1, 2, 1, 4, 4, 1, 3, 4, 1, 1, 4]) (v := [1, 3, 2, 4, 2, 1, 3, 1, 4, 1, 3, 1, 1, 1, 3, 1, 3, 4, 4, 1, 1, 4, 4, 1, 2, 2, 4, 3, 1, 1, 2, 1]) rfl

private theorem hp235_22_2_8 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 8) :=
  hp235_10_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_22_8_2 : HalfPair4 (2 ^ 22 * 3 ^ 8 * 5 ^ 2) :=
  hp235_10_4_1.cone235_mul_four rfl rfl rfl

private theorem hp235_23_1_8 : HalfPair4 (2 ^ 23 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 4, 4, 3, 2, 2, 1, 1, 3, 1, 1, 4, 2, 4, 2, 3, 1, 1, 4, 2, 3, 2, 3, 1, 4, 4, 1, 2, 1]) (v := [1, 3, 1, 3, 1, 1, 1, 2, 1, 3, 1, 3, 1, 4, 1, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 3, 1, 3, 2, 2, 1, 4, 4]) rfl

private theorem hp235_23_8_1 : HalfPair4 (2 ^ 23 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 4, 4, 2, 2, 1, 3, 1, 3, 4, 3, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 4, 3, 3, 1, 1, 4]) (v := [1, 3, 3, 1, 4, 4, 3, 1, 4, 4, 3, 1, 3, 1, 3, 2, 4, 3, 4, 1, 1, 2, 1, 2, 1, 3, 1, 1, 2, 1]) rfl

private theorem hp235_25_1_6 : HalfPair4 (2 ^ 25 * 3 ^ 1 * 5 ^ 6) :=
  hp235_13_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_2_5 : HalfPair4 (2 ^ 25 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 2, 3, 1, 2, 4, 1, 4, 4, 1, 3, 3, 3, 1, 1, 4, 3, 1, 2, 1, 1, 1, 4, 3, 3, 3, 1]) (v := [1, 3, 3, 1, 2, 1, 1, 1, 3, 2, 1, 2, 2, 2, 1, 4, 3, 1, 2, 1, 3, 1, 1, 2, 1, 3, 4, 2, 3, 4, 1, 2, 1, 3]) rfl

private theorem hp235_25_3_4 : HalfPair4 (2 ^ 25 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 4, 3, 2, 3, 2, 2, 1, 1, 4, 3, 3, 1, 3, 1, 3, 3, 3, 1, 1, 4, 2, 3, 1, 2, 1, 3]) (v := [1, 3, 4, 3, 4, 1, 1, 1, 3, 1, 4, 1, 1, 2, 1, 2, 1, 3, 4, 3, 1, 2, 1, 3, 1, 1, 2, 1, 1, 1, 3, 3, 3, 1]) rfl

private theorem hp235_25_4_3 : HalfPair4 (2 ^ 25 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 4, 1, 3, 1, 2, 3, 1, 3, 1, 4, 3, 2, 1, 3, 1, 1, 3, 3, 4, 1, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 2, 3, 2, 1, 3, 4, 3, 4, 1, 2, 3, 1, 1, 3, 1, 2, 1, 2, 1, 1, 3, 1, 1, 4, 2, 4]) rfl

private theorem hp235_25_5_2 : HalfPair4 (2 ^ 25 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 3, 2, 1, 2, 2, 3, 1, 4, 4, 3, 1, 4, 3, 2, 3, 2, 4, 1, 1, 2, 1, 4, 3, 1]) (v := [1, 2, 1, 1, 3, 4, 1, 2, 4, 1, 3, 2, 2, 1, 3, 1, 3, 4, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 4, 4, 1, 3]) rfl

private theorem hp235_25_6_1 : HalfPair4 (2 ^ 25 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 3, 4, 1, 2, 3, 1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 4, 1, 2, 1, 1, 1, 3, 2, 4]) (v := [1, 2, 2, 2, 1, 3, 1, 4, 3, 2, 1, 3, 3, 4, 1, 4, 1, 4, 1, 3, 1, 4, 4, 2, 3, 1, 1, 1, 2, 1]) rfl

private theorem hp235_26_2_4 : HalfPair4 (2 ^ 26 * 3 ^ 2 * 5 ^ 4) :=
  hp235_12_1_2.cone235_mul_four rfl rfl rfl

private theorem hp235_26_4_2 : HalfPair4 (2 ^ 26 * 3 ^ 4 * 5 ^ 2) :=
  hp235_12_2_1.cone235_mul_four rfl rfl rfl

private theorem hp235_27_1_4 : HalfPair4 (2 ^ 27 * 3 ^ 1 * 5 ^ 4) :=
  hp235_14_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_4_1 : HalfPair4 (2 ^ 27 * 3 ^ 4 * 5 ^ 1) :=
  hp235_14_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_29_1_2 : HalfPair4 (2 ^ 29 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 1, 2, 3, 2, 3, 2, 1, 3, 2, 4, 1, 3, 4, 1, 1, 3, 1, 3, 1, 4, 3, 1, 3, 1]) (v := [1, 3, 2, 1, 3, 2, 1, 3, 1, 3, 1, 2, 3, 1, 1, 1, 2, 2, 4, 3, 1, 1, 3, 4, 3, 4, 2, 3]) rfl

private theorem hp235_29_2_1 : HalfPair4 (2 ^ 29 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 3, 4, 2, 1, 3, 4, 4, 4, 3, 1, 1, 4, 1, 3, 1, 3, 3, 1, 2, 4]) (v := [1, 2, 1, 2, 3, 1, 2, 1, 2, 1, 2, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1, 1, 2, 2, 3, 3, 1, 3, 2, 1, 2, 1]) rfl

private theorem hp235_10_1_22 : HalfPair4 (2 ^ 10 * 3 ^ 1 * 5 ^ 22) :=
  hp235_5_0_11.cone235_mul_three rfl rfl rfl

private theorem hp235_10_2_21 : HalfPair4 (2 ^ 10 * 3 ^ 2 * 5 ^ 21) :=
  hp235_5_1_10.cone235_mul_five rfl rfl rfl

private theorem hp235_10_3_20 : HalfPair4 (2 ^ 10 * 3 ^ 3 * 5 ^ 20) :=
  hp235_5_1_10.cone235_mul_three rfl rfl rfl

private theorem hp235_10_4_19 : HalfPair4 (2 ^ 10 * 3 ^ 4 * 5 ^ 19) :=
  hp235_5_2_9.cone235_mul_five rfl rfl rfl

private theorem hp235_10_5_18 : HalfPair4 (2 ^ 10 * 3 ^ 5 * 5 ^ 18) :=
  hp235_5_2_9.cone235_mul_three rfl rfl rfl

private theorem hp235_10_6_17 : HalfPair4 (2 ^ 10 * 3 ^ 6 * 5 ^ 17) :=
  hp235_5_3_8.cone235_mul_five rfl rfl rfl

private theorem hp235_10_7_16 : HalfPair4 (2 ^ 10 * 3 ^ 7 * 5 ^ 16) :=
  hp235_5_3_8.cone235_mul_three rfl rfl rfl

private theorem hp235_10_16_7 : HalfPair4 (2 ^ 10 * 3 ^ 16 * 5 ^ 7) :=
  hp235_5_8_3.cone235_mul_five rfl rfl rfl

private theorem hp235_10_17_6 : HalfPair4 (2 ^ 10 * 3 ^ 17 * 5 ^ 6) :=
  hp235_5_8_3.cone235_mul_three rfl rfl rfl

private theorem hp235_10_18_5 : HalfPair4 (2 ^ 10 * 3 ^ 18 * 5 ^ 5) :=
  hp235_5_9_2.cone235_mul_five rfl rfl rfl

private theorem hp235_10_19_4 : HalfPair4 (2 ^ 10 * 3 ^ 19 * 5 ^ 4) :=
  hp235_5_9_2.cone235_mul_three rfl rfl rfl

private theorem hp235_10_20_3 : HalfPair4 (2 ^ 10 * 3 ^ 20 * 5 ^ 3) :=
  hp235_5_10_1.cone235_mul_five rfl rfl rfl

private theorem hp235_10_21_2 : HalfPair4 (2 ^ 10 * 3 ^ 21 * 5 ^ 2) :=
  hp235_5_10_1.cone235_mul_three rfl rfl rfl

private theorem hp235_10_22_1 : HalfPair4 (2 ^ 10 * 3 ^ 22 * 5 ^ 1) :=
  hp235_5_11_0.cone235_mul_five rfl rfl rfl

private theorem hp235_11_2_20 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 20) :=
  hp235_5_1_10.cone235_mul_two rfl rfl rfl

private theorem hp235_11_4_18 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 18) :=
  hp235_5_2_9.cone235_mul_two rfl rfl rfl

private theorem hp235_11_6_16 : HalfPair4 (2 ^ 11 * 3 ^ 6 * 5 ^ 16) :=
  hp235_5_3_8.cone235_mul_two rfl rfl rfl

private theorem hp235_11_16_6 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 6) :=
  hp235_5_8_3.cone235_mul_two rfl rfl rfl

private theorem hp235_11_18_4 : HalfPair4 (2 ^ 11 * 3 ^ 18 * 5 ^ 4) :=
  hp235_5_9_2.cone235_mul_two rfl rfl rfl

private theorem hp235_11_20_2 : HalfPair4 (2 ^ 11 * 3 ^ 20 * 5 ^ 2) :=
  hp235_5_10_1.cone235_mul_two rfl rfl rfl

private theorem hp235_12_1_20 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 20) :=
  hp235_6_0_10.cone235_mul_three rfl rfl rfl

private theorem hp235_12_4_17 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 17) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 3, 3, 3, 1, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 2, 4, 3, 3, 1, 4, 3, 1, 2, 3, 1, 2, 3, 1]) (v := [1, 3, 4, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4, 1, 4, 1, 4, 1, 3, 4, 1, 2, 1, 3, 3, 4, 1, 1, 2, 1, 1, 4, 2, 1, 2, 1, 2, 1, 3, 4, 1, 3, 2, 1, 3, 2, 1, 3]) rfl

private theorem hp235_12_5_16 : HalfPair4 (2 ^ 12 * 3 ^ 5 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 2, 3, 1, 3, 3, 1, 2, 4, 3, 3, 2, 2, 2, 2, 2, 3, 1, 1, 2, 1, 2, 1, 3, 3, 3, 1, 3, 1, 3, 4, 4, 1, 1, 2, 2, 3, 1, 1, 2, 2, 2, 2, 3]) (v := [1, 2, 1, 1, 1, 3, 3, 1, 3, 2, 1, 2, 1, 2, 1, 3, 1, 4, 1, 4, 1, 3, 1, 1, 4, 3, 3, 1, 2, 1, 3, 4, 3, 1, 3, 1, 2, 1, 1, 4, 1, 3, 1, 1, 4, 1, 4, 1, 3, 1]) rfl

private theorem hp235_12_16_5 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 5) :=
  hp235_6_8_2.cone235_mul_five rfl rfl rfl

private theorem hp235_12_17_4 : HalfPair4 (2 ^ 12 * 3 ^ 17 * 5 ^ 4) :=
  hp235_6_8_2.cone235_mul_three rfl rfl rfl

private theorem hp235_12_20_1 : HalfPair4 (2 ^ 12 * 3 ^ 20 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 3, 4, 1, 4, 3, 1, 2, 1, 3, 1, 4, 1, 4, 1, 3, 1, 3, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1, 2, 3, 1, 3, 4, 2, 4]) (v := [1, 2, 1, 3, 1, 4, 3, 4, 1, 3, 3, 3, 2, 2, 2, 2, 2, 3, 4, 4, 2, 1, 3, 2, 4, 2, 1, 3, 3, 1, 2, 1, 1, 1, 2, 1]) rfl

private theorem hp235_13_4_16 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 16) :=
  hp235_7_1_8.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_13_16_4 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 4) :=
  hp235_6_8_2.cone235_mul_two rfl rfl rfl

private theorem hp235_14_1_18 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 18) :=
  halfPair4_of_check (w := [4, 2, 1, 3, 3, 4, 1, 4, 1, 4, 2, 3, 2, 2, 2, 3, 4, 1, 2, 1, 1, 3, 1, 1, 4, 3, 3, 1, 3, 4, 4, 3, 2, 2, 2, 3, 1, 3, 1, 4, 3, 1]) (v := [1, 2, 1, 2, 3, 1, 2, 1, 2, 2, 2, 2, 2, 1, 1, 1, 3, 1, 4, 1, 3, 1, 4, 4, 1, 1, 3, 1, 1, 2, 1, 2, 1, 3, 3, 1, 2, 1, 3, 1, 3, 1, 4, 1, 3, 2, 3, 4, 1, 3]) rfl

private theorem hp235_14_2_17 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 17) :=
  hp235_7_1_8.cone235_mul_five rfl rfl rfl

private theorem hp235_14_3_16 : HalfPair4 (2 ^ 14 * 3 ^ 3 * 5 ^ 16) :=
  hp235_7_1_8.cone235_mul_three rfl rfl rfl

private theorem hp235_14_16_3 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 3) :=
  hp235_7_8_1.cone235_mul_five rfl rfl rfl

private theorem hp235_14_17_2 : HalfPair4 (2 ^ 14 * 3 ^ 17 * 5 ^ 2) :=
  hp235_7_8_1.cone235_mul_three rfl rfl rfl

private theorem hp235_14_18_1 : HalfPair4 (2 ^ 14 * 3 ^ 18 * 5 ^ 1) :=
  hp235_7_9_0.cone235_mul_five rfl rfl rfl

private theorem hp235_15_2_16 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 16) :=
  hp235_7_1_8.cone235_mul_two rfl rfl rfl

private theorem hp235_15_16_2 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 2) :=
  hp235_7_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_16_1_16 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 16) :=
  hp235_8_0_8.cone235_mul_three rfl rfl rfl

private theorem hp235_16_16_1 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 4, 2, 2, 2, 3, 3, 3, 2, 2, 1, 2, 4, 1, 1, 2, 1, 2, 3, 1, 3, 4, 1, 1, 3, 1, 1, 2, 1, 4, 4]) (v := [1, 3, 2, 1, 4, 3, 1, 4, 1, 3, 1, 2, 1, 3, 1, 4, 2, 1, 2, 1, 1, 4, 2, 1, 3, 3, 1, 2, 1, 1, 3, 1, 1, 4, 4, 1, 2, 1]) rfl

private theorem hp235_18_1_14 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 14) :=
  hp235_9_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_18_2_13 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 13) :=
  hp235_9_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_18_3_12 : HalfPair4 (2 ^ 18 * 3 ^ 3 * 5 ^ 12) :=
  hp235_9_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_18_4_11 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 11) :=
  hp235_9_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_18_5_10 : HalfPair4 (2 ^ 18 * 3 ^ 5 * 5 ^ 10) :=
  hp235_9_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_18_6_9 : HalfPair4 (2 ^ 18 * 3 ^ 6 * 5 ^ 9) :=
  hp235_9_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_18_7_8 : HalfPair4 (2 ^ 18 * 3 ^ 7 * 5 ^ 8) :=
  hp235_9_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_18_8_7 : HalfPair4 (2 ^ 18 * 3 ^ 8 * 5 ^ 7) :=
  hp235_9_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_18_9_6 : HalfPair4 (2 ^ 18 * 3 ^ 9 * 5 ^ 6) :=
  hp235_9_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_18_10_5 : HalfPair4 (2 ^ 18 * 3 ^ 10 * 5 ^ 5) :=
  hp235_9_5_2.cone235_mul_five rfl rfl rfl

private theorem hp235_18_11_4 : HalfPair4 (2 ^ 18 * 3 ^ 11 * 5 ^ 4) :=
  hp235_9_5_2.cone235_mul_three rfl rfl rfl

private theorem hp235_18_12_3 : HalfPair4 (2 ^ 18 * 3 ^ 12 * 5 ^ 3) :=
  hp235_9_6_1.cone235_mul_five rfl rfl rfl

private theorem hp235_18_13_2 : HalfPair4 (2 ^ 18 * 3 ^ 13 * 5 ^ 2) :=
  hp235_9_6_1.cone235_mul_three rfl rfl rfl

private theorem hp235_18_14_1 : HalfPair4 (2 ^ 18 * 3 ^ 14 * 5 ^ 1) :=
  hp235_9_7_0.cone235_mul_five rfl rfl rfl

private theorem hp235_19_2_12 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 12) :=
  hp235_9_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_19_4_10 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 10) :=
  hp235_9_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_19_6_8 : HalfPair4 (2 ^ 19 * 3 ^ 6 * 5 ^ 8) :=
  hp235_9_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_19_8_6 : HalfPair4 (2 ^ 19 * 3 ^ 8 * 5 ^ 6) :=
  hp235_9_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_19_10_4 : HalfPair4 (2 ^ 19 * 3 ^ 10 * 5 ^ 4) :=
  hp235_9_5_2.cone235_mul_two rfl rfl rfl

private theorem hp235_19_12_2 : HalfPair4 (2 ^ 19 * 3 ^ 12 * 5 ^ 2) :=
  hp235_9_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_20_1_12 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 12) :=
  hp235_10_0_6.cone235_mul_three rfl rfl rfl

private theorem hp235_20_4_9 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 9) :=
  hp235_10_2_4.cone235_mul_five rfl rfl rfl

private theorem hp235_20_5_8 : HalfPair4 (2 ^ 20 * 3 ^ 5 * 5 ^ 8) :=
  hp235_10_2_4.cone235_mul_three rfl rfl rfl

private theorem hp235_20_8_5 : HalfPair4 (2 ^ 20 * 3 ^ 8 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 3, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 4, 2, 1, 2, 1, 1, 1, 2, 1, 1, 4, 2, 4, 1, 4, 1, 4, 4, 3, 1, 1, 3, 1]) (v := [1, 2, 1, 3, 3, 1, 3, 4, 1, 4, 2, 4, 1, 1, 2, 1, 2, 4, 2, 4, 1, 1, 2, 1, 1, 1, 2, 2, 2, 2, 2, 1, 3, 1, 3, 1, 1, 3]) rfl

private theorem hp235_20_9_4 : HalfPair4 (2 ^ 20 * 3 ^ 9 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 1, 1, 3, 2, 2, 2, 2, 1, 2, 4, 4, 1, 2, 1, 2, 3, 1, 1, 4, 2, 1, 4, 3, 4, 1, 2, 1, 2, 3, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 1, 1, 3, 1, 4, 1, 4, 2, 1, 2, 1, 4, 4, 2, 1, 3, 1, 1, 2, 1, 2, 3, 4, 1, 4, 4, 2, 1, 3]) rfl

private theorem hp235_20_12_1 : HalfPair4 (2 ^ 20 * 3 ^ 12 * 5 ^ 1) :=
  hp235_10_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_21_4_8 : HalfPair4 (2 ^ 21 * 3 ^ 4 * 5 ^ 8) :=
  hp235_10_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_21_8_4 : HalfPair4 (2 ^ 21 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 4, 4, 1, 2, 2, 3, 1, 3, 1, 1, 3, 1, 3, 3, 4, 4, 1, 2, 1, 3, 3, 4, 1, 1, 2, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 2, 2, 1, 4, 4, 1, 3, 2, 3, 1, 1, 3, 3, 1, 4, 4, 3, 3, 3, 1, 2, 1, 2, 1, 1, 4, 2, 4]) rfl

private theorem hp235_22_1_10 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 10) :=
  hp235_11_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_22_2_9 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 9) :=
  hp235_11_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_22_3_8 : HalfPair4 (2 ^ 22 * 3 ^ 3 * 5 ^ 8) :=
  hp235_11_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_22_8_3 : HalfPair4 (2 ^ 22 * 3 ^ 8 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 3, 4, 1, 4, 3, 3, 2, 2, 2, 4, 4, 4, 3, 4, 1, 2, 1, 1, 4, 3, 4, 3, 1, 2, 1, 1, 4]) (v := [1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 3, 1, 4, 1, 3, 4, 4, 4, 1, 4, 4, 1, 1, 2, 1, 2, 1, 2, 1, 3, 4, 1, 1, 2, 1]) rfl

private theorem hp235_22_9_2 : HalfPair4 (2 ^ 22 * 3 ^ 9 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 2, 1, 2, 1, 3, 3, 1, 1, 3, 2, 3, 1, 3, 2, 4, 3, 3, 1, 2, 1, 2, 4, 1, 4, 2, 1, 2, 1]) (v := [1, 3, 1, 3, 4, 1, 2, 4, 3, 1, 3, 1, 1, 3, 1, 3, 2, 3, 1, 3, 4, 1, 3, 4, 2, 1, 2, 2, 2, 1, 2, 4]) rfl

private theorem hp235_22_10_1 : HalfPair4 (2 ^ 22 * 3 ^ 10 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 2, 2, 2, 2, 3, 4, 3, 1, 1, 3, 2, 2, 2, 2, 1, 2, 3, 1, 1, 4, 1, 4, 4, 1, 3]) (v := [1, 2, 2, 4, 3, 1, 4, 1, 4, 1, 3, 1, 3, 1, 3, 1, 1, 3, 1, 4, 1, 4, 2, 1, 3, 1, 1, 2, 2, 2, 1, 4, 3, 1]) rfl

private theorem hp235_23_2_8 : HalfPair4 (2 ^ 23 * 3 ^ 2 * 5 ^ 8) :=
  hp235_11_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_23_8_2 : HalfPair4 (2 ^ 23 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 1, 4, 3, 2, 4, 3, 3, 2, 2, 1, 3, 3, 1, 2, 1, 3, 2, 3, 1, 4, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 2, 3, 4, 1, 1, 1, 2, 1, 2, 1, 3, 1, 4, 3, 1, 3, 3, 3, 1, 1, 1, 3, 4, 1, 3, 2, 4]) rfl

private theorem hp235_24_1_8 : HalfPair4 (2 ^ 24 * 3 ^ 1 * 5 ^ 8) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 2, 4, 2, 3, 1, 2, 3, 1, 4, 3, 2, 3, 2, 1, 2, 2, 3, 3, 1, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 3]) (v := [1, 3, 1, 4, 2, 1, 2, 1, 1, 1, 3, 2, 1, 3, 4, 1, 3, 1, 3, 1, 2, 4, 1, 3, 1, 3, 3, 1, 1, 3, 2, 3, 1, 1, 3, 2, 3, 1]) rfl

private theorem hp235_24_8_1 : HalfPair4 (2 ^ 24 * 3 ^ 8 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 2, 1, 2, 4, 2, 1, 3, 4, 1, 3, 2, 4, 2, 3, 1, 3, 1, 2, 1, 1, 3, 2, 2, 2, 2, 1, 3, 4]) (v := [1, 3, 1, 4, 2, 1, 2, 1, 2, 3, 1, 4, 3, 1, 1, 1, 2, 1, 1, 1, 3, 4, 4, 1, 1, 3, 1, 4, 1, 4, 3, 1, 2, 1]) rfl

private theorem hp235_26_1_6 : HalfPair4 (2 ^ 26 * 3 ^ 1 * 5 ^ 6) :=
  hp235_13_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_26_2_5 : HalfPair4 (2 ^ 26 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 2, 2, 2, 3, 3, 3, 4, 1, 1, 3, 4, 1, 1, 3, 1, 1, 3, 1, 3, 1, 4, 3, 3, 3, 2, 3, 3, 1, 3]) (v := [1, 3, 1, 4, 1, 3, 1, 2, 1, 4, 3, 1, 1, 4, 3, 1, 1, 3, 1, 1, 3, 4, 3, 4, 1, 2, 1, 3, 1, 3, 1, 3, 3, 1]) rfl

private theorem hp235_26_3_4 : HalfPair4 (2 ^ 26 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 2, 3, 2, 2, 2, 2, 2, 2, 1, 2, 1, 4, 3, 4, 1, 2, 2, 2, 2, 2, 2, 3, 1, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 1, 3, 1, 1, 1, 3, 1, 4, 1, 4, 1, 4, 3, 3, 4, 1, 4, 4, 1, 4, 1, 4, 1, 3, 2, 2, 1, 2, 4]) rfl

private theorem hp235_26_4_3 : HalfPair4 (2 ^ 26 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 3, 2, 2, 2, 2, 1, 1, 3, 1, 4, 3, 1, 3, 3, 1, 1, 1, 2, 1, 4, 3, 1, 2, 1, 2, 1, 1, 4]) (v := [1, 3, 1, 3, 1, 2, 1, 3, 1, 4, 1, 4, 1, 1, 3, 4, 1, 3, 3, 1, 3, 2, 4, 4, 1, 3, 3, 4, 1, 1, 2, 1]) rfl

private theorem hp235_26_5_2 : HalfPair4 (2 ^ 26 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 4, 3, 4, 1, 3, 3, 2, 2, 2, 2, 1, 1, 1, 3, 2, 1, 2, 1, 1, 3, 1, 3, 3, 1, 1, 1, 2, 1, 3, 3, 1]) (v := [1, 2, 1, 3, 1, 4, 3, 3, 1, 3, 1, 4, 1, 4, 2, 3, 1, 2, 4, 1, 1, 3, 3, 1, 3, 2, 4, 3, 1, 3]) rfl

private theorem hp235_26_6_1 : HalfPair4 (2 ^ 26 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 1, 3, 2, 3, 2, 2, 1, 1, 1, 3, 4, 3, 2, 4, 3, 1, 1, 3, 3, 3, 1, 4, 3, 1]) (v := [1, 2, 2, 2, 1, 3, 3, 1, 1, 1, 3, 1, 4, 2, 3, 1, 3, 1, 3, 1, 3, 4, 1, 1, 3, 1, 2, 1, 3, 4, 1, 3]) rfl

private theorem hp235_27_2_4 : HalfPair4 (2 ^ 27 * 3 ^ 2 * 5 ^ 4) :=
  hp235_14_0_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_27_4_2 : HalfPair4 (2 ^ 27 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 4, 4, 4, 3, 1, 2, 1, 2, 1, 1, 4, 1, 1, 3, 4, 3, 4, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1]) (v := [1, 2, 1, 3, 1, 2, 1, 3, 1, 3, 3, 4, 1, 1, 2, 1, 1, 3, 1, 3, 1, 4, 3, 1, 3, 1, 1, 3, 1, 1, 4, 1, 1, 3]) rfl

private theorem hp235_28_1_4 : HalfPair4 (2 ^ 28 * 3 ^ 1 * 5 ^ 4) :=
  hp235_14_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_28_4_1 : HalfPair4 (2 ^ 28 * 3 ^ 4 * 5 ^ 1) :=
  hp235_14_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_30_1_2 : HalfPair4 (2 ^ 30 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 1, 2, 1, 1, 3, 2, 2, 2, 2, 2, 3, 4, 1, 4, 3, 3, 1, 2, 1, 1, 3, 1, 1, 4, 2, 1, 2, 1]) (v := [1, 2, 1, 2, 4, 1, 1, 3, 1, 4, 1, 4, 1, 3, 1, 4, 3, 4, 1, 3, 4, 1, 1, 3, 1, 1, 2, 1, 2, 4]) rfl

private theorem hp235_30_2_1 : HalfPair4 (2 ^ 30 * 3 ^ 2 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 4, 2, 2, 1, 2, 3, 1, 2, 3, 2, 2, 1, 3, 1, 2, 1, 1, 1, 2, 1, 4, 4, 1, 4]) (v := [1, 2, 2, 4, 4, 3, 1, 4, 2, 1, 3, 2, 1, 3, 1, 4, 4, 4, 2, 4, 4, 1, 2, 2, 2, 1]) rfl

private theorem hp235_10_8_16 : HalfPair4 (2 ^ 10 * 3 ^ 8 * 5 ^ 16) :=
  hp235_4_4_8.cone235_mul_four rfl rfl rfl

private theorem hp235_10_16_8 : HalfPair4 (2 ^ 10 * 3 ^ 16 * 5 ^ 8) :=
  hp235_4_8_4.cone235_mul_four rfl rfl rfl

private theorem hp235_11_1_22 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 22) :=
  hp235_6_0_11.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_2_21 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 21) :=
  hp235_6_1_10.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_3_20 : HalfPair4 (2 ^ 11 * 3 ^ 3 * 5 ^ 20) :=
  hp235_6_1_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_4_19 : HalfPair4 (2 ^ 11 * 3 ^ 4 * 5 ^ 19) :=
  hp235_6_2_9.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_5_18 : HalfPair4 (2 ^ 11 * 3 ^ 5 * 5 ^ 18) :=
  hp235_6_2_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_6_17 : HalfPair4 (2 ^ 11 * 3 ^ 6 * 5 ^ 17) :=
  hp235_6_3_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_7_16 : HalfPair4 (2 ^ 11 * 3 ^ 7 * 5 ^ 16) :=
  hp235_6_3_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_16_7 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 7) :=
  hp235_6_8_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_17_6 : HalfPair4 (2 ^ 11 * 3 ^ 17 * 5 ^ 6) :=
  hp235_6_8_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_18_5 : HalfPair4 (2 ^ 11 * 3 ^ 18 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 3, 4, 4, 1, 4, 4, 2, 1, 3, 4, 1, 3, 1, 4, 2, 3, 1, 2, 3, 1, 1, 3, 1, 1, 3, 1, 1, 1, 2, 1, 3, 1, 3, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 4, 4, 3, 4, 1, 2, 1, 2, 3, 1, 4, 3, 2, 2, 1, 1, 1, 3, 2, 1, 3, 1, 1, 3, 1, 1, 3, 2, 4, 4, 3, 2, 3, 2, 4]) rfl

private theorem hp235_11_19_4 : HalfPair4 (2 ^ 11 * 3 ^ 19 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 1, 4, 4, 3, 2, 3, 3, 4, 2, 1, 2, 1, 1, 4, 4, 1, 3, 2, 1, 4, 3, 4, 3, 1, 3, 3, 4, 1, 1, 1, 3]) (v := [1, 3, 1, 3, 2, 2, 2, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1, 2, 1, 2, 4, 1, 1, 2, 1, 4, 3, 1, 2, 3, 4, 1, 3, 1, 3, 3, 1, 4, 3, 2, 3, 1]) rfl

private theorem hp235_11_20_3 : HalfPair4 (2 ^ 11 * 3 ^ 20 * 5 ^ 3) :=
  hp235_6_10_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_21_2 : HalfPair4 (2 ^ 11 * 3 ^ 21 * 5 ^ 2) :=
  hp235_6_10_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_22_1 : HalfPair4 (2 ^ 11 * 3 ^ 22 * 5 ^ 1) :=
  hp235_6_11_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_12_2_20 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 20) :=
  hp235_5_1_10.cone235_mul_four rfl rfl rfl

private theorem hp235_12_4_18 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 18) :=
  hp235_5_2_9.cone235_mul_four rfl rfl rfl

private theorem hp235_12_6_16 : HalfPair4 (2 ^ 12 * 3 ^ 6 * 5 ^ 16) :=
  hp235_5_3_8.cone235_mul_four rfl rfl rfl

private theorem hp235_12_16_6 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 6) :=
  hp235_5_8_3.cone235_mul_four rfl rfl rfl

private theorem hp235_12_18_4 : HalfPair4 (2 ^ 12 * 3 ^ 18 * 5 ^ 4) :=
  hp235_5_9_2.cone235_mul_four rfl rfl rfl

private theorem hp235_12_20_2 : HalfPair4 (2 ^ 12 * 3 ^ 20 * 5 ^ 2) :=
  hp235_5_10_1.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_20 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 20) :=
  hp235_7_0_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_4_17 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 17) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 4, 1, 3, 4, 2, 4, 2, 3, 1, 3, 3, 1, 1, 1, 2, 1, 1, 4, 2, 1, 2, 1, 1, 1, 2, 1, 2, 4, 1, 1, 3, 4, 4, 4, 3, 1, 1, 1, 3, 3, 1, 3]) (v := [1, 2, 2, 4, 4, 3, 3, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 3, 1, 3, 2, 4, 1, 1, 2, 1, 2, 4, 2, 4, 2, 1, 2, 1, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 2, 3, 1, 3, 3, 1]) rfl

private theorem hp235_13_5_16 : HalfPair4 (2 ^ 13 * 3 ^ 5 * 5 ^ 16) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 1, 2, 1, 4, 3, 4, 3, 2, 2, 1, 3, 4, 2, 1, 4, 3, 3, 1, 3, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 4, 1, 1, 2, 1, 1, 1, 2, 1, 1, 4, 1, 3, 1]) (v := [1, 3, 4, 1, 3, 3, 3, 4, 1, 3, 1, 3, 1, 4, 3, 1, 2, 1, 2, 3, 4, 1, 3, 3, 1, 1, 4, 3, 4, 2, 4, 2, 1, 2, 1, 1, 4, 2, 4, 1, 1, 2, 2, 3]) rfl

private theorem hp235_13_16_5 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 5) :=
  hp235_7_8_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_17_4 : HalfPair4 (2 ^ 13 * 3 ^ 17 * 5 ^ 4) :=
  hp235_7_8_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_20_1 : HalfPair4 (2 ^ 13 * 3 ^ 20 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 2, 1, 2, 2, 3, 1, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 1, 4, 3, 3, 4, 1, 3, 1, 1, 3, 1, 1, 4, 1, 1, 2, 1, 3, 1, 2, 1]) (v := [1, 3, 3, 4, 1, 3, 2, 3, 1, 4, 1, 4, 1, 4, 1, 4, 4, 3, 4, 1, 2, 1, 2, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 4, 4, 4]) rfl

private theorem hp235_14_4_16 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 1, 3, 4, 4, 4, 1, 2, 3, 2, 2, 2, 2, 2, 2, 1, 1, 3, 4, 1, 1, 1, 3, 3, 4, 1, 4, 3, 3, 4, 2, 3, 4, 1, 3, 3, 4]) (v := [1, 2, 1, 3, 3, 2, 4, 4, 4, 3, 2, 1, 3, 1, 4, 1, 4, 1, 4, 1, 1, 4, 3, 2, 3, 1, 2, 1, 2, 2, 2, 1, 2, 1, 4, 3, 1, 3, 1, 4, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp235_14_16_4 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 4) :=
  hp235_6_8_2.cone235_mul_four rfl rfl rfl

private theorem hp235_15_1_18 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 18) :=
  hp235_8_0_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_2_17 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 17) :=
  halfPair4_of_check (w := [4, 1, 4, 3, 4, 3, 4, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 1, 3, 2, 3, 1, 2, 1, 3, 3, 1, 3, 1, 1, 3, 1, 4, 3, 4, 3, 3, 1, 2, 4]) (v := [1, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 4, 1, 4, 1, 4, 1, 4, 1, 3, 1, 4, 3, 1, 1, 1, 3, 3, 3, 1, 3, 3, 1, 1, 3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 3, 2, 1, 2, 1]) rfl

private theorem hp235_15_3_16 : HalfPair4 (2 ^ 15 * 3 ^ 3 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 4, 1, 4, 4, 4, 3, 3, 2, 2, 1, 2, 3, 1, 1, 3, 1, 1, 1, 3, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 1, 3, 4, 3, 1, 2, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 1, 2, 2, 2, 1, 3, 1, 2, 1, 2, 1, 3, 1, 4, 2, 1, 3, 1, 1, 3, 2, 3, 1, 1, 4, 1, 4, 2, 4, 1, 1, 3, 1, 1, 3, 2, 3, 1, 3, 1, 3, 2, 1, 3]) rfl

private theorem hp235_15_16_3 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 3) :=
  hp235_8_8_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_17_2 : HalfPair4 (2 ^ 15 * 3 ^ 17 * 5 ^ 2) :=
  hp235_8_8_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_18_1 : HalfPair4 (2 ^ 15 * 3 ^ 18 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 2, 4, 4, 3, 2, 1, 2, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 2, 2, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 1, 1, 4, 1, 1, 2, 1]) (v := [1, 2, 2, 3, 1, 3, 4, 4, 1, 2, 4, 2, 4, 1, 1, 3, 3, 4, 1, 4, 1, 4, 2, 3, 1, 2, 1, 3, 1, 4, 1, 1, 2, 1, 1, 4]) rfl

private theorem hp235_16_2_16 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 16) :=
  hp235_7_1_8.cone235_mul_four rfl rfl rfl

private theorem hp235_16_16_2 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 2) :=
  hp235_7_8_1.cone235_mul_four rfl rfl rfl

private theorem hp235_17_1_16 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 16) :=
  hp235_9_0_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_16_1 : HalfPair4 (2 ^ 17 * 3 ^ 16 * 5 ^ 1) :=
  hp235_9_8_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_1_14 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 14) :=
  hp235_10_0_7.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_2_13 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 13) :=
  hp235_10_1_6.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_3_12 : HalfPair4 (2 ^ 19 * 3 ^ 3 * 5 ^ 12) :=
  hp235_10_1_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_4_11 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 11) :=
  hp235_10_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_5_10 : HalfPair4 (2 ^ 19 * 3 ^ 5 * 5 ^ 10) :=
  hp235_10_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_6_9 : HalfPair4 (2 ^ 19 * 3 ^ 6 * 5 ^ 9) :=
  hp235_10_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_7_8 : HalfPair4 (2 ^ 19 * 3 ^ 7 * 5 ^ 8) :=
  hp235_10_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_8_7 : HalfPair4 (2 ^ 19 * 3 ^ 8 * 5 ^ 7) :=
  hp235_10_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_9_6 : HalfPair4 (2 ^ 19 * 3 ^ 9 * 5 ^ 6) :=
  hp235_10_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_10_5 : HalfPair4 (2 ^ 19 * 3 ^ 10 * 5 ^ 5) :=
  hp235_10_5_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_11_4 : HalfPair4 (2 ^ 19 * 3 ^ 11 * 5 ^ 4) :=
  hp235_10_5_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_12_3 : HalfPair4 (2 ^ 19 * 3 ^ 12 * 5 ^ 3) :=
  hp235_10_6_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_13_2 : HalfPair4 (2 ^ 19 * 3 ^ 13 * 5 ^ 2) :=
  hp235_10_6_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_14_1 : HalfPair4 (2 ^ 19 * 3 ^ 14 * 5 ^ 1) :=
  hp235_10_7_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_20_2_12 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 12) :=
  hp235_9_1_6.cone235_mul_four rfl rfl rfl

private theorem hp235_20_4_10 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 10) :=
  hp235_9_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_20_6_8 : HalfPair4 (2 ^ 20 * 3 ^ 6 * 5 ^ 8) :=
  hp235_9_3_4.cone235_mul_four rfl rfl rfl

private theorem hp235_20_8_6 : HalfPair4 (2 ^ 20 * 3 ^ 8 * 5 ^ 6) :=
  hp235_9_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_20_10_4 : HalfPair4 (2 ^ 20 * 3 ^ 10 * 5 ^ 4) :=
  hp235_9_5_2.cone235_mul_four rfl rfl rfl

private theorem hp235_20_12_2 : HalfPair4 (2 ^ 20 * 3 ^ 12 * 5 ^ 2) :=
  hp235_9_6_1.cone235_mul_four rfl rfl rfl

private theorem hp235_21_1_12 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 12) :=
  hp235_11_0_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_4_9 : HalfPair4 (2 ^ 21 * 3 ^ 4 * 5 ^ 9) :=
  hp235_11_2_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_5_8 : HalfPair4 (2 ^ 21 * 3 ^ 5 * 5 ^ 8) :=
  hp235_11_2_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_8_5 : HalfPair4 (2 ^ 21 * 3 ^ 8 * 5 ^ 5) :=
  hp235_11_4_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_9_4 : HalfPair4 (2 ^ 21 * 3 ^ 9 * 5 ^ 4) :=
  hp235_11_4_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_12_1 : HalfPair4 (2 ^ 21 * 3 ^ 12 * 5 ^ 1) :=
  hp235_11_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_22_4_8 : HalfPair4 (2 ^ 22 * 3 ^ 4 * 5 ^ 8) :=
  hp235_10_2_4.cone235_mul_four rfl rfl rfl

private theorem hp235_22_8_4 : HalfPair4 (2 ^ 22 * 3 ^ 8 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 3, 1, 2, 3, 1, 2, 4, 3, 3, 1, 3, 3, 1, 2, 4, 1, 1, 4, 3, 1, 4, 4, 3, 2, 2, 2, 2, 1]) (v := [1, 3, 1, 3, 1, 2, 1, 3, 2, 1, 3, 2, 1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 1, 2, 1, 1, 3, 4, 2, 2, 1, 3, 1, 3, 1, 4, 1, 4]) rfl

private theorem hp235_23_1_10 : HalfPair4 (2 ^ 23 * 3 ^ 1 * 5 ^ 10) :=
  hp235_12_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_2_9 : HalfPair4 (2 ^ 23 * 3 ^ 2 * 5 ^ 9) :=
  hp235_12_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_3_8 : HalfPair4 (2 ^ 23 * 3 ^ 3 * 5 ^ 8) :=
  hp235_12_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_8_3 : HalfPair4 (2 ^ 23 * 3 ^ 8 * 5 ^ 3) :=
  hp235_12_4_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_9_2 : HalfPair4 (2 ^ 23 * 3 ^ 9 * 5 ^ 2) :=
  hp235_12_4_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_10_1 : HalfPair4 (2 ^ 23 * 3 ^ 10 * 5 ^ 1) :=
  hp235_12_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_24_2_8 : HalfPair4 (2 ^ 24 * 3 ^ 2 * 5 ^ 8) :=
  hp235_11_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_24_8_2 : HalfPair4 (2 ^ 24 * 3 ^ 8 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 4, 3, 2, 3, 1, 4, 3, 2, 2, 1, 2, 3, 4, 1, 2, 3, 1, 1, 1, 4, 3, 1, 1, 3, 3, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 3, 4, 1, 1, 1, 3, 4, 1, 3, 1, 4, 2, 1, 4, 3, 2, 1, 3, 2, 3, 4, 1, 1, 3, 1, 2, 1, 3]) rfl

private theorem hp235_25_1_8 : HalfPair4 (2 ^ 25 * 3 ^ 1 * 5 ^ 8) :=
  hp235_13_0_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_8_1 : HalfPair4 (2 ^ 25 * 3 ^ 8 * 5 ^ 1) :=
  hp235_13_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_27_1_6 : HalfPair4 (2 ^ 27 * 3 ^ 1 * 5 ^ 6) :=
  hp235_14_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_2_5 : HalfPair4 (2 ^ 27 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 4, 2, 3, 4, 1, 4, 3, 1, 1, 4, 2, 4, 1, 3, 4, 2, 2, 1, 1, 1, 3, 1, 4, 3, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 4, 3, 4, 1, 3, 1, 1, 2, 1, 1, 1, 2, 2, 4, 3, 1, 4, 2, 3, 2, 2, 1, 3, 3, 1]) rfl

private theorem hp235_27_3_4 : HalfPair4 (2 ^ 27 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 4, 4, 2, 3, 4, 2, 2, 1, 1, 1, 3, 1, 3, 1, 1, 3, 2, 2, 1, 2, 4, 1, 3, 1, 2, 3, 2, 3]) (v := [1, 3, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 4, 3, 1, 4, 2, 3, 2, 3, 1, 1, 3, 1, 4, 2, 1, 2, 2, 3, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp235_27_4_3 : HalfPair4 (2 ^ 27 * 3 ^ 4 * 5 ^ 3) :=
  hp235_14_2_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_27_5_2 : HalfPair4 (2 ^ 27 * 3 ^ 5 * 5 ^ 2) :=
  hp235_14_2_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_6_1 : HalfPair4 (2 ^ 27 * 3 ^ 6 * 5 ^ 1) :=
  hp235_14_3_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_28_2_4 : HalfPair4 (2 ^ 28 * 3 ^ 2 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 4, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 4, 4, 1, 3, 1, 2, 3, 1, 2, 1, 2, 1, 1, 1, 3, 4, 1, 3]) (v := [1, 2, 1, 1, 3, 1, 4, 4, 1, 4, 2, 4, 2, 4, 4, 1, 2, 2, 3, 2, 1, 3, 3, 4, 2, 3, 1, 4, 3, 1]) rfl

private theorem hp235_28_4_2 : HalfPair4 (2 ^ 28 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 1, 2, 3, 2, 2, 1, 2, 1, 2, 1, 2, 4, 2, 3, 1, 1, 4, 1, 1, 2, 1, 3, 1, 4, 3, 2, 1, 3]) (v := [1, 3, 4, 1, 3, 2, 1, 3, 1, 4, 3, 4, 2, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 1, 4, 4, 3, 4, 1, 2, 3, 1]) rfl

private theorem hp235_29_1_4 : HalfPair4 (2 ^ 29 * 3 ^ 1 * 5 ^ 4) :=
  hp235_15_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_29_4_1 : HalfPair4 (2 ^ 29 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 1, 4, 2, 3, 2, 3, 3, 3, 1, 4, 4, 3, 3, 1, 3, 3, 4, 1, 2, 3, 2, 3]) (v := [1, 3, 1, 1, 2, 2, 2, 1, 1, 1, 3, 1, 3, 1, 2, 1, 3, 4, 1, 2, 1, 2, 1, 3, 3, 1, 4, 3, 2, 1, 3, 1, 3, 1]) rfl

private theorem hp235_31_1_2 : HalfPair4 (2 ^ 31 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 4, 4, 4, 4, 3, 1, 3, 1, 4, 3, 1, 3, 1, 1, 3, 1, 4, 3, 4, 4, 1, 3, 3, 1]) (v := [1, 2, 2, 2, 1, 3, 1, 2, 1, 3, 1, 3, 4, 3, 4, 2, 3, 1, 1, 3, 4, 1, 4, 4, 3, 3, 1, 3]) rfl

private theorem hp235_31_2_1 : HalfPair4 (2 ^ 31 * 3 ^ 2 * 5 ^ 1) :=
  hp235_16_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_8_16 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 16) :=
  hp235_5_4_8.cone235_mul_two rfl rfl rfl

private theorem hp235_11_16_8 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 8) :=
  hp235_5_8_4.cone235_mul_two rfl rfl rfl

private theorem hp235_12_1_22 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 22) :=
  hp235_6_0_11.cone235_mul_three rfl rfl rfl

private theorem hp235_12_2_21 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 21) :=
  hp235_6_1_10.cone235_mul_five rfl rfl rfl

private theorem hp235_12_3_20 : HalfPair4 (2 ^ 12 * 3 ^ 3 * 5 ^ 20) :=
  hp235_6_1_10.cone235_mul_three rfl rfl rfl

private theorem hp235_12_4_19 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 19) :=
  hp235_6_2_9.cone235_mul_five rfl rfl rfl

private theorem hp235_12_5_18 : HalfPair4 (2 ^ 12 * 3 ^ 5 * 5 ^ 18) :=
  hp235_6_2_9.cone235_mul_three rfl rfl rfl

private theorem hp235_12_6_17 : HalfPair4 (2 ^ 12 * 3 ^ 6 * 5 ^ 17) :=
  hp235_6_3_8.cone235_mul_five rfl rfl rfl

private theorem hp235_12_7_16 : HalfPair4 (2 ^ 12 * 3 ^ 7 * 5 ^ 16) :=
  hp235_6_3_8.cone235_mul_three rfl rfl rfl

private theorem hp235_12_16_7 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 7) :=
  hp235_6_8_3.cone235_mul_five rfl rfl rfl

private theorem hp235_12_17_6 : HalfPair4 (2 ^ 12 * 3 ^ 17 * 5 ^ 6) :=
  hp235_6_8_3.cone235_mul_three rfl rfl rfl

private theorem hp235_12_18_5 : HalfPair4 (2 ^ 12 * 3 ^ 18 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 4, 3, 4, 2, 3, 2, 3, 4, 3, 1, 2, 1, 2, 1, 1, 1, 3, 1, 1, 3, 4, 3, 4, 2, 2, 1, 2, 4, 3, 3, 1, 3, 3, 1]) (v := [1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1, 3, 1, 3, 3, 4, 2, 3, 1, 1, 3, 1, 3, 1, 4, 3, 1, 4, 2, 1, 2, 1, 2, 1, 3, 3, 1, 3]) rfl

private theorem hp235_12_19_4 : HalfPair4 (2 ^ 12 * 3 ^ 19 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 3, 3, 4, 4, 2, 2, 1, 1, 1, 4, 3, 3, 1, 4, 3, 1, 3, 4, 1, 2, 3, 1, 1, 3, 1, 2, 4, 2, 3, 4, 1, 2, 3, 1]) (v := [1, 3, 2, 1, 2, 1, 2, 1, 4, 4, 3, 1, 4, 2, 3, 4, 1, 3, 3, 4, 2, 4, 3, 2, 1, 3, 1, 1, 3, 2, 1, 2, 1, 1, 1, 4, 3, 2, 1, 3]) rfl

private theorem hp235_12_20_3 : HalfPair4 (2 ^ 12 * 3 ^ 20 * 5 ^ 3) :=
  hp235_6_10_1.cone235_mul_five rfl rfl rfl

private theorem hp235_12_21_2 : HalfPair4 (2 ^ 12 * 3 ^ 21 * 5 ^ 2) :=
  hp235_6_10_1.cone235_mul_three rfl rfl rfl

private theorem hp235_12_22_1 : HalfPair4 (2 ^ 12 * 3 ^ 22 * 5 ^ 1) :=
  hp235_6_11_0.cone235_mul_five rfl rfl rfl

private theorem hp235_13_2_20 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 20) :=
  hp235_6_1_10.cone235_mul_two rfl rfl rfl

private theorem hp235_13_4_18 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 18) :=
  hp235_6_2_9.cone235_mul_two rfl rfl rfl

private theorem hp235_13_6_16 : HalfPair4 (2 ^ 13 * 3 ^ 6 * 5 ^ 16) :=
  hp235_6_3_8.cone235_mul_two rfl rfl rfl

private theorem hp235_13_16_6 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 6) :=
  hp235_6_8_3.cone235_mul_two rfl rfl rfl

private theorem hp235_13_18_4 : HalfPair4 (2 ^ 13 * 3 ^ 18 * 5 ^ 4) :=
  hp235_7_8_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_13_20_2 : HalfPair4 (2 ^ 13 * 3 ^ 20 * 5 ^ 2) :=
  hp235_6_10_1.cone235_mul_two rfl rfl rfl

private theorem hp235_14_1_20 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 20) :=
  hp235_7_0_10.cone235_mul_three rfl rfl rfl

private theorem hp235_14_4_17 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 17) :=
  halfPair4_of_check (w := [3, 1, 3, 1, 3, 2, 1, 2, 1, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 4, 1, 4, 1, 1, 3, 2, 3, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 2, 3, 3, 3, 2, 2, 1]) (v := [1, 3, 4, 3, 1, 2, 4, 3, 1, 3, 1, 4, 1, 4, 1, 4, 1, 4, 3, 4, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 1, 3, 1, 4, 1, 1, 3, 1, 1, 3, 1, 4, 1, 3, 1, 2, 1, 3, 1, 4]) rfl

private theorem hp235_14_5_16 : HalfPair4 (2 ^ 14 * 3 ^ 5 * 5 ^ 16) :=
  halfPair4_of_check (w := [3, 2, 3, 2, 1, 4, 3, 2, 3, 1, 2, 3, 2, 2, 1, 2, 1, 3, 4, 1, 4, 3, 2, 1, 4, 3, 2, 3, 1, 1, 3, 2, 2, 2, 2, 1, 1, 1, 3, 1, 3, 4, 1, 3, 3, 1]) (v := [1, 3, 1, 3, 1, 2, 3, 4, 1, 1, 1, 3, 2, 1, 3, 1, 4, 3, 3, 1, 4, 3, 4, 1, 2, 3, 4, 1, 1, 1, 3, 1, 1, 3, 1, 4, 1, 4, 2, 3, 2, 4, 3, 3, 1, 3]) rfl

private theorem hp235_14_16_5 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 5) :=
  hp235_7_8_2.cone235_mul_five rfl rfl rfl

private theorem hp235_14_17_4 : HalfPair4 (2 ^ 14 * 3 ^ 17 * 5 ^ 4) :=
  hp235_7_8_2.cone235_mul_three rfl rfl rfl

private theorem hp235_14_20_1 : HalfPair4 (2 ^ 14 * 3 ^ 20 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 4, 3, 2, 4, 3, 1, 3, 2, 2, 1, 2, 1, 3, 4, 4, 1, 3, 1, 1, 3, 1, 1, 4, 1, 1, 3, 3, 1, 2, 1, 1, 3, 2, 3]) (v := [1, 2, 2, 3, 4, 1, 3, 1, 3, 4, 2, 3, 1, 4, 3, 3, 1, 3, 1, 2, 2, 3, 1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 3, 4, 1, 1, 3, 1, 3, 1]) rfl

private theorem hp235_15_4_16 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 16) :=
  halfPair4_of_check (w := [3, 1, 3, 3, 2, 3, 2, 3, 4, 2, 2, 2, 2, 1, 3, 3, 4, 1, 1, 3, 2, 3, 1, 3, 1, 3, 3, 4, 1, 2, 4, 2, 3, 1, 4, 4, 1, 3, 2, 2, 2, 3]) (v := [1, 3, 3, 1, 3, 1, 3, 1, 1, 1, 4, 3, 1, 4, 1, 4, 3, 1, 4, 3, 1, 1, 3, 1, 3, 2, 3, 3, 1, 4, 3, 2, 1, 2, 1, 1, 1, 3, 4, 1, 2, 2, 3, 1, 4, 1, 3, 1]) rfl

private theorem hp235_15_16_4 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 4) :=
  hp235_7_8_2.cone235_mul_two rfl rfl rfl

private theorem hp235_16_1_18 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 18) :=
  hp235_8_0_9.cone235_mul_three rfl rfl rfl

private theorem hp235_16_2_17 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 17) :=
  halfPair4_of_check (w := [4, 3, 3, 2, 3, 2, 3, 2, 3, 4, 3, 2, 3, 1, 4, 4, 4, 3, 1, 3, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 4, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 1, 1, 3]) (v := [1, 2, 1, 2, 1, 3, 1, 3, 1, 1, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 2, 2, 1, 3, 1, 2, 1, 3, 3, 1, 2, 4, 2, 3, 2, 3, 1, 1, 2, 1, 2, 4, 3, 4, 3, 3, 1, 1, 3, 1]) rfl

private theorem hp235_16_3_16 : HalfPair4 (2 ^ 16 * 3 ^ 3 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 4, 1, 4, 4, 4, 4, 3, 4, 3, 1, 2, 1, 2, 2, 3, 3, 4, 3, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 4, 3, 1, 2, 1, 2, 1, 1, 1, 4, 3, 4, 1, 3]) (v := [1, 2, 1, 4, 3, 4, 4, 4, 4, 1, 3, 1, 3, 3, 4, 1, 3, 1, 2, 1, 2, 1, 3, 4, 3, 4, 2, 4, 4, 1, 3, 3, 4, 2, 3, 4, 1, 4, 3, 1]) rfl

private theorem hp235_16_16_3 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 3) :=
  hp235_8_8_1.cone235_mul_five rfl rfl rfl

private theorem hp235_16_17_2 : HalfPair4 (2 ^ 16 * 3 ^ 17 * 5 ^ 2) :=
  hp235_8_8_1.cone235_mul_three rfl rfl rfl

private theorem hp235_16_18_1 : HalfPair4 (2 ^ 16 * 3 ^ 18 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 3, 4, 2, 2, 2, 2, 1, 2, 1, 2, 1, 3, 1, 3, 3, 3, 1, 4, 3, 1, 3, 1, 2, 1, 2, 3, 1, 1, 1, 3, 3, 4]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 4, 3, 1, 4, 1, 4, 3, 4, 4, 3, 1, 2, 1, 3, 4, 1, 3, 4, 4, 2, 1, 3, 2, 3, 1, 2, 1, 2, 1]) rfl

private theorem hp235_17_2_16 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 16) :=
  hp235_9_0_8.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_17_16_2 : HalfPair4 (2 ^ 17 * 3 ^ 16 * 5 ^ 2) :=
  hp235_8_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_18_1_16 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 16) :=
  hp235_9_0_8.cone235_mul_three rfl rfl rfl

private theorem hp235_18_16_1 : HalfPair4 (2 ^ 18 * 3 ^ 16 * 5 ^ 1) :=
  hp235_9_8_0.cone235_mul_five rfl rfl rfl

private theorem hp235_20_1_14 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 14) :=
  hp235_10_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_20_2_13 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 13) :=
  hp235_10_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_20_3_12 : HalfPair4 (2 ^ 20 * 3 ^ 3 * 5 ^ 12) :=
  hp235_10_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_20_4_11 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 11) :=
  hp235_10_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_20_5_10 : HalfPair4 (2 ^ 20 * 3 ^ 5 * 5 ^ 10) :=
  hp235_10_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_20_6_9 : HalfPair4 (2 ^ 20 * 3 ^ 6 * 5 ^ 9) :=
  hp235_10_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_20_7_8 : HalfPair4 (2 ^ 20 * 3 ^ 7 * 5 ^ 8) :=
  hp235_10_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_20_8_7 : HalfPair4 (2 ^ 20 * 3 ^ 8 * 5 ^ 7) :=
  hp235_10_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_20_9_6 : HalfPair4 (2 ^ 20 * 3 ^ 9 * 5 ^ 6) :=
  hp235_10_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_20_10_5 : HalfPair4 (2 ^ 20 * 3 ^ 10 * 5 ^ 5) :=
  hp235_10_5_2.cone235_mul_five rfl rfl rfl

private theorem hp235_20_11_4 : HalfPair4 (2 ^ 20 * 3 ^ 11 * 5 ^ 4) :=
  hp235_10_5_2.cone235_mul_three rfl rfl rfl

private theorem hp235_20_12_3 : HalfPair4 (2 ^ 20 * 3 ^ 12 * 5 ^ 3) :=
  hp235_10_6_1.cone235_mul_five rfl rfl rfl

private theorem hp235_20_13_2 : HalfPair4 (2 ^ 20 * 3 ^ 13 * 5 ^ 2) :=
  hp235_10_6_1.cone235_mul_three rfl rfl rfl

private theorem hp235_20_14_1 : HalfPair4 (2 ^ 20 * 3 ^ 14 * 5 ^ 1) :=
  hp235_10_7_0.cone235_mul_five rfl rfl rfl

private theorem hp235_21_2_12 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 12) :=
  hp235_10_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_21_4_10 : HalfPair4 (2 ^ 21 * 3 ^ 4 * 5 ^ 10) :=
  hp235_10_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_21_6_8 : HalfPair4 (2 ^ 21 * 3 ^ 6 * 5 ^ 8) :=
  hp235_10_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_21_8_6 : HalfPair4 (2 ^ 21 * 3 ^ 8 * 5 ^ 6) :=
  hp235_10_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_21_10_4 : HalfPair4 (2 ^ 21 * 3 ^ 10 * 5 ^ 4) :=
  hp235_10_5_2.cone235_mul_two rfl rfl rfl

private theorem hp235_21_12_2 : HalfPair4 (2 ^ 21 * 3 ^ 12 * 5 ^ 2) :=
  hp235_10_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_22_1_12 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 12) :=
  hp235_11_0_6.cone235_mul_three rfl rfl rfl

private theorem hp235_22_4_9 : HalfPair4 (2 ^ 22 * 3 ^ 4 * 5 ^ 9) :=
  hp235_11_2_4.cone235_mul_five rfl rfl rfl

private theorem hp235_22_5_8 : HalfPair4 (2 ^ 22 * 3 ^ 5 * 5 ^ 8) :=
  hp235_11_2_4.cone235_mul_three rfl rfl rfl

private theorem hp235_22_8_5 : HalfPair4 (2 ^ 22 * 3 ^ 8 * 5 ^ 5) :=
  hp235_11_4_2.cone235_mul_five rfl rfl rfl

private theorem hp235_22_9_4 : HalfPair4 (2 ^ 22 * 3 ^ 9 * 5 ^ 4) :=
  hp235_11_4_2.cone235_mul_three rfl rfl rfl

private theorem hp235_22_12_1 : HalfPair4 (2 ^ 22 * 3 ^ 12 * 5 ^ 1) :=
  hp235_11_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_23_4_8 : HalfPair4 (2 ^ 23 * 3 ^ 4 * 5 ^ 8) :=
  hp235_11_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_23_8_4 : HalfPair4 (2 ^ 23 * 3 ^ 8 * 5 ^ 4) :=
  hp235_11_4_2.cone235_mul_two rfl rfl rfl

private theorem hp235_24_1_10 : HalfPair4 (2 ^ 24 * 3 ^ 1 * 5 ^ 10) :=
  hp235_12_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_24_2_9 : HalfPair4 (2 ^ 24 * 3 ^ 2 * 5 ^ 9) :=
  hp235_12_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_24_3_8 : HalfPair4 (2 ^ 24 * 3 ^ 3 * 5 ^ 8) :=
  hp235_12_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_24_8_3 : HalfPair4 (2 ^ 24 * 3 ^ 8 * 5 ^ 3) :=
  hp235_12_4_1.cone235_mul_five rfl rfl rfl

private theorem hp235_24_9_2 : HalfPair4 (2 ^ 24 * 3 ^ 9 * 5 ^ 2) :=
  hp235_12_4_1.cone235_mul_three rfl rfl rfl

private theorem hp235_24_10_1 : HalfPair4 (2 ^ 24 * 3 ^ 10 * 5 ^ 1) :=
  hp235_12_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_25_2_8 : HalfPair4 (2 ^ 25 * 3 ^ 2 * 5 ^ 8) :=
  hp235_12_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_25_8_2 : HalfPair4 (2 ^ 25 * 3 ^ 8 * 5 ^ 2) :=
  hp235_12_4_1.cone235_mul_two rfl rfl rfl

private theorem hp235_26_1_8 : HalfPair4 (2 ^ 26 * 3 ^ 1 * 5 ^ 8) :=
  hp235_13_0_4.cone235_mul_three rfl rfl rfl

private theorem hp235_26_8_1 : HalfPair4 (2 ^ 26 * 3 ^ 8 * 5 ^ 1) :=
  hp235_13_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_28_1_6 : HalfPair4 (2 ^ 28 * 3 ^ 1 * 5 ^ 6) :=
  hp235_14_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_28_2_5 : HalfPair4 (2 ^ 28 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [4, 3, 4, 2, 1, 2, 2, 2, 2, 2, 1, 1, 4, 1, 1, 4, 4, 3, 3, 4, 1, 3, 1, 2, 1, 2, 1, 3, 4, 3, 1, 3]) (v := [1, 2, 1, 2, 1, 2, 1, 2, 4, 1, 4, 1, 4, 1, 1, 2, 1, 1, 3, 4, 4, 1, 2, 1, 2, 2, 3, 3, 4, 3, 1, 2, 1, 3, 3, 1]) rfl

private theorem hp235_28_3_4 : HalfPair4 (2 ^ 28 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 4, 4, 4, 4, 3, 3, 1, 2, 4, 3, 1, 3, 1, 4, 1, 1, 2, 1, 2, 3, 1, 2, 4, 3, 1, 3, 2, 1, 3]) (v := [1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 2, 1, 3, 2, 1, 2, 1, 3, 3, 2, 2, 1, 1, 4, 2, 1, 3, 2, 1, 2, 1, 3, 3, 1, 2, 3, 1]) rfl

private theorem hp235_28_4_3 : HalfPair4 (2 ^ 28 * 3 ^ 4 * 5 ^ 3) :=
  hp235_14_2_1.cone235_mul_five rfl rfl rfl

private theorem hp235_28_5_2 : HalfPair4 (2 ^ 28 * 3 ^ 5 * 5 ^ 2) :=
  hp235_14_2_1.cone235_mul_three rfl rfl rfl

private theorem hp235_28_6_1 : HalfPair4 (2 ^ 28 * 3 ^ 6 * 5 ^ 1) :=
  hp235_14_3_0.cone235_mul_five rfl rfl rfl

private theorem hp235_29_2_4 : HalfPair4 (2 ^ 29 * 3 ^ 2 * 5 ^ 4) :=
  hp235_15_0_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_29_4_2 : HalfPair4 (2 ^ 29 * 3 ^ 4 * 5 ^ 2) :=
  hp235_14_2_1.cone235_mul_two rfl rfl rfl

private theorem hp235_30_1_4 : HalfPair4 (2 ^ 30 * 3 ^ 1 * 5 ^ 4) :=
  hp235_15_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_30_4_1 : HalfPair4 (2 ^ 30 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 4, 2, 3, 2, 2, 1, 1, 3, 1, 1, 4, 3, 3, 1, 2, 3, 1, 2, 1, 2, 1, 2, 1, 3, 1, 1, 2, 1, 3, 1, 2, 1]) (v := [1, 2, 2, 2, 1, 1, 1, 3, 1, 4, 1, 1, 3, 1, 1, 2, 1, 2, 1, 3, 2, 1, 3, 3, 4, 3, 3, 1, 1, 4, 4, 4]) rfl

private theorem hp235_32_1_2 : HalfPair4 (2 ^ 32 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 4, 4, 4, 1, 2, 2, 3, 1, 1, 2, 1, 1, 4, 2, 1, 3, 1, 3, 1, 3, 4, 1, 3, 4, 1, 3, 1, 3]) (v := [1, 3, 4, 1, 2, 1, 4, 4, 1, 3, 1, 1, 4, 1, 1, 2, 1, 2, 3, 2, 3, 3, 1, 2, 2, 4, 3, 4, 3, 1]) rfl

private theorem hp235_32_2_1 : HalfPair4 (2 ^ 32 * 3 ^ 2 * 5 ^ 1) :=
  hp235_16_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_11_1_24 : HalfPair4 (2 ^ 11 * 3 ^ 1 * 5 ^ 24) :=
  hp235_6_0_12.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_8_17 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 17) :=
  hp235_6_4_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_9_16 : HalfPair4 (2 ^ 11 * 3 ^ 9 * 5 ^ 16) :=
  hp235_6_4_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_16_9 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 9) :=
  hp235_6_8_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_17_8 : HalfPair4 (2 ^ 11 * 3 ^ 17 * 5 ^ 8) :=
  hp235_6_8_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_11_24_1 : HalfPair4 (2 ^ 11 * 3 ^ 24 * 5 ^ 1) :=
  hp235_6_12_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_12_8_16 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 16) :=
  hp235_5_4_8.cone235_mul_four rfl rfl rfl

private theorem hp235_12_16_8 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 8) :=
  hp235_5_8_4.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_22 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 22) :=
  hp235_7_0_11.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_2_21 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 21) :=
  hp235_7_1_10.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_3_20 : HalfPair4 (2 ^ 13 * 3 ^ 3 * 5 ^ 20) :=
  hp235_7_1_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_4_19 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 19) :=
  hp235_7_2_9.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_5_18 : HalfPair4 (2 ^ 13 * 3 ^ 5 * 5 ^ 18) :=
  hp235_7_2_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_6_17 : HalfPair4 (2 ^ 13 * 3 ^ 6 * 5 ^ 17) :=
  hp235_7_3_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_7_16 : HalfPair4 (2 ^ 13 * 3 ^ 7 * 5 ^ 16) :=
  hp235_7_3_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_16_7 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 7) :=
  hp235_7_8_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_17_6 : HalfPair4 (2 ^ 13 * 3 ^ 17 * 5 ^ 6) :=
  hp235_7_8_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_18_5 : HalfPair4 (2 ^ 13 * 3 ^ 18 * 5 ^ 5) :=
  hp235_7_9_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_19_4 : HalfPair4 (2 ^ 13 * 3 ^ 19 * 5 ^ 4) :=
  hp235_7_9_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_20_3 : HalfPair4 (2 ^ 13 * 3 ^ 20 * 5 ^ 3) :=
  hp235_7_10_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_21_2 : HalfPair4 (2 ^ 13 * 3 ^ 21 * 5 ^ 2) :=
  hp235_7_10_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_22_1 : HalfPair4 (2 ^ 13 * 3 ^ 22 * 5 ^ 1) :=
  hp235_7_11_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_14_2_20 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 20) :=
  hp235_6_1_10.cone235_mul_four rfl rfl rfl

private theorem hp235_14_4_18 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 18) :=
  hp235_6_2_9.cone235_mul_four rfl rfl rfl

private theorem hp235_14_6_16 : HalfPair4 (2 ^ 14 * 3 ^ 6 * 5 ^ 16) :=
  hp235_6_3_8.cone235_mul_four rfl rfl rfl

private theorem hp235_14_16_6 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 6) :=
  hp235_6_8_3.cone235_mul_four rfl rfl rfl

private theorem hp235_14_18_4 : HalfPair4 (2 ^ 14 * 3 ^ 18 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 3, 1, 1, 3, 1, 4, 3, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 4, 1, 4, 1, 3, 1, 4, 4, 2, 3, 1, 4, 3, 2, 2, 1, 3, 1, 2, 2, 3]) (v := [1, 2, 1, 2, 1, 3, 1, 1, 3, 4, 1, 3, 2, 3, 2, 3, 2, 4, 1, 1, 2, 2, 2, 2, 3, 4, 1, 2, 1, 1, 1, 3, 4, 1, 3, 1, 4, 4, 4, 1, 3, 1]) rfl

private theorem hp235_14_20_2 : HalfPair4 (2 ^ 14 * 3 ^ 20 * 5 ^ 2) :=
  hp235_6_10_1.cone235_mul_four rfl rfl rfl

private theorem hp235_15_1_20 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 20) :=
  hp235_8_0_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_4_17 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 17) :=
  hp235_8_2_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_5_16 : HalfPair4 (2 ^ 15 * 3 ^ 5 * 5 ^ 16) :=
  hp235_8_2_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_16_5 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 5) :=
  hp235_8_8_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_17_4 : HalfPair4 (2 ^ 15 * 3 ^ 17 * 5 ^ 4) :=
  hp235_8_8_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_20_1 : HalfPair4 (2 ^ 15 * 3 ^ 20 * 5 ^ 1) :=
  hp235_8_10_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_16_4_16 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 2, 3, 2, 4, 3, 4, 1, 2, 2, 2, 2, 2, 2, 3, 1, 4, 1, 1, 3, 1, 3, 4, 1, 1, 4, 3, 4, 1, 3, 1, 4, 4, 3, 1, 3, 1, 4, 2, 1, 3, 2, 3, 1]) (v := [1, 2, 1, 1, 1, 3, 1, 3, 4, 1, 4, 4, 1, 4, 1, 4, 1, 3, 2, 2, 1, 1, 3, 2, 4, 3, 1, 1, 2, 1, 2, 1, 2, 2, 3, 4, 1, 2, 1, 3, 3, 2, 2, 1, 2, 3, 1, 1, 1, 3]) rfl

private theorem hp235_16_16_4 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 4) :=
  hp235_7_8_2.cone235_mul_four rfl rfl rfl

private theorem hp235_17_1_18 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 18) :=
  hp235_9_0_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_2_17 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 17) :=
  hp235_9_1_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_3_16 : HalfPair4 (2 ^ 17 * 3 ^ 3 * 5 ^ 16) :=
  hp235_9_1_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_16_3 : HalfPair4 (2 ^ 17 * 3 ^ 16 * 5 ^ 3) :=
  hp235_9_8_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_17_2 : HalfPair4 (2 ^ 17 * 3 ^ 17 * 5 ^ 2) :=
  hp235_9_8_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_18_1 : HalfPair4 (2 ^ 17 * 3 ^ 18 * 5 ^ 1) :=
  hp235_9_9_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_18_2_16 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 16) :=
  halfPair4_of_check (w := [4, 4, 4, 4, 4, 4, 1, 3, 2, 1, 2, 2, 3, 2, 3, 1, 1, 3, 1, 3, 1, 3, 2, 3, 4, 1, 2, 4, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 4, 3, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 4, 3, 1, 2, 4, 1, 3, 1, 1, 1, 3, 1, 1, 3, 4, 3, 1, 1, 1, 4, 3, 2, 1, 2, 1, 1, 4, 1, 4, 1, 4, 1, 4, 2, 1, 2, 1, 2, 1, 2, 1]) rfl

private theorem hp235_18_16_2 : HalfPair4 (2 ^ 18 * 3 ^ 16 * 5 ^ 2) :=
  hp235_8_8_1.cone235_mul_four rfl rfl rfl

private theorem hp235_19_1_16 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 16) :=
  hp235_10_0_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_16_1 : HalfPair4 (2 ^ 19 * 3 ^ 16 * 5 ^ 1) :=
  hp235_10_8_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_1_14 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 14) :=
  hp235_11_0_7.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_2_13 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 13) :=
  hp235_11_1_6.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_3_12 : HalfPair4 (2 ^ 21 * 3 ^ 3 * 5 ^ 12) :=
  hp235_11_1_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_4_11 : HalfPair4 (2 ^ 21 * 3 ^ 4 * 5 ^ 11) :=
  hp235_11_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_5_10 : HalfPair4 (2 ^ 21 * 3 ^ 5 * 5 ^ 10) :=
  hp235_11_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_6_9 : HalfPair4 (2 ^ 21 * 3 ^ 6 * 5 ^ 9) :=
  hp235_11_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_7_8 : HalfPair4 (2 ^ 21 * 3 ^ 7 * 5 ^ 8) :=
  hp235_11_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_8_7 : HalfPair4 (2 ^ 21 * 3 ^ 8 * 5 ^ 7) :=
  hp235_11_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_9_6 : HalfPair4 (2 ^ 21 * 3 ^ 9 * 5 ^ 6) :=
  hp235_11_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_10_5 : HalfPair4 (2 ^ 21 * 3 ^ 10 * 5 ^ 5) :=
  hp235_11_5_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_11_4 : HalfPair4 (2 ^ 21 * 3 ^ 11 * 5 ^ 4) :=
  hp235_11_5_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_12_3 : HalfPair4 (2 ^ 21 * 3 ^ 12 * 5 ^ 3) :=
  hp235_11_6_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_13_2 : HalfPair4 (2 ^ 21 * 3 ^ 13 * 5 ^ 2) :=
  hp235_11_6_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_14_1 : HalfPair4 (2 ^ 21 * 3 ^ 14 * 5 ^ 1) :=
  hp235_11_7_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_22_2_12 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 12) :=
  hp235_10_1_6.cone235_mul_four rfl rfl rfl

private theorem hp235_22_4_10 : HalfPair4 (2 ^ 22 * 3 ^ 4 * 5 ^ 10) :=
  hp235_10_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_22_6_8 : HalfPair4 (2 ^ 22 * 3 ^ 6 * 5 ^ 8) :=
  hp235_10_3_4.cone235_mul_four rfl rfl rfl

private theorem hp235_22_8_6 : HalfPair4 (2 ^ 22 * 3 ^ 8 * 5 ^ 6) :=
  hp235_10_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_22_10_4 : HalfPair4 (2 ^ 22 * 3 ^ 10 * 5 ^ 4) :=
  hp235_10_5_2.cone235_mul_four rfl rfl rfl

private theorem hp235_22_12_2 : HalfPair4 (2 ^ 22 * 3 ^ 12 * 5 ^ 2) :=
  hp235_10_6_1.cone235_mul_four rfl rfl rfl

private theorem hp235_23_1_12 : HalfPair4 (2 ^ 23 * 3 ^ 1 * 5 ^ 12) :=
  hp235_12_0_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_4_9 : HalfPair4 (2 ^ 23 * 3 ^ 4 * 5 ^ 9) :=
  hp235_12_2_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_5_8 : HalfPair4 (2 ^ 23 * 3 ^ 5 * 5 ^ 8) :=
  hp235_12_2_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_8_5 : HalfPair4 (2 ^ 23 * 3 ^ 8 * 5 ^ 5) :=
  hp235_12_4_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_9_4 : HalfPair4 (2 ^ 23 * 3 ^ 9 * 5 ^ 4) :=
  hp235_12_4_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_12_1 : HalfPair4 (2 ^ 23 * 3 ^ 12 * 5 ^ 1) :=
  hp235_12_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_24_4_8 : HalfPair4 (2 ^ 24 * 3 ^ 4 * 5 ^ 8) :=
  hp235_11_2_4.cone235_mul_four rfl rfl rfl

private theorem hp235_24_8_4 : HalfPair4 (2 ^ 24 * 3 ^ 8 * 5 ^ 4) :=
  hp235_11_4_2.cone235_mul_four rfl rfl rfl

private theorem hp235_25_1_10 : HalfPair4 (2 ^ 25 * 3 ^ 1 * 5 ^ 10) :=
  hp235_13_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_2_9 : HalfPair4 (2 ^ 25 * 3 ^ 2 * 5 ^ 9) :=
  hp235_13_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_3_8 : HalfPair4 (2 ^ 25 * 3 ^ 3 * 5 ^ 8) :=
  hp235_13_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_8_3 : HalfPair4 (2 ^ 25 * 3 ^ 8 * 5 ^ 3) :=
  hp235_13_4_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_9_2 : HalfPair4 (2 ^ 25 * 3 ^ 9 * 5 ^ 2) :=
  hp235_13_4_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_10_1 : HalfPair4 (2 ^ 25 * 3 ^ 10 * 5 ^ 1) :=
  hp235_13_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_26_2_8 : HalfPair4 (2 ^ 26 * 3 ^ 2 * 5 ^ 8) :=
  hp235_12_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_26_8_2 : HalfPair4 (2 ^ 26 * 3 ^ 8 * 5 ^ 2) :=
  hp235_12_4_1.cone235_mul_four rfl rfl rfl

private theorem hp235_27_1_8 : HalfPair4 (2 ^ 27 * 3 ^ 1 * 5 ^ 8) :=
  hp235_14_0_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_8_1 : HalfPair4 (2 ^ 27 * 3 ^ 8 * 5 ^ 1) :=
  hp235_14_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_29_1_6 : HalfPair4 (2 ^ 29 * 3 ^ 1 * 5 ^ 6) :=
  hp235_15_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_29_2_5 : HalfPair4 (2 ^ 29 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 2, 3, 1, 4, 3, 3, 2, 2, 1, 1, 1, 3, 1, 3, 1, 4, 4, 4, 3, 1, 3, 4, 1, 3, 2, 2, 1, 1, 3, 1, 2, 3, 1]) (v := [1, 3, 1, 3, 2, 2, 1, 2, 1, 3, 1, 4, 2, 3, 2, 3, 4, 1, 2, 1, 3, 1, 3, 3, 1, 2, 2, 3, 1, 4, 1, 1, 3, 2, 1, 3]) rfl

private theorem hp235_29_3_4 : HalfPair4 (2 ^ 29 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 4, 1, 1, 4, 3, 2, 3, 1, 2, 1, 3, 1, 1, 3, 1, 4, 1, 3, 1, 2, 4, 3, 3, 1, 2, 1, 2, 2, 2, 1, 4, 4]) (v := [1, 2, 2, 2, 1, 1, 3, 4, 1, 1, 1, 3, 3, 3, 1, 1, 3, 2, 2, 2, 3, 2, 1, 2, 1, 2, 1, 3, 3, 4, 1, 4, 4, 1, 2, 1]) rfl

private theorem hp235_29_4_3 : HalfPair4 (2 ^ 29 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 1, 1, 2, 2, 2, 1, 2, 4, 1, 3, 1, 1, 3, 2, 4, 3, 3, 1, 3, 1, 1, 3, 1, 3, 1, 1, 1, 3, 2, 1, 2, 1]) (v := [1, 2, 1, 4, 3, 1, 1, 4, 1, 4, 2, 1, 2, 2, 3, 1, 1, 3, 1, 3, 4, 1, 3, 3, 1, 1, 3, 2, 3, 2, 3, 1, 2, 4]) rfl

private theorem hp235_29_5_2 : HalfPair4 (2 ^ 29 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 3, 1, 3, 4, 2, 3, 4, 1, 4, 4, 4, 4, 2, 3, 1, 2, 1, 2, 1, 3, 3, 1, 2, 1, 3, 4, 3, 1]) (v := [1, 2, 2, 3, 3, 1, 2, 1, 1, 1, 4, 3, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 3, 4, 3, 1, 3, 3, 3, 1, 3, 1, 3]) rfl

private theorem hp235_29_6_1 : HalfPair4 (2 ^ 29 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 1, 4, 4, 1, 2, 2, 2, 2, 2, 1, 4, 4, 4, 1, 3, 1, 1, 2, 1, 1, 1, 2, 1, 4, 3, 1, 1, 1, 3, 3, 3, 1]) (v := [1, 3, 1, 1, 2, 1, 4, 4, 1, 4, 1, 4, 4, 1, 2, 1, 4, 3, 1, 1, 4, 2, 4, 4, 1, 3, 2, 3, 1, 2, 1, 3]) rfl

private theorem hp235_30_2_4 : HalfPair4 (2 ^ 30 * 3 ^ 2 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 3, 1, 2, 1, 1, 3, 2, 2, 1, 1, 4, 4, 1, 3, 4, 3, 2, 4, 3, 3, 3, 4, 4, 2, 2, 1, 3, 1, 3]) (v := [1, 2, 1, 3, 4, 1, 1, 3, 1, 4, 1, 1, 2, 1, 4, 3, 1, 3, 1, 3, 1, 3, 4, 1, 2, 1, 4, 4, 3, 1, 4, 4, 3, 1]) rfl

private theorem hp235_30_4_2 : HalfPair4 (2 ^ 30 * 3 ^ 4 * 5 ^ 2) :=
  hp235_14_2_1.cone235_mul_four rfl rfl rfl

private theorem hp235_31_1_4 : HalfPair4 (2 ^ 31 * 3 ^ 1 * 5 ^ 4) :=
  hp235_16_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_31_4_1 : HalfPair4 (2 ^ 31 * 3 ^ 4 * 5 ^ 1) :=
  hp235_16_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_33_1_2 : HalfPair4 (2 ^ 33 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 4, 4, 4, 2, 1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 1, 1, 3, 2, 1, 3, 3, 3, 1, 1, 3, 1, 1, 1, 2, 1]) (v := [1, 2, 1, 2, 1, 2, 1, 3, 1, 2, 1, 2, 4, 1, 4, 1, 4, 3, 3, 1, 1, 3, 1, 2, 3, 1, 2, 1, 3, 1, 1, 3, 2, 4]) rfl

private theorem hp235_33_2_1 : HalfPair4 (2 ^ 33 * 3 ^ 2 * 5 ^ 1) :=
  hp235_17_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_11_2_24 : HalfPair4 (2 ^ 11 * 3 ^ 2 * 5 ^ 24) :=
  hp235_5_1_12.cone235_mul_two rfl rfl rfl

private theorem hp235_11_8_18 : HalfPair4 (2 ^ 11 * 3 ^ 8 * 5 ^ 18) :=
  hp235_5_4_9.cone235_mul_two rfl rfl rfl

private theorem hp235_11_10_16 : HalfPair4 (2 ^ 11 * 3 ^ 10 * 5 ^ 16) :=
  hp235_5_5_8.cone235_mul_two rfl rfl rfl

private theorem hp235_11_16_10 : HalfPair4 (2 ^ 11 * 3 ^ 16 * 5 ^ 10) :=
  hp235_5_8_5.cone235_mul_two rfl rfl rfl

private theorem hp235_11_18_8 : HalfPair4 (2 ^ 11 * 3 ^ 18 * 5 ^ 8) :=
  hp235_5_9_4.cone235_mul_two rfl rfl rfl

private theorem hp235_11_24_2 : HalfPair4 (2 ^ 11 * 3 ^ 24 * 5 ^ 2) :=
  hp235_5_12_1.cone235_mul_two rfl rfl rfl

private theorem hp235_12_1_24 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 24) :=
  hp235_6_0_12.cone235_mul_three rfl rfl rfl

private theorem hp235_12_8_17 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 17) :=
  hp235_6_4_8.cone235_mul_five rfl rfl rfl

private theorem hp235_12_9_16 : HalfPair4 (2 ^ 12 * 3 ^ 9 * 5 ^ 16) :=
  hp235_6_4_8.cone235_mul_three rfl rfl rfl

private theorem hp235_12_16_9 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 9) :=
  hp235_6_8_4.cone235_mul_five rfl rfl rfl

private theorem hp235_12_17_8 : HalfPair4 (2 ^ 12 * 3 ^ 17 * 5 ^ 8) :=
  hp235_6_8_4.cone235_mul_three rfl rfl rfl

private theorem hp235_12_24_1 : HalfPair4 (2 ^ 12 * 3 ^ 24 * 5 ^ 1) :=
  hp235_6_12_0.cone235_mul_five rfl rfl rfl

private theorem hp235_13_8_16 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 16) :=
  hp235_6_4_8.cone235_mul_two rfl rfl rfl

private theorem hp235_13_16_8 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 8) :=
  hp235_6_8_4.cone235_mul_two rfl rfl rfl

private theorem hp235_14_1_22 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 22) :=
  hp235_7_0_11.cone235_mul_three rfl rfl rfl

private theorem hp235_14_2_21 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 21) :=
  hp235_7_1_10.cone235_mul_five rfl rfl rfl

private theorem hp235_14_3_20 : HalfPair4 (2 ^ 14 * 3 ^ 3 * 5 ^ 20) :=
  hp235_7_1_10.cone235_mul_three rfl rfl rfl

private theorem hp235_14_4_19 : HalfPair4 (2 ^ 14 * 3 ^ 4 * 5 ^ 19) :=
  hp235_7_2_9.cone235_mul_five rfl rfl rfl

private theorem hp235_14_5_18 : HalfPair4 (2 ^ 14 * 3 ^ 5 * 5 ^ 18) :=
  hp235_7_2_9.cone235_mul_three rfl rfl rfl

private theorem hp235_14_6_17 : HalfPair4 (2 ^ 14 * 3 ^ 6 * 5 ^ 17) :=
  hp235_7_3_8.cone235_mul_five rfl rfl rfl

private theorem hp235_14_7_16 : HalfPair4 (2 ^ 14 * 3 ^ 7 * 5 ^ 16) :=
  hp235_7_3_8.cone235_mul_three rfl rfl rfl

private theorem hp235_14_16_7 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 7) :=
  hp235_7_8_3.cone235_mul_five rfl rfl rfl

private theorem hp235_14_17_6 : HalfPair4 (2 ^ 14 * 3 ^ 17 * 5 ^ 6) :=
  hp235_7_8_3.cone235_mul_three rfl rfl rfl

private theorem hp235_14_18_5 : HalfPair4 (2 ^ 14 * 3 ^ 18 * 5 ^ 5) :=
  hp235_7_9_2.cone235_mul_five rfl rfl rfl

private theorem hp235_14_19_4 : HalfPair4 (2 ^ 14 * 3 ^ 19 * 5 ^ 4) :=
  hp235_7_9_2.cone235_mul_three rfl rfl rfl

private theorem hp235_14_20_3 : HalfPair4 (2 ^ 14 * 3 ^ 20 * 5 ^ 3) :=
  hp235_7_10_1.cone235_mul_five rfl rfl rfl

private theorem hp235_14_21_2 : HalfPair4 (2 ^ 14 * 3 ^ 21 * 5 ^ 2) :=
  hp235_7_10_1.cone235_mul_three rfl rfl rfl

private theorem hp235_14_22_1 : HalfPair4 (2 ^ 14 * 3 ^ 22 * 5 ^ 1) :=
  hp235_7_11_0.cone235_mul_five rfl rfl rfl

private theorem hp235_15_2_20 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 20) :=
  hp235_7_1_10.cone235_mul_two rfl rfl rfl

private theorem hp235_15_4_18 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 18) :=
  hp235_7_2_9.cone235_mul_two rfl rfl rfl

private theorem hp235_15_6_16 : HalfPair4 (2 ^ 15 * 3 ^ 6 * 5 ^ 16) :=
  hp235_7_3_8.cone235_mul_two rfl rfl rfl

private theorem hp235_15_16_6 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 6) :=
  hp235_7_8_3.cone235_mul_two rfl rfl rfl

private theorem hp235_15_18_4 : HalfPair4 (2 ^ 15 * 3 ^ 18 * 5 ^ 4) :=
  hp235_7_9_2.cone235_mul_two rfl rfl rfl

private theorem hp235_15_20_2 : HalfPair4 (2 ^ 15 * 3 ^ 20 * 5 ^ 2) :=
  hp235_7_10_1.cone235_mul_two rfl rfl rfl

private theorem hp235_16_1_20 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 20) :=
  hp235_8_0_10.cone235_mul_three rfl rfl rfl

private theorem hp235_16_4_17 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 17) :=
  hp235_8_2_8.cone235_mul_five rfl rfl rfl

private theorem hp235_16_5_16 : HalfPair4 (2 ^ 16 * 3 ^ 5 * 5 ^ 16) :=
  hp235_8_2_8.cone235_mul_three rfl rfl rfl

private theorem hp235_16_16_5 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 5) :=
  hp235_8_8_2.cone235_mul_five rfl rfl rfl

private theorem hp235_16_17_4 : HalfPair4 (2 ^ 16 * 3 ^ 17 * 5 ^ 4) :=
  hp235_8_8_2.cone235_mul_three rfl rfl rfl

private theorem hp235_16_20_1 : HalfPair4 (2 ^ 16 * 3 ^ 20 * 5 ^ 1) :=
  hp235_8_10_0.cone235_mul_five rfl rfl rfl

private theorem hp235_17_4_16 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 16) :=
  hp235_8_2_8.cone235_mul_two rfl rfl rfl

private theorem hp235_17_16_4 : HalfPair4 (2 ^ 17 * 3 ^ 16 * 5 ^ 4) :=
  hp235_8_8_2.cone235_mul_two rfl rfl rfl

private theorem hp235_18_1_18 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 18) :=
  hp235_9_0_9.cone235_mul_three rfl rfl rfl

private theorem hp235_18_2_17 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 17) :=
  hp235_9_1_8.cone235_mul_five rfl rfl rfl

private theorem hp235_18_3_16 : HalfPair4 (2 ^ 18 * 3 ^ 3 * 5 ^ 16) :=
  hp235_9_1_8.cone235_mul_three rfl rfl rfl

private theorem hp235_18_16_3 : HalfPair4 (2 ^ 18 * 3 ^ 16 * 5 ^ 3) :=
  hp235_9_8_1.cone235_mul_five rfl rfl rfl

private theorem hp235_18_17_2 : HalfPair4 (2 ^ 18 * 3 ^ 17 * 5 ^ 2) :=
  hp235_9_8_1.cone235_mul_three rfl rfl rfl

private theorem hp235_18_18_1 : HalfPair4 (2 ^ 18 * 3 ^ 18 * 5 ^ 1) :=
  hp235_9_9_0.cone235_mul_five rfl rfl rfl

private theorem hp235_19_2_16 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 16) :=
  hp235_9_1_8.cone235_mul_two rfl rfl rfl

private theorem hp235_19_16_2 : HalfPair4 (2 ^ 19 * 3 ^ 16 * 5 ^ 2) :=
  hp235_9_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_20_1_16 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 16) :=
  hp235_10_0_8.cone235_mul_three rfl rfl rfl

private theorem hp235_20_16_1 : HalfPair4 (2 ^ 20 * 3 ^ 16 * 5 ^ 1) :=
  hp235_10_8_0.cone235_mul_five rfl rfl rfl

private theorem hp235_22_1_14 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 14) :=
  hp235_11_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_22_2_13 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 13) :=
  hp235_11_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_22_3_12 : HalfPair4 (2 ^ 22 * 3 ^ 3 * 5 ^ 12) :=
  hp235_11_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_22_4_11 : HalfPair4 (2 ^ 22 * 3 ^ 4 * 5 ^ 11) :=
  hp235_11_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_22_5_10 : HalfPair4 (2 ^ 22 * 3 ^ 5 * 5 ^ 10) :=
  hp235_11_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_22_6_9 : HalfPair4 (2 ^ 22 * 3 ^ 6 * 5 ^ 9) :=
  hp235_11_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_22_7_8 : HalfPair4 (2 ^ 22 * 3 ^ 7 * 5 ^ 8) :=
  hp235_11_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_22_8_7 : HalfPair4 (2 ^ 22 * 3 ^ 8 * 5 ^ 7) :=
  hp235_11_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_22_9_6 : HalfPair4 (2 ^ 22 * 3 ^ 9 * 5 ^ 6) :=
  hp235_11_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_22_10_5 : HalfPair4 (2 ^ 22 * 3 ^ 10 * 5 ^ 5) :=
  hp235_11_5_2.cone235_mul_five rfl rfl rfl

private theorem hp235_22_11_4 : HalfPair4 (2 ^ 22 * 3 ^ 11 * 5 ^ 4) :=
  hp235_11_5_2.cone235_mul_three rfl rfl rfl

private theorem hp235_22_12_3 : HalfPair4 (2 ^ 22 * 3 ^ 12 * 5 ^ 3) :=
  hp235_11_6_1.cone235_mul_five rfl rfl rfl

private theorem hp235_22_13_2 : HalfPair4 (2 ^ 22 * 3 ^ 13 * 5 ^ 2) :=
  hp235_11_6_1.cone235_mul_three rfl rfl rfl

private theorem hp235_22_14_1 : HalfPair4 (2 ^ 22 * 3 ^ 14 * 5 ^ 1) :=
  hp235_11_7_0.cone235_mul_five rfl rfl rfl

private theorem hp235_23_2_12 : HalfPair4 (2 ^ 23 * 3 ^ 2 * 5 ^ 12) :=
  hp235_11_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_23_4_10 : HalfPair4 (2 ^ 23 * 3 ^ 4 * 5 ^ 10) :=
  hp235_11_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_23_6_8 : HalfPair4 (2 ^ 23 * 3 ^ 6 * 5 ^ 8) :=
  hp235_11_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_23_8_6 : HalfPair4 (2 ^ 23 * 3 ^ 8 * 5 ^ 6) :=
  hp235_11_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_23_10_4 : HalfPair4 (2 ^ 23 * 3 ^ 10 * 5 ^ 4) :=
  hp235_11_5_2.cone235_mul_two rfl rfl rfl

private theorem hp235_23_12_2 : HalfPair4 (2 ^ 23 * 3 ^ 12 * 5 ^ 2) :=
  hp235_11_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_24_1_12 : HalfPair4 (2 ^ 24 * 3 ^ 1 * 5 ^ 12) :=
  hp235_12_0_6.cone235_mul_three rfl rfl rfl

private theorem hp235_24_4_9 : HalfPair4 (2 ^ 24 * 3 ^ 4 * 5 ^ 9) :=
  hp235_12_2_4.cone235_mul_five rfl rfl rfl

private theorem hp235_24_5_8 : HalfPair4 (2 ^ 24 * 3 ^ 5 * 5 ^ 8) :=
  hp235_12_2_4.cone235_mul_three rfl rfl rfl

private theorem hp235_24_8_5 : HalfPair4 (2 ^ 24 * 3 ^ 8 * 5 ^ 5) :=
  hp235_12_4_2.cone235_mul_five rfl rfl rfl

private theorem hp235_24_9_4 : HalfPair4 (2 ^ 24 * 3 ^ 9 * 5 ^ 4) :=
  hp235_12_4_2.cone235_mul_three rfl rfl rfl

private theorem hp235_24_12_1 : HalfPair4 (2 ^ 24 * 3 ^ 12 * 5 ^ 1) :=
  hp235_12_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_25_4_8 : HalfPair4 (2 ^ 25 * 3 ^ 4 * 5 ^ 8) :=
  hp235_12_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_25_8_4 : HalfPair4 (2 ^ 25 * 3 ^ 8 * 5 ^ 4) :=
  hp235_12_4_2.cone235_mul_two rfl rfl rfl

private theorem hp235_26_1_10 : HalfPair4 (2 ^ 26 * 3 ^ 1 * 5 ^ 10) :=
  hp235_13_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_26_2_9 : HalfPair4 (2 ^ 26 * 3 ^ 2 * 5 ^ 9) :=
  hp235_13_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_26_3_8 : HalfPair4 (2 ^ 26 * 3 ^ 3 * 5 ^ 8) :=
  hp235_13_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_26_8_3 : HalfPair4 (2 ^ 26 * 3 ^ 8 * 5 ^ 3) :=
  hp235_13_4_1.cone235_mul_five rfl rfl rfl

private theorem hp235_26_9_2 : HalfPair4 (2 ^ 26 * 3 ^ 9 * 5 ^ 2) :=
  hp235_13_4_1.cone235_mul_three rfl rfl rfl

private theorem hp235_26_10_1 : HalfPair4 (2 ^ 26 * 3 ^ 10 * 5 ^ 1) :=
  hp235_13_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_27_2_8 : HalfPair4 (2 ^ 27 * 3 ^ 2 * 5 ^ 8) :=
  hp235_13_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_27_8_2 : HalfPair4 (2 ^ 27 * 3 ^ 8 * 5 ^ 2) :=
  hp235_13_4_1.cone235_mul_two rfl rfl rfl

private theorem hp235_28_1_8 : HalfPair4 (2 ^ 28 * 3 ^ 1 * 5 ^ 8) :=
  hp235_14_0_4.cone235_mul_three rfl rfl rfl

private theorem hp235_28_8_1 : HalfPair4 (2 ^ 28 * 3 ^ 8 * 5 ^ 1) :=
  hp235_14_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_30_1_6 : HalfPair4 (2 ^ 30 * 3 ^ 1 * 5 ^ 6) :=
  hp235_15_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_30_2_5 : HalfPair4 (2 ^ 30 * 3 ^ 2 * 5 ^ 5) :=
  halfPair4_of_check (w := [3, 1, 4, 3, 2, 4, 3, 2, 3, 1, 1, 4, 4, 1, 2, 1, 2, 4, 2, 3, 1, 3, 1, 3, 1, 3, 1, 4, 4, 1, 4, 1, 3, 1]) (v := [1, 3, 4, 1, 3, 1, 3, 4, 1, 1, 1, 3, 1, 1, 2, 1, 4, 4, 2, 1, 2, 1, 1, 1, 3, 4, 3, 2, 3, 4, 1, 2, 2, 2, 2, 3]) rfl

private theorem hp235_30_3_4 : HalfPair4 (2 ^ 30 * 3 ^ 3 * 5 ^ 4) :=
  halfPair4_of_check (w := [3, 1, 2, 4, 1, 3, 2, 2, 2, 2, 2, 2, 1, 1, 3, 1, 1, 1, 4, 3, 1, 1, 3, 1, 1, 3, 3, 1, 2, 1, 1, 3, 4, 4, 2, 3]) (v := [1, 3, 2, 1, 2, 2, 3, 1, 4, 1, 4, 1, 4, 1, 1, 3, 2, 3, 4, 1, 1, 3, 1, 1, 3, 1, 3, 4, 1, 1, 4, 4, 3, 1, 3, 1]) rfl

private theorem hp235_30_4_3 : HalfPair4 (2 ^ 30 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [3, 2, 3, 3, 1, 3, 2, 3, 1, 1, 1, 3, 1, 4, 1, 3, 1, 3, 4, 1, 3, 2, 2, 1, 1, 4, 3, 4, 2, 1, 3, 2, 3, 1]) (v := [1, 3, 1, 3, 1, 3, 3, 1, 1, 1, 3, 2, 3, 2, 2, 2, 3, 3, 1, 2, 2, 3, 1, 4, 1, 1, 2, 1, 2, 1, 2, 1, 2, 3, 1, 1, 1, 3]) rfl

private theorem hp235_30_5_2 : HalfPair4 (2 ^ 30 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 3, 1, 3, 3, 1, 2, 2, 3, 1, 4, 3, 1, 3, 1, 3, 4, 2, 3, 2, 4, 3, 4, 1, 1, 2, 1, 1, 4, 1, 1, 3]) (v := [1, 2, 1, 3, 3, 1, 3, 4, 1, 3, 2, 2, 1, 3, 3, 2, 4, 3, 1, 3, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 4, 1, 1, 2, 1, 1, 3, 1]) rfl

private theorem hp235_30_6_1 : HalfPair4 (2 ^ 30 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 4, 1, 2, 2, 2, 2, 3, 1, 3, 2, 3, 1, 3, 2, 2, 2, 2, 1, 2, 4, 1, 1, 2, 1, 2, 1, 3, 1, 1, 3]) (v := [1, 3, 3, 1, 2, 1, 4, 4, 1, 4, 1, 3, 2, 3, 1, 3, 2, 3, 1, 4, 1, 4, 2, 1, 2, 1, 1, 4, 3, 3, 1, 1, 3, 1]) rfl

private theorem hp235_31_2_4 : HalfPair4 (2 ^ 31 * 3 ^ 2 * 5 ^ 4) :=
  hp235_16_0_2.cone235_mul_nine_halves (by decide) rfl rfl rfl

private theorem hp235_31_4_2 : HalfPair4 (2 ^ 31 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 4, 1, 3, 2, 2, 1, 2, 3, 1, 2, 1, 2, 1, 2, 4, 1, 1, 4, 4, 3, 2, 4, 3, 1, 3, 1, 3, 1]) (v := [1, 3, 1, 3, 1, 3, 1, 2, 2, 3, 1, 4, 2, 1, 3, 3, 4, 2, 1, 2, 1, 1, 3, 4, 4, 1, 1, 1, 2, 1, 3, 3, 2, 3]) rfl

private theorem hp235_32_1_4 : HalfPair4 (2 ^ 32 * 3 ^ 1 * 5 ^ 4) :=
  hp235_16_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_32_4_1 : HalfPair4 (2 ^ 32 * 3 ^ 4 * 5 ^ 1) :=
  hp235_16_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_34_1_2 : HalfPair4 (2 ^ 34 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 2, 3, 4, 2, 2, 1, 2, 3, 1, 1, 4, 4, 4, 2, 3, 4, 2, 4, 3, 1, 4, 1, 1, 2, 1, 2, 3, 1]) (v := [1, 3, 2, 1, 4, 3, 1, 4, 2, 1, 3, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 4, 3, 1, 3, 4, 2, 2, 1, 1, 4, 2, 1, 3]) rfl

private theorem hp235_34_2_1 : HalfPair4 (2 ^ 34 * 3 ^ 2 * 5 ^ 1) :=
  hp235_17_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_12_2_24 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 24) :=
  hp235_5_1_12.cone235_mul_four rfl rfl rfl

private theorem hp235_12_8_18 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 18) :=
  hp235_5_4_9.cone235_mul_four rfl rfl rfl

private theorem hp235_12_10_16 : HalfPair4 (2 ^ 12 * 3 ^ 10 * 5 ^ 16) :=
  hp235_5_5_8.cone235_mul_four rfl rfl rfl

private theorem hp235_12_16_10 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 10) :=
  hp235_5_8_5.cone235_mul_four rfl rfl rfl

private theorem hp235_12_18_8 : HalfPair4 (2 ^ 12 * 3 ^ 18 * 5 ^ 8) :=
  hp235_5_9_4.cone235_mul_four rfl rfl rfl

private theorem hp235_12_24_2 : HalfPair4 (2 ^ 12 * 3 ^ 24 * 5 ^ 2) :=
  hp235_5_12_1.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_24 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 24) :=
  hp235_7_0_12.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_8_17 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 17) :=
  hp235_7_4_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_9_16 : HalfPair4 (2 ^ 13 * 3 ^ 9 * 5 ^ 16) :=
  hp235_7_4_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_16_9 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 9) :=
  hp235_7_8_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_17_8 : HalfPair4 (2 ^ 13 * 3 ^ 17 * 5 ^ 8) :=
  hp235_7_8_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_24_1 : HalfPair4 (2 ^ 13 * 3 ^ 24 * 5 ^ 1) :=
  hp235_7_12_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_14_8_16 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 16) :=
  hp235_6_4_8.cone235_mul_four rfl rfl rfl

private theorem hp235_14_16_8 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 8) :=
  hp235_6_8_4.cone235_mul_four rfl rfl rfl

private theorem hp235_15_1_22 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 22) :=
  hp235_8_0_11.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_2_21 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 21) :=
  hp235_8_1_10.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_3_20 : HalfPair4 (2 ^ 15 * 3 ^ 3 * 5 ^ 20) :=
  hp235_8_1_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_4_19 : HalfPair4 (2 ^ 15 * 3 ^ 4 * 5 ^ 19) :=
  hp235_8_2_9.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_5_18 : HalfPair4 (2 ^ 15 * 3 ^ 5 * 5 ^ 18) :=
  hp235_8_2_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_6_17 : HalfPair4 (2 ^ 15 * 3 ^ 6 * 5 ^ 17) :=
  hp235_8_3_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_7_16 : HalfPair4 (2 ^ 15 * 3 ^ 7 * 5 ^ 16) :=
  hp235_8_3_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_16_7 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 7) :=
  hp235_8_8_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_17_6 : HalfPair4 (2 ^ 15 * 3 ^ 17 * 5 ^ 6) :=
  hp235_8_8_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_18_5 : HalfPair4 (2 ^ 15 * 3 ^ 18 * 5 ^ 5) :=
  hp235_8_9_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_19_4 : HalfPair4 (2 ^ 15 * 3 ^ 19 * 5 ^ 4) :=
  hp235_8_9_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_20_3 : HalfPair4 (2 ^ 15 * 3 ^ 20 * 5 ^ 3) :=
  hp235_8_10_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_21_2 : HalfPair4 (2 ^ 15 * 3 ^ 21 * 5 ^ 2) :=
  hp235_8_10_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_22_1 : HalfPair4 (2 ^ 15 * 3 ^ 22 * 5 ^ 1) :=
  hp235_8_11_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_16_2_20 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 20) :=
  hp235_7_1_10.cone235_mul_four rfl rfl rfl

private theorem hp235_16_4_18 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 18) :=
  hp235_7_2_9.cone235_mul_four rfl rfl rfl

private theorem hp235_16_6_16 : HalfPair4 (2 ^ 16 * 3 ^ 6 * 5 ^ 16) :=
  hp235_7_3_8.cone235_mul_four rfl rfl rfl

private theorem hp235_16_16_6 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 6) :=
  hp235_7_8_3.cone235_mul_four rfl rfl rfl

private theorem hp235_16_18_4 : HalfPair4 (2 ^ 16 * 3 ^ 18 * 5 ^ 4) :=
  hp235_7_9_2.cone235_mul_four rfl rfl rfl

private theorem hp235_16_20_2 : HalfPair4 (2 ^ 16 * 3 ^ 20 * 5 ^ 2) :=
  hp235_7_10_1.cone235_mul_four rfl rfl rfl

private theorem hp235_17_1_20 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 20) :=
  hp235_9_0_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_4_17 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 17) :=
  hp235_9_2_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_5_16 : HalfPair4 (2 ^ 17 * 3 ^ 5 * 5 ^ 16) :=
  hp235_9_2_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_16_5 : HalfPair4 (2 ^ 17 * 3 ^ 16 * 5 ^ 5) :=
  hp235_9_8_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_17_4 : HalfPair4 (2 ^ 17 * 3 ^ 17 * 5 ^ 4) :=
  hp235_9_8_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_20_1 : HalfPair4 (2 ^ 17 * 3 ^ 20 * 5 ^ 1) :=
  hp235_9_10_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_18_4_16 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 16) :=
  hp235_8_2_8.cone235_mul_four rfl rfl rfl

private theorem hp235_18_16_4 : HalfPair4 (2 ^ 18 * 3 ^ 16 * 5 ^ 4) :=
  hp235_8_8_2.cone235_mul_four rfl rfl rfl

private theorem hp235_19_1_18 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 18) :=
  hp235_10_0_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_2_17 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 17) :=
  hp235_10_1_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_3_16 : HalfPair4 (2 ^ 19 * 3 ^ 3 * 5 ^ 16) :=
  hp235_10_1_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_16_3 : HalfPair4 (2 ^ 19 * 3 ^ 16 * 5 ^ 3) :=
  hp235_10_8_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_17_2 : HalfPair4 (2 ^ 19 * 3 ^ 17 * 5 ^ 2) :=
  hp235_10_8_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_18_1 : HalfPair4 (2 ^ 19 * 3 ^ 18 * 5 ^ 1) :=
  hp235_10_9_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_20_2_16 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 16) :=
  hp235_9_1_8.cone235_mul_four rfl rfl rfl

private theorem hp235_20_16_2 : HalfPair4 (2 ^ 20 * 3 ^ 16 * 5 ^ 2) :=
  hp235_9_8_1.cone235_mul_four rfl rfl rfl

private theorem hp235_21_1_16 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 16) :=
  hp235_11_0_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_16_1 : HalfPair4 (2 ^ 21 * 3 ^ 16 * 5 ^ 1) :=
  hp235_11_8_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_1_14 : HalfPair4 (2 ^ 23 * 3 ^ 1 * 5 ^ 14) :=
  hp235_12_0_7.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_2_13 : HalfPair4 (2 ^ 23 * 3 ^ 2 * 5 ^ 13) :=
  hp235_12_1_6.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_3_12 : HalfPair4 (2 ^ 23 * 3 ^ 3 * 5 ^ 12) :=
  hp235_12_1_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_4_11 : HalfPair4 (2 ^ 23 * 3 ^ 4 * 5 ^ 11) :=
  hp235_12_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_5_10 : HalfPair4 (2 ^ 23 * 3 ^ 5 * 5 ^ 10) :=
  hp235_12_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_6_9 : HalfPair4 (2 ^ 23 * 3 ^ 6 * 5 ^ 9) :=
  hp235_12_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_7_8 : HalfPair4 (2 ^ 23 * 3 ^ 7 * 5 ^ 8) :=
  hp235_12_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_8_7 : HalfPair4 (2 ^ 23 * 3 ^ 8 * 5 ^ 7) :=
  hp235_12_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_9_6 : HalfPair4 (2 ^ 23 * 3 ^ 9 * 5 ^ 6) :=
  hp235_12_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_10_5 : HalfPair4 (2 ^ 23 * 3 ^ 10 * 5 ^ 5) :=
  hp235_12_5_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_11_4 : HalfPair4 (2 ^ 23 * 3 ^ 11 * 5 ^ 4) :=
  hp235_12_5_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_12_3 : HalfPair4 (2 ^ 23 * 3 ^ 12 * 5 ^ 3) :=
  hp235_12_6_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_23_13_2 : HalfPair4 (2 ^ 23 * 3 ^ 13 * 5 ^ 2) :=
  hp235_12_6_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_14_1 : HalfPair4 (2 ^ 23 * 3 ^ 14 * 5 ^ 1) :=
  hp235_12_7_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_24_2_12 : HalfPair4 (2 ^ 24 * 3 ^ 2 * 5 ^ 12) :=
  hp235_11_1_6.cone235_mul_four rfl rfl rfl

private theorem hp235_24_4_10 : HalfPair4 (2 ^ 24 * 3 ^ 4 * 5 ^ 10) :=
  hp235_11_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_24_6_8 : HalfPair4 (2 ^ 24 * 3 ^ 6 * 5 ^ 8) :=
  hp235_11_3_4.cone235_mul_four rfl rfl rfl

private theorem hp235_24_8_6 : HalfPair4 (2 ^ 24 * 3 ^ 8 * 5 ^ 6) :=
  hp235_11_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_24_10_4 : HalfPair4 (2 ^ 24 * 3 ^ 10 * 5 ^ 4) :=
  hp235_11_5_2.cone235_mul_four rfl rfl rfl

private theorem hp235_24_12_2 : HalfPair4 (2 ^ 24 * 3 ^ 12 * 5 ^ 2) :=
  hp235_11_6_1.cone235_mul_four rfl rfl rfl

private theorem hp235_25_1_12 : HalfPair4 (2 ^ 25 * 3 ^ 1 * 5 ^ 12) :=
  hp235_13_0_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_4_9 : HalfPair4 (2 ^ 25 * 3 ^ 4 * 5 ^ 9) :=
  hp235_13_2_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_5_8 : HalfPair4 (2 ^ 25 * 3 ^ 5 * 5 ^ 8) :=
  hp235_13_2_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_8_5 : HalfPair4 (2 ^ 25 * 3 ^ 8 * 5 ^ 5) :=
  hp235_13_4_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_9_4 : HalfPair4 (2 ^ 25 * 3 ^ 9 * 5 ^ 4) :=
  hp235_13_4_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_12_1 : HalfPair4 (2 ^ 25 * 3 ^ 12 * 5 ^ 1) :=
  hp235_13_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_26_4_8 : HalfPair4 (2 ^ 26 * 3 ^ 4 * 5 ^ 8) :=
  hp235_12_2_4.cone235_mul_four rfl rfl rfl

private theorem hp235_26_8_4 : HalfPair4 (2 ^ 26 * 3 ^ 8 * 5 ^ 4) :=
  hp235_12_4_2.cone235_mul_four rfl rfl rfl

private theorem hp235_27_1_10 : HalfPair4 (2 ^ 27 * 3 ^ 1 * 5 ^ 10) :=
  hp235_14_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_2_9 : HalfPair4 (2 ^ 27 * 3 ^ 2 * 5 ^ 9) :=
  hp235_14_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_27_3_8 : HalfPair4 (2 ^ 27 * 3 ^ 3 * 5 ^ 8) :=
  hp235_14_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_8_3 : HalfPair4 (2 ^ 27 * 3 ^ 8 * 5 ^ 3) :=
  hp235_14_4_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_27_9_2 : HalfPair4 (2 ^ 27 * 3 ^ 9 * 5 ^ 2) :=
  hp235_14_4_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_10_1 : HalfPair4 (2 ^ 27 * 3 ^ 10 * 5 ^ 1) :=
  hp235_14_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_28_2_8 : HalfPair4 (2 ^ 28 * 3 ^ 2 * 5 ^ 8) :=
  hp235_13_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_28_8_2 : HalfPair4 (2 ^ 28 * 3 ^ 8 * 5 ^ 2) :=
  hp235_13_4_1.cone235_mul_four rfl rfl rfl

private theorem hp235_29_1_8 : HalfPair4 (2 ^ 29 * 3 ^ 1 * 5 ^ 8) :=
  hp235_15_0_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_29_8_1 : HalfPair4 (2 ^ 29 * 3 ^ 8 * 5 ^ 1) :=
  hp235_15_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_31_1_6 : HalfPair4 (2 ^ 31 * 3 ^ 1 * 5 ^ 6) :=
  hp235_16_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_31_2_5 : HalfPair4 (2 ^ 31 * 3 ^ 2 * 5 ^ 5) :=
  hp235_16_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_31_3_4 : HalfPair4 (2 ^ 31 * 3 ^ 3 * 5 ^ 4) :=
  hp235_16_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_31_4_3 : HalfPair4 (2 ^ 31 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 2, 4, 2, 4, 3, 3, 2, 2, 2, 4, 3, 2, 1, 2, 1, 3, 4, 4, 1, 3, 1, 3, 1, 1, 4, 2, 3, 1, 2, 1, 3]) (v := [1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 3, 1, 4, 1, 3, 4, 1, 2, 4, 3, 1, 2, 1, 4, 3, 2, 3, 1, 1, 2, 1, 1, 1, 3, 3, 3, 1]) rfl

private theorem hp235_31_5_2 : HalfPair4 (2 ^ 31 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 3, 4, 3, 1, 2, 3, 2, 2, 1, 2, 1, 3, 1, 3, 1, 1, 3, 2, 3, 1, 1, 3, 2, 1, 3, 1, 1, 3, 1, 4, 4, 1, 2, 1]) (v := [1, 3, 1, 3, 1, 3, 1, 3, 2, 1, 3, 1, 4, 3, 3, 2, 3, 1, 1, 3, 1, 3, 1, 1, 3, 1, 2, 3, 1, 1, 3, 2, 2, 1, 4, 4]) rfl

private theorem hp235_31_6_1 : HalfPair4 (2 ^ 31 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 2, 1, 2, 1, 2, 3, 2, 3, 4, 1, 3, 4, 4, 2, 4, 1, 3, 1, 1, 4, 1, 3, 1, 2, 1, 3, 1, 4]) (v := [1, 3, 1, 3, 4, 1, 2, 4, 2, 1, 3, 1, 3, 1, 4, 3, 1, 3, 1, 2, 1, 1, 1, 2, 2, 3, 1, 1, 2, 2, 3, 3, 3, 2, 2, 1]) rfl

private theorem hp235_32_2_4 : HalfPair4 (2 ^ 32 * 3 ^ 2 * 5 ^ 4) :=
  halfPair4_of_check (w := [4, 1, 1, 4, 3, 3, 3, 2, 2, 2, 2, 1, 2, 1, 2, 2, 3, 3, 1, 4, 4, 3, 1, 3, 4, 1, 2, 3, 4, 1, 2, 4]) (v := [1, 2, 1, 1, 3, 4, 1, 2, 1, 3, 1, 4, 1, 4, 3, 4, 1, 3, 1, 3, 3, 4, 4, 2, 4, 3, 2, 1, 4, 3, 2, 1, 2, 1]) rfl

private theorem hp235_32_4_2 : HalfPair4 (2 ^ 32 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 3, 4, 2, 2, 2, 3, 1, 3, 4, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 4, 1, 1, 1, 3, 1, 4, 2, 3, 4, 2, 2, 1]) (v := [1, 2, 1, 1, 1, 4, 3, 1, 4, 1, 3, 2, 4, 3, 2, 4, 3, 3, 2, 4, 3, 2, 3, 2, 2, 1, 1, 1, 4, 3, 1, 4]) rfl

private theorem hp235_33_1_4 : HalfPair4 (2 ^ 33 * 3 ^ 1 * 5 ^ 4) :=
  hp235_17_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_33_4_1 : HalfPair4 (2 ^ 33 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 1, 3, 3, 1, 2, 2, 2, 2, 3, 1, 3, 4, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 3, 2, 3, 1, 4, 1, 3, 1]) (v := [1, 2, 1, 4, 3, 1, 3, 4, 1, 4, 1, 3, 2, 4, 3, 3, 4, 3, 4, 1, 4, 2, 1, 3, 1, 3, 2, 2, 2, 3]) rfl

private theorem hp235_35_1_2 : HalfPair4 (2 ^ 35 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 1, 3, 2, 2, 2, 3, 2, 4, 1, 3, 4, 1, 3, 1, 2, 1, 1, 3, 1, 1, 1, 3, 1, 4, 3, 1, 3, 1, 1, 2, 1, 1, 3, 1]) (v := [1, 3, 1, 1, 3, 1, 4, 1, 3, 1, 1, 1, 2, 2, 4, 3, 4, 4, 1, 1, 3, 2, 3, 2, 2, 1, 3, 3, 1, 1, 4, 1, 1, 3]) rfl

private theorem hp235_35_2_1 : HalfPair4 (2 ^ 35 * 3 ^ 2 * 5 ^ 1) :=
  hp235_18_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_12_1_26 : HalfPair4 (2 ^ 12 * 3 ^ 1 * 5 ^ 26) :=
  hp235_6_0_13.cone235_mul_three rfl rfl rfl

private theorem hp235_12_2_25 : HalfPair4 (2 ^ 12 * 3 ^ 2 * 5 ^ 25) :=
  hp235_6_1_12.cone235_mul_five rfl rfl rfl

private theorem hp235_12_3_24 : HalfPair4 (2 ^ 12 * 3 ^ 3 * 5 ^ 24) :=
  hp235_6_1_12.cone235_mul_three rfl rfl rfl

private theorem hp235_12_8_19 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 19) :=
  hp235_6_4_9.cone235_mul_five rfl rfl rfl

private theorem hp235_12_9_18 : HalfPair4 (2 ^ 12 * 3 ^ 9 * 5 ^ 18) :=
  hp235_6_4_9.cone235_mul_three rfl rfl rfl

private theorem hp235_12_10_17 : HalfPair4 (2 ^ 12 * 3 ^ 10 * 5 ^ 17) :=
  hp235_6_5_8.cone235_mul_five rfl rfl rfl

private theorem hp235_12_11_16 : HalfPair4 (2 ^ 12 * 3 ^ 11 * 5 ^ 16) :=
  hp235_6_5_8.cone235_mul_three rfl rfl rfl

private theorem hp235_12_16_11 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 11) :=
  hp235_6_8_5.cone235_mul_five rfl rfl rfl

private theorem hp235_12_17_10 : HalfPair4 (2 ^ 12 * 3 ^ 17 * 5 ^ 10) :=
  hp235_6_8_5.cone235_mul_three rfl rfl rfl

private theorem hp235_12_18_9 : HalfPair4 (2 ^ 12 * 3 ^ 18 * 5 ^ 9) :=
  hp235_6_9_4.cone235_mul_five rfl rfl rfl

private theorem hp235_12_19_8 : HalfPair4 (2 ^ 12 * 3 ^ 19 * 5 ^ 8) :=
  hp235_6_9_4.cone235_mul_three rfl rfl rfl

private theorem hp235_12_24_3 : HalfPair4 (2 ^ 12 * 3 ^ 24 * 5 ^ 3) :=
  hp235_6_12_1.cone235_mul_five rfl rfl rfl

private theorem hp235_12_25_2 : HalfPair4 (2 ^ 12 * 3 ^ 25 * 5 ^ 2) :=
  hp235_6_12_1.cone235_mul_three rfl rfl rfl

private theorem hp235_12_26_1 : HalfPair4 (2 ^ 12 * 3 ^ 26 * 5 ^ 1) :=
  hp235_6_13_0.cone235_mul_five rfl rfl rfl

private theorem hp235_13_2_24 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 24) :=
  hp235_6_1_12.cone235_mul_two rfl rfl rfl

private theorem hp235_13_8_18 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 18) :=
  hp235_6_4_9.cone235_mul_two rfl rfl rfl

private theorem hp235_13_10_16 : HalfPair4 (2 ^ 13 * 3 ^ 10 * 5 ^ 16) :=
  hp235_6_5_8.cone235_mul_two rfl rfl rfl

private theorem hp235_13_16_10 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 10) :=
  hp235_6_8_5.cone235_mul_two rfl rfl rfl

private theorem hp235_13_18_8 : HalfPair4 (2 ^ 13 * 3 ^ 18 * 5 ^ 8) :=
  hp235_6_9_4.cone235_mul_two rfl rfl rfl

private theorem hp235_13_24_2 : HalfPair4 (2 ^ 13 * 3 ^ 24 * 5 ^ 2) :=
  hp235_6_12_1.cone235_mul_two rfl rfl rfl

private theorem hp235_14_1_24 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 24) :=
  hp235_7_0_12.cone235_mul_three rfl rfl rfl

private theorem hp235_14_8_17 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 17) :=
  hp235_7_4_8.cone235_mul_five rfl rfl rfl

private theorem hp235_14_9_16 : HalfPair4 (2 ^ 14 * 3 ^ 9 * 5 ^ 16) :=
  hp235_7_4_8.cone235_mul_three rfl rfl rfl

private theorem hp235_14_16_9 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 9) :=
  hp235_7_8_4.cone235_mul_five rfl rfl rfl

private theorem hp235_14_17_8 : HalfPair4 (2 ^ 14 * 3 ^ 17 * 5 ^ 8) :=
  hp235_7_8_4.cone235_mul_three rfl rfl rfl

private theorem hp235_14_24_1 : HalfPair4 (2 ^ 14 * 3 ^ 24 * 5 ^ 1) :=
  hp235_7_12_0.cone235_mul_five rfl rfl rfl

private theorem hp235_15_8_16 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 16) :=
  hp235_7_4_8.cone235_mul_two rfl rfl rfl

private theorem hp235_15_16_8 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 8) :=
  hp235_7_8_4.cone235_mul_two rfl rfl rfl

private theorem hp235_16_1_22 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 22) :=
  hp235_8_0_11.cone235_mul_three rfl rfl rfl

private theorem hp235_16_2_21 : HalfPair4 (2 ^ 16 * 3 ^ 2 * 5 ^ 21) :=
  hp235_8_1_10.cone235_mul_five rfl rfl rfl

private theorem hp235_16_3_20 : HalfPair4 (2 ^ 16 * 3 ^ 3 * 5 ^ 20) :=
  hp235_8_1_10.cone235_mul_three rfl rfl rfl

private theorem hp235_16_4_19 : HalfPair4 (2 ^ 16 * 3 ^ 4 * 5 ^ 19) :=
  hp235_8_2_9.cone235_mul_five rfl rfl rfl

private theorem hp235_16_5_18 : HalfPair4 (2 ^ 16 * 3 ^ 5 * 5 ^ 18) :=
  hp235_8_2_9.cone235_mul_three rfl rfl rfl

private theorem hp235_16_6_17 : HalfPair4 (2 ^ 16 * 3 ^ 6 * 5 ^ 17) :=
  hp235_8_3_8.cone235_mul_five rfl rfl rfl

private theorem hp235_16_7_16 : HalfPair4 (2 ^ 16 * 3 ^ 7 * 5 ^ 16) :=
  hp235_8_3_8.cone235_mul_three rfl rfl rfl

private theorem hp235_16_16_7 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 7) :=
  hp235_8_8_3.cone235_mul_five rfl rfl rfl

private theorem hp235_16_17_6 : HalfPair4 (2 ^ 16 * 3 ^ 17 * 5 ^ 6) :=
  hp235_8_8_3.cone235_mul_three rfl rfl rfl

private theorem hp235_16_18_5 : HalfPair4 (2 ^ 16 * 3 ^ 18 * 5 ^ 5) :=
  hp235_8_9_2.cone235_mul_five rfl rfl rfl

private theorem hp235_16_19_4 : HalfPair4 (2 ^ 16 * 3 ^ 19 * 5 ^ 4) :=
  hp235_8_9_2.cone235_mul_three rfl rfl rfl

private theorem hp235_16_20_3 : HalfPair4 (2 ^ 16 * 3 ^ 20 * 5 ^ 3) :=
  hp235_8_10_1.cone235_mul_five rfl rfl rfl

private theorem hp235_16_21_2 : HalfPair4 (2 ^ 16 * 3 ^ 21 * 5 ^ 2) :=
  hp235_8_10_1.cone235_mul_three rfl rfl rfl

private theorem hp235_16_22_1 : HalfPair4 (2 ^ 16 * 3 ^ 22 * 5 ^ 1) :=
  hp235_8_11_0.cone235_mul_five rfl rfl rfl

private theorem hp235_17_2_20 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 20) :=
  hp235_8_1_10.cone235_mul_two rfl rfl rfl

private theorem hp235_17_4_18 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 18) :=
  hp235_8_2_9.cone235_mul_two rfl rfl rfl

private theorem hp235_17_6_16 : HalfPair4 (2 ^ 17 * 3 ^ 6 * 5 ^ 16) :=
  hp235_8_3_8.cone235_mul_two rfl rfl rfl

private theorem hp235_17_16_6 : HalfPair4 (2 ^ 17 * 3 ^ 16 * 5 ^ 6) :=
  hp235_8_8_3.cone235_mul_two rfl rfl rfl

private theorem hp235_17_18_4 : HalfPair4 (2 ^ 17 * 3 ^ 18 * 5 ^ 4) :=
  hp235_8_9_2.cone235_mul_two rfl rfl rfl

private theorem hp235_17_20_2 : HalfPair4 (2 ^ 17 * 3 ^ 20 * 5 ^ 2) :=
  hp235_8_10_1.cone235_mul_two rfl rfl rfl

private theorem hp235_18_1_20 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 20) :=
  hp235_9_0_10.cone235_mul_three rfl rfl rfl

private theorem hp235_18_4_17 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 17) :=
  hp235_9_2_8.cone235_mul_five rfl rfl rfl

private theorem hp235_18_5_16 : HalfPair4 (2 ^ 18 * 3 ^ 5 * 5 ^ 16) :=
  hp235_9_2_8.cone235_mul_three rfl rfl rfl

private theorem hp235_18_16_5 : HalfPair4 (2 ^ 18 * 3 ^ 16 * 5 ^ 5) :=
  hp235_9_8_2.cone235_mul_five rfl rfl rfl

private theorem hp235_18_17_4 : HalfPair4 (2 ^ 18 * 3 ^ 17 * 5 ^ 4) :=
  hp235_9_8_2.cone235_mul_three rfl rfl rfl

private theorem hp235_18_20_1 : HalfPair4 (2 ^ 18 * 3 ^ 20 * 5 ^ 1) :=
  hp235_9_10_0.cone235_mul_five rfl rfl rfl

private theorem hp235_19_4_16 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 16) :=
  hp235_9_2_8.cone235_mul_two rfl rfl rfl

private theorem hp235_19_16_4 : HalfPair4 (2 ^ 19 * 3 ^ 16 * 5 ^ 4) :=
  hp235_9_8_2.cone235_mul_two rfl rfl rfl

private theorem hp235_20_1_18 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 18) :=
  hp235_10_0_9.cone235_mul_three rfl rfl rfl

private theorem hp235_20_2_17 : HalfPair4 (2 ^ 20 * 3 ^ 2 * 5 ^ 17) :=
  hp235_10_1_8.cone235_mul_five rfl rfl rfl

private theorem hp235_20_3_16 : HalfPair4 (2 ^ 20 * 3 ^ 3 * 5 ^ 16) :=
  hp235_10_1_8.cone235_mul_three rfl rfl rfl

private theorem hp235_20_16_3 : HalfPair4 (2 ^ 20 * 3 ^ 16 * 5 ^ 3) :=
  hp235_10_8_1.cone235_mul_five rfl rfl rfl

private theorem hp235_20_17_2 : HalfPair4 (2 ^ 20 * 3 ^ 17 * 5 ^ 2) :=
  hp235_10_8_1.cone235_mul_three rfl rfl rfl

private theorem hp235_20_18_1 : HalfPair4 (2 ^ 20 * 3 ^ 18 * 5 ^ 1) :=
  hp235_10_9_0.cone235_mul_five rfl rfl rfl

private theorem hp235_21_2_16 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 16) :=
  hp235_10_1_8.cone235_mul_two rfl rfl rfl

private theorem hp235_21_16_2 : HalfPair4 (2 ^ 21 * 3 ^ 16 * 5 ^ 2) :=
  hp235_10_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_22_1_16 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 16) :=
  hp235_11_0_8.cone235_mul_three rfl rfl rfl

private theorem hp235_22_16_1 : HalfPair4 (2 ^ 22 * 3 ^ 16 * 5 ^ 1) :=
  hp235_11_8_0.cone235_mul_five rfl rfl rfl

private theorem hp235_24_1_14 : HalfPair4 (2 ^ 24 * 3 ^ 1 * 5 ^ 14) :=
  hp235_12_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_24_2_13 : HalfPair4 (2 ^ 24 * 3 ^ 2 * 5 ^ 13) :=
  hp235_12_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_24_3_12 : HalfPair4 (2 ^ 24 * 3 ^ 3 * 5 ^ 12) :=
  hp235_12_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_24_4_11 : HalfPair4 (2 ^ 24 * 3 ^ 4 * 5 ^ 11) :=
  hp235_12_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_24_5_10 : HalfPair4 (2 ^ 24 * 3 ^ 5 * 5 ^ 10) :=
  hp235_12_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_24_6_9 : HalfPair4 (2 ^ 24 * 3 ^ 6 * 5 ^ 9) :=
  hp235_12_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_24_7_8 : HalfPair4 (2 ^ 24 * 3 ^ 7 * 5 ^ 8) :=
  hp235_12_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_24_8_7 : HalfPair4 (2 ^ 24 * 3 ^ 8 * 5 ^ 7) :=
  hp235_12_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_24_9_6 : HalfPair4 (2 ^ 24 * 3 ^ 9 * 5 ^ 6) :=
  hp235_12_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_24_10_5 : HalfPair4 (2 ^ 24 * 3 ^ 10 * 5 ^ 5) :=
  hp235_12_5_2.cone235_mul_five rfl rfl rfl

private theorem hp235_24_11_4 : HalfPair4 (2 ^ 24 * 3 ^ 11 * 5 ^ 4) :=
  hp235_12_5_2.cone235_mul_three rfl rfl rfl

private theorem hp235_24_12_3 : HalfPair4 (2 ^ 24 * 3 ^ 12 * 5 ^ 3) :=
  hp235_12_6_1.cone235_mul_five rfl rfl rfl

private theorem hp235_24_13_2 : HalfPair4 (2 ^ 24 * 3 ^ 13 * 5 ^ 2) :=
  hp235_12_6_1.cone235_mul_three rfl rfl rfl

private theorem hp235_24_14_1 : HalfPair4 (2 ^ 24 * 3 ^ 14 * 5 ^ 1) :=
  hp235_12_7_0.cone235_mul_five rfl rfl rfl

private theorem hp235_25_2_12 : HalfPair4 (2 ^ 25 * 3 ^ 2 * 5 ^ 12) :=
  hp235_12_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_25_4_10 : HalfPair4 (2 ^ 25 * 3 ^ 4 * 5 ^ 10) :=
  hp235_12_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_25_6_8 : HalfPair4 (2 ^ 25 * 3 ^ 6 * 5 ^ 8) :=
  hp235_12_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_25_8_6 : HalfPair4 (2 ^ 25 * 3 ^ 8 * 5 ^ 6) :=
  hp235_12_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_25_10_4 : HalfPair4 (2 ^ 25 * 3 ^ 10 * 5 ^ 4) :=
  hp235_12_5_2.cone235_mul_two rfl rfl rfl

private theorem hp235_25_12_2 : HalfPair4 (2 ^ 25 * 3 ^ 12 * 5 ^ 2) :=
  hp235_12_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_26_1_12 : HalfPair4 (2 ^ 26 * 3 ^ 1 * 5 ^ 12) :=
  hp235_13_0_6.cone235_mul_three rfl rfl rfl

private theorem hp235_26_4_9 : HalfPair4 (2 ^ 26 * 3 ^ 4 * 5 ^ 9) :=
  hp235_13_2_4.cone235_mul_five rfl rfl rfl

private theorem hp235_26_5_8 : HalfPair4 (2 ^ 26 * 3 ^ 5 * 5 ^ 8) :=
  hp235_13_2_4.cone235_mul_three rfl rfl rfl

private theorem hp235_26_8_5 : HalfPair4 (2 ^ 26 * 3 ^ 8 * 5 ^ 5) :=
  hp235_13_4_2.cone235_mul_five rfl rfl rfl

private theorem hp235_26_9_4 : HalfPair4 (2 ^ 26 * 3 ^ 9 * 5 ^ 4) :=
  hp235_13_4_2.cone235_mul_three rfl rfl rfl

private theorem hp235_26_12_1 : HalfPair4 (2 ^ 26 * 3 ^ 12 * 5 ^ 1) :=
  hp235_13_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_27_4_8 : HalfPair4 (2 ^ 27 * 3 ^ 4 * 5 ^ 8) :=
  hp235_13_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_27_8_4 : HalfPair4 (2 ^ 27 * 3 ^ 8 * 5 ^ 4) :=
  hp235_13_4_2.cone235_mul_two rfl rfl rfl

private theorem hp235_28_1_10 : HalfPair4 (2 ^ 28 * 3 ^ 1 * 5 ^ 10) :=
  hp235_14_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_28_2_9 : HalfPair4 (2 ^ 28 * 3 ^ 2 * 5 ^ 9) :=
  hp235_14_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_28_3_8 : HalfPair4 (2 ^ 28 * 3 ^ 3 * 5 ^ 8) :=
  hp235_14_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_28_8_3 : HalfPair4 (2 ^ 28 * 3 ^ 8 * 5 ^ 3) :=
  hp235_14_4_1.cone235_mul_five rfl rfl rfl

private theorem hp235_28_9_2 : HalfPair4 (2 ^ 28 * 3 ^ 9 * 5 ^ 2) :=
  hp235_14_4_1.cone235_mul_three rfl rfl rfl

private theorem hp235_28_10_1 : HalfPair4 (2 ^ 28 * 3 ^ 10 * 5 ^ 1) :=
  hp235_14_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_29_2_8 : HalfPair4 (2 ^ 29 * 3 ^ 2 * 5 ^ 8) :=
  hp235_14_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_29_8_2 : HalfPair4 (2 ^ 29 * 3 ^ 8 * 5 ^ 2) :=
  hp235_14_4_1.cone235_mul_two rfl rfl rfl

private theorem hp235_30_1_8 : HalfPair4 (2 ^ 30 * 3 ^ 1 * 5 ^ 8) :=
  hp235_15_0_4.cone235_mul_three rfl rfl rfl

private theorem hp235_30_8_1 : HalfPair4 (2 ^ 30 * 3 ^ 8 * 5 ^ 1) :=
  hp235_15_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_32_1_6 : HalfPair4 (2 ^ 32 * 3 ^ 1 * 5 ^ 6) :=
  hp235_16_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_32_2_5 : HalfPair4 (2 ^ 32 * 3 ^ 2 * 5 ^ 5) :=
  hp235_16_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_32_3_4 : HalfPair4 (2 ^ 32 * 3 ^ 3 * 5 ^ 4) :=
  hp235_16_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_32_4_3 : HalfPair4 (2 ^ 32 * 3 ^ 4 * 5 ^ 3) :=
  halfPair4_of_check (w := [4, 4, 4, 2, 3, 1, 2, 3, 1, 1, 4, 1, 4, 3, 4, 1, 4, 2, 3, 2, 2, 1, 1, 1, 3, 1, 4, 4, 1, 3, 4, 4]) (v := [1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 2, 1, 3, 1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 1, 1, 3, 1, 4, 2, 3, 2, 2, 1, 4, 3, 1, 3, 1, 2, 1]) rfl

private theorem hp235_32_5_2 : HalfPair4 (2 ^ 32 * 3 ^ 5 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 1, 1, 3, 3, 4, 2, 3, 2, 2, 2, 2, 1, 1, 3, 1, 1, 4, 1, 4, 1, 4, 2, 3, 4, 4, 4, 1, 1, 1, 3, 2, 3, 1]) (v := [1, 2, 1, 1, 3, 1, 2, 1, 2, 1, 1, 1, 3, 1, 4, 1, 4, 1, 1, 3, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 4, 4, 4, 3, 2, 3, 1, 1, 1, 3]) rfl

private theorem hp235_32_6_1 : HalfPair4 (2 ^ 32 * 3 ^ 6 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 4, 3, 1, 2, 4, 2, 3, 2, 3, 2, 3, 1, 1, 1, 3, 1, 4, 1, 4, 4, 4, 3, 1, 2, 2, 3, 1, 4, 1, 1, 3]) (v := [1, 2, 1, 3, 1, 3, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 1, 3, 2, 3, 2, 2, 2, 2, 1, 3, 1, 2, 1, 3, 4, 1, 3, 2, 2, 1, 1, 3, 1]) rfl

private theorem hp235_33_2_4 : HalfPair4 (2 ^ 33 * 3 ^ 2 * 5 ^ 4) :=
  hp235_16_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_33_4_2 : HalfPair4 (2 ^ 33 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 1, 3, 4, 3, 3, 2, 2, 1, 3, 1, 2, 1, 1, 4, 1, 1, 3, 3, 1, 2, 1, 1, 4, 1, 3, 1, 3, 1, 4, 4, 3, 2, 1, 2, 1]) (v := [1, 3, 3, 1, 2, 1, 2, 1, 3, 1, 4, 4, 4, 1, 1, 2, 1, 1, 3, 1, 3, 4, 1, 1, 2, 2, 3, 4, 3, 4, 4, 1, 2, 4]) rfl

private theorem hp235_34_1_4 : HalfPair4 (2 ^ 34 * 3 ^ 1 * 5 ^ 4) :=
  hp235_17_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_34_4_1 : HalfPair4 (2 ^ 34 * 3 ^ 4 * 5 ^ 1) :=
  halfPair4_of_check (w := [4, 1, 3, 4, 2, 2, 2, 3, 2, 3, 1, 1, 1, 4, 3, 3, 3, 1, 2, 1, 4, 3, 1, 3, 1, 1, 3, 4, 4, 2, 2, 1]) (v := [1, 2, 2, 4, 3, 1, 4, 1, 3, 1, 1, 1, 3, 2, 3, 4, 1, 2, 1, 3, 3, 3, 4, 2, 3, 1, 1, 4, 4, 3, 1, 4]) rfl

private theorem hp235_36_1_2 : HalfPair4 (2 ^ 36 * 3 ^ 1 * 5 ^ 2) :=
  halfPair4_of_check (w := [3, 2, 4, 3, 1, 4, 2, 3, 2, 4, 3, 3, 1, 4, 3, 4, 3, 1, 4, 3, 1, 2, 1, 3, 3, 1, 3, 1, 3, 1]) (v := [1, 3, 1, 3, 4, 2, 2, 1, 1, 1, 3, 1, 3, 4, 1, 3, 3, 4, 1, 3, 1, 3, 4, 1, 3, 3, 3, 1, 3, 3, 2, 3]) rfl

private theorem hp235_36_2_1 : HalfPair4 (2 ^ 36 * 3 ^ 2 * 5 ^ 1) :=
  hp235_18_1_0.cone235_mul_five rfl rfl rfl

private theorem hp235_12_4_24 : HalfPair4 (2 ^ 12 * 3 ^ 4 * 5 ^ 24) :=
  hp235_5_2_12.cone235_mul_four rfl rfl rfl

private theorem hp235_12_8_20 : HalfPair4 (2 ^ 12 * 3 ^ 8 * 5 ^ 20) :=
  hp235_5_4_10.cone235_mul_four rfl rfl rfl

private theorem hp235_12_12_16 : HalfPair4 (2 ^ 12 * 3 ^ 12 * 5 ^ 16) :=
  hp235_5_6_8.cone235_mul_four rfl rfl rfl

private theorem hp235_12_16_12 : HalfPair4 (2 ^ 12 * 3 ^ 16 * 5 ^ 12) :=
  hp235_5_8_6.cone235_mul_four rfl rfl rfl

private theorem hp235_12_20_8 : HalfPair4 (2 ^ 12 * 3 ^ 20 * 5 ^ 8) :=
  hp235_5_10_4.cone235_mul_four rfl rfl rfl

private theorem hp235_12_24_4 : HalfPair4 (2 ^ 12 * 3 ^ 24 * 5 ^ 4) :=
  hp235_5_12_2.cone235_mul_four rfl rfl rfl

private theorem hp235_13_1_26 : HalfPair4 (2 ^ 13 * 3 ^ 1 * 5 ^ 26) :=
  hp235_7_0_13.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_2_25 : HalfPair4 (2 ^ 13 * 3 ^ 2 * 5 ^ 25) :=
  hp235_7_1_12.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_3_24 : HalfPair4 (2 ^ 13 * 3 ^ 3 * 5 ^ 24) :=
  hp235_7_1_12.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_8_19 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 19) :=
  hp235_7_4_9.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_9_18 : HalfPair4 (2 ^ 13 * 3 ^ 9 * 5 ^ 18) :=
  hp235_7_4_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_10_17 : HalfPair4 (2 ^ 13 * 3 ^ 10 * 5 ^ 17) :=
  hp235_7_5_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_11_16 : HalfPair4 (2 ^ 13 * 3 ^ 11 * 5 ^ 16) :=
  hp235_7_5_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_16_11 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 11) :=
  hp235_7_8_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_17_10 : HalfPair4 (2 ^ 13 * 3 ^ 17 * 5 ^ 10) :=
  hp235_7_8_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_18_9 : HalfPair4 (2 ^ 13 * 3 ^ 18 * 5 ^ 9) :=
  hp235_7_9_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_19_8 : HalfPair4 (2 ^ 13 * 3 ^ 19 * 5 ^ 8) :=
  hp235_7_9_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_24_3 : HalfPair4 (2 ^ 13 * 3 ^ 24 * 5 ^ 3) :=
  hp235_7_12_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_25_2 : HalfPair4 (2 ^ 13 * 3 ^ 25 * 5 ^ 2) :=
  hp235_7_12_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_13_26_1 : HalfPair4 (2 ^ 13 * 3 ^ 26 * 5 ^ 1) :=
  hp235_7_13_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_14_2_24 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 24) :=
  hp235_6_1_12.cone235_mul_four rfl rfl rfl

private theorem hp235_14_8_18 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 18) :=
  hp235_6_4_9.cone235_mul_four rfl rfl rfl

private theorem hp235_14_10_16 : HalfPair4 (2 ^ 14 * 3 ^ 10 * 5 ^ 16) :=
  hp235_6_5_8.cone235_mul_four rfl rfl rfl

private theorem hp235_14_16_10 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 10) :=
  hp235_6_8_5.cone235_mul_four rfl rfl rfl

private theorem hp235_14_18_8 : HalfPair4 (2 ^ 14 * 3 ^ 18 * 5 ^ 8) :=
  hp235_6_9_4.cone235_mul_four rfl rfl rfl

private theorem hp235_14_24_2 : HalfPair4 (2 ^ 14 * 3 ^ 24 * 5 ^ 2) :=
  hp235_6_12_1.cone235_mul_four rfl rfl rfl

private theorem hp235_15_1_24 : HalfPair4 (2 ^ 15 * 3 ^ 1 * 5 ^ 24) :=
  hp235_8_0_12.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_8_17 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 17) :=
  hp235_8_4_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_9_16 : HalfPair4 (2 ^ 15 * 3 ^ 9 * 5 ^ 16) :=
  hp235_8_4_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_16_9 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 9) :=
  hp235_8_8_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_15_17_8 : HalfPair4 (2 ^ 15 * 3 ^ 17 * 5 ^ 8) :=
  hp235_8_8_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_15_24_1 : HalfPair4 (2 ^ 15 * 3 ^ 24 * 5 ^ 1) :=
  hp235_8_12_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_16_8_16 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 16) :=
  hp235_7_4_8.cone235_mul_four rfl rfl rfl

private theorem hp235_16_16_8 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 8) :=
  hp235_7_8_4.cone235_mul_four rfl rfl rfl

private theorem hp235_17_1_22 : HalfPair4 (2 ^ 17 * 3 ^ 1 * 5 ^ 22) :=
  hp235_9_0_11.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_2_21 : HalfPair4 (2 ^ 17 * 3 ^ 2 * 5 ^ 21) :=
  hp235_9_1_10.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_3_20 : HalfPair4 (2 ^ 17 * 3 ^ 3 * 5 ^ 20) :=
  hp235_9_1_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_4_19 : HalfPair4 (2 ^ 17 * 3 ^ 4 * 5 ^ 19) :=
  hp235_9_2_9.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_5_18 : HalfPair4 (2 ^ 17 * 3 ^ 5 * 5 ^ 18) :=
  hp235_9_2_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_6_17 : HalfPair4 (2 ^ 17 * 3 ^ 6 * 5 ^ 17) :=
  hp235_9_3_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_7_16 : HalfPair4 (2 ^ 17 * 3 ^ 7 * 5 ^ 16) :=
  hp235_9_3_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_16_7 : HalfPair4 (2 ^ 17 * 3 ^ 16 * 5 ^ 7) :=
  hp235_9_8_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_17_6 : HalfPair4 (2 ^ 17 * 3 ^ 17 * 5 ^ 6) :=
  hp235_9_8_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_18_5 : HalfPair4 (2 ^ 17 * 3 ^ 18 * 5 ^ 5) :=
  hp235_9_9_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_19_4 : HalfPair4 (2 ^ 17 * 3 ^ 19 * 5 ^ 4) :=
  hp235_9_9_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_20_3 : HalfPair4 (2 ^ 17 * 3 ^ 20 * 5 ^ 3) :=
  hp235_9_10_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_17_21_2 : HalfPair4 (2 ^ 17 * 3 ^ 21 * 5 ^ 2) :=
  hp235_9_10_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_17_22_1 : HalfPair4 (2 ^ 17 * 3 ^ 22 * 5 ^ 1) :=
  hp235_9_11_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_18_2_20 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 20) :=
  hp235_8_1_10.cone235_mul_four rfl rfl rfl

private theorem hp235_18_4_18 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 18) :=
  hp235_8_2_9.cone235_mul_four rfl rfl rfl

private theorem hp235_18_6_16 : HalfPair4 (2 ^ 18 * 3 ^ 6 * 5 ^ 16) :=
  hp235_8_3_8.cone235_mul_four rfl rfl rfl

private theorem hp235_18_16_6 : HalfPair4 (2 ^ 18 * 3 ^ 16 * 5 ^ 6) :=
  hp235_8_8_3.cone235_mul_four rfl rfl rfl

private theorem hp235_18_18_4 : HalfPair4 (2 ^ 18 * 3 ^ 18 * 5 ^ 4) :=
  hp235_8_9_2.cone235_mul_four rfl rfl rfl

private theorem hp235_18_20_2 : HalfPair4 (2 ^ 18 * 3 ^ 20 * 5 ^ 2) :=
  hp235_8_10_1.cone235_mul_four rfl rfl rfl

private theorem hp235_19_1_20 : HalfPair4 (2 ^ 19 * 3 ^ 1 * 5 ^ 20) :=
  hp235_10_0_10.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_4_17 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 17) :=
  hp235_10_2_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_5_16 : HalfPair4 (2 ^ 19 * 3 ^ 5 * 5 ^ 16) :=
  hp235_10_2_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_16_5 : HalfPair4 (2 ^ 19 * 3 ^ 16 * 5 ^ 5) :=
  hp235_10_8_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_19_17_4 : HalfPair4 (2 ^ 19 * 3 ^ 17 * 5 ^ 4) :=
  hp235_10_8_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_19_20_1 : HalfPair4 (2 ^ 19 * 3 ^ 20 * 5 ^ 1) :=
  hp235_10_10_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_20_4_16 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 16) :=
  hp235_9_2_8.cone235_mul_four rfl rfl rfl

private theorem hp235_20_16_4 : HalfPair4 (2 ^ 20 * 3 ^ 16 * 5 ^ 4) :=
  hp235_9_8_2.cone235_mul_four rfl rfl rfl

private theorem hp235_21_1_18 : HalfPair4 (2 ^ 21 * 3 ^ 1 * 5 ^ 18) :=
  hp235_11_0_9.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_2_17 : HalfPair4 (2 ^ 21 * 3 ^ 2 * 5 ^ 17) :=
  hp235_11_1_8.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_3_16 : HalfPair4 (2 ^ 21 * 3 ^ 3 * 5 ^ 16) :=
  hp235_11_1_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_16_3 : HalfPair4 (2 ^ 21 * 3 ^ 16 * 5 ^ 3) :=
  hp235_11_8_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_21_17_2 : HalfPair4 (2 ^ 21 * 3 ^ 17 * 5 ^ 2) :=
  hp235_11_8_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_21_18_1 : HalfPair4 (2 ^ 21 * 3 ^ 18 * 5 ^ 1) :=
  hp235_11_9_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_22_2_16 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 16) :=
  hp235_10_1_8.cone235_mul_four rfl rfl rfl

private theorem hp235_22_16_2 : HalfPair4 (2 ^ 22 * 3 ^ 16 * 5 ^ 2) :=
  hp235_10_8_1.cone235_mul_four rfl rfl rfl

private theorem hp235_23_1_16 : HalfPair4 (2 ^ 23 * 3 ^ 1 * 5 ^ 16) :=
  hp235_12_0_8.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_23_16_1 : HalfPair4 (2 ^ 23 * 3 ^ 16 * 5 ^ 1) :=
  hp235_12_8_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_1_14 : HalfPair4 (2 ^ 25 * 3 ^ 1 * 5 ^ 14) :=
  hp235_13_0_7.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_2_13 : HalfPair4 (2 ^ 25 * 3 ^ 2 * 5 ^ 13) :=
  hp235_13_1_6.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_3_12 : HalfPair4 (2 ^ 25 * 3 ^ 3 * 5 ^ 12) :=
  hp235_13_1_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_4_11 : HalfPair4 (2 ^ 25 * 3 ^ 4 * 5 ^ 11) :=
  hp235_13_2_5.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_5_10 : HalfPair4 (2 ^ 25 * 3 ^ 5 * 5 ^ 10) :=
  hp235_13_2_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_6_9 : HalfPair4 (2 ^ 25 * 3 ^ 6 * 5 ^ 9) :=
  hp235_13_3_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_7_8 : HalfPair4 (2 ^ 25 * 3 ^ 7 * 5 ^ 8) :=
  hp235_13_3_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_8_7 : HalfPair4 (2 ^ 25 * 3 ^ 8 * 5 ^ 7) :=
  hp235_13_4_3.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_9_6 : HalfPair4 (2 ^ 25 * 3 ^ 9 * 5 ^ 6) :=
  hp235_13_4_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_10_5 : HalfPair4 (2 ^ 25 * 3 ^ 10 * 5 ^ 5) :=
  hp235_13_5_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_11_4 : HalfPair4 (2 ^ 25 * 3 ^ 11 * 5 ^ 4) :=
  hp235_13_5_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_12_3 : HalfPair4 (2 ^ 25 * 3 ^ 12 * 5 ^ 3) :=
  hp235_13_6_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_25_13_2 : HalfPair4 (2 ^ 25 * 3 ^ 13 * 5 ^ 2) :=
  hp235_13_6_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_25_14_1 : HalfPair4 (2 ^ 25 * 3 ^ 14 * 5 ^ 1) :=
  hp235_13_7_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_26_2_12 : HalfPair4 (2 ^ 26 * 3 ^ 2 * 5 ^ 12) :=
  hp235_12_1_6.cone235_mul_four rfl rfl rfl

private theorem hp235_26_4_10 : HalfPair4 (2 ^ 26 * 3 ^ 4 * 5 ^ 10) :=
  hp235_12_2_5.cone235_mul_four rfl rfl rfl

private theorem hp235_26_6_8 : HalfPair4 (2 ^ 26 * 3 ^ 6 * 5 ^ 8) :=
  hp235_12_3_4.cone235_mul_four rfl rfl rfl

private theorem hp235_26_8_6 : HalfPair4 (2 ^ 26 * 3 ^ 8 * 5 ^ 6) :=
  hp235_12_4_3.cone235_mul_four rfl rfl rfl

private theorem hp235_26_10_4 : HalfPair4 (2 ^ 26 * 3 ^ 10 * 5 ^ 4) :=
  hp235_12_5_2.cone235_mul_four rfl rfl rfl

private theorem hp235_26_12_2 : HalfPair4 (2 ^ 26 * 3 ^ 12 * 5 ^ 2) :=
  hp235_12_6_1.cone235_mul_four rfl rfl rfl

private theorem hp235_27_1_12 : HalfPair4 (2 ^ 27 * 3 ^ 1 * 5 ^ 12) :=
  hp235_14_0_6.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_4_9 : HalfPair4 (2 ^ 27 * 3 ^ 4 * 5 ^ 9) :=
  hp235_14_2_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_27_5_8 : HalfPair4 (2 ^ 27 * 3 ^ 5 * 5 ^ 8) :=
  hp235_14_2_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_8_5 : HalfPair4 (2 ^ 27 * 3 ^ 8 * 5 ^ 5) :=
  hp235_14_4_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_27_9_4 : HalfPair4 (2 ^ 27 * 3 ^ 9 * 5 ^ 4) :=
  hp235_14_4_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_27_12_1 : HalfPair4 (2 ^ 27 * 3 ^ 12 * 5 ^ 1) :=
  hp235_14_6_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_28_4_8 : HalfPair4 (2 ^ 28 * 3 ^ 4 * 5 ^ 8) :=
  hp235_13_2_4.cone235_mul_four rfl rfl rfl

private theorem hp235_28_8_4 : HalfPair4 (2 ^ 28 * 3 ^ 8 * 5 ^ 4) :=
  hp235_13_4_2.cone235_mul_four rfl rfl rfl

private theorem hp235_29_1_10 : HalfPair4 (2 ^ 29 * 3 ^ 1 * 5 ^ 10) :=
  hp235_15_0_5.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_29_2_9 : HalfPair4 (2 ^ 29 * 3 ^ 2 * 5 ^ 9) :=
  hp235_15_1_4.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_29_3_8 : HalfPair4 (2 ^ 29 * 3 ^ 3 * 5 ^ 8) :=
  hp235_15_1_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_29_8_3 : HalfPair4 (2 ^ 29 * 3 ^ 8 * 5 ^ 3) :=
  hp235_15_4_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_29_9_2 : HalfPair4 (2 ^ 29 * 3 ^ 9 * 5 ^ 2) :=
  hp235_15_4_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_29_10_1 : HalfPair4 (2 ^ 29 * 3 ^ 10 * 5 ^ 1) :=
  hp235_15_5_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_30_2_8 : HalfPair4 (2 ^ 30 * 3 ^ 2 * 5 ^ 8) :=
  hp235_14_1_4.cone235_mul_four rfl rfl rfl

private theorem hp235_30_8_2 : HalfPair4 (2 ^ 30 * 3 ^ 8 * 5 ^ 2) :=
  hp235_14_4_1.cone235_mul_four rfl rfl rfl

private theorem hp235_31_1_8 : HalfPair4 (2 ^ 31 * 3 ^ 1 * 5 ^ 8) :=
  hp235_16_0_4.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_31_8_1 : HalfPair4 (2 ^ 31 * 3 ^ 8 * 5 ^ 1) :=
  hp235_16_4_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_33_1_6 : HalfPair4 (2 ^ 33 * 3 ^ 1 * 5 ^ 6) :=
  hp235_17_0_3.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_33_2_5 : HalfPair4 (2 ^ 33 * 3 ^ 2 * 5 ^ 5) :=
  hp235_17_1_2.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_33_3_4 : HalfPair4 (2 ^ 33 * 3 ^ 3 * 5 ^ 4) :=
  hp235_17_1_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_33_4_3 : HalfPair4 (2 ^ 33 * 3 ^ 4 * 5 ^ 3) :=
  hp235_17_2_1.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_33_5_2 : HalfPair4 (2 ^ 33 * 3 ^ 5 * 5 ^ 2) :=
  hp235_17_2_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_33_6_1 : HalfPair4 (2 ^ 33 * 3 ^ 6 * 5 ^ 1) :=
  hp235_17_3_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_34_2_4 : HalfPair4 (2 ^ 34 * 3 ^ 2 * 5 ^ 4) :=
  hp235_16_1_2.cone235_mul_four rfl rfl rfl

private theorem hp235_34_4_2 : HalfPair4 (2 ^ 34 * 3 ^ 4 * 5 ^ 2) :=
  halfPair4_of_check (w := [4, 2, 4, 3, 1, 4, 3, 2, 1, 3, 1, 1, 2, 1, 3, 4, 3, 1, 3, 2, 3, 1, 2, 4, 1, 1, 2, 2, 2, 1, 1, 3, 1, 2, 3, 1]) (v := [1, 2, 1, 1, 1, 2, 1, 3, 3, 4, 1, 2, 3, 1, 1, 4, 3, 1, 2, 1, 3, 3, 1, 1, 1, 3, 2, 1, 2, 1, 1, 4, 1, 4, 1, 1, 3, 2, 1, 3]) rfl

private theorem hp235_35_1_4 : HalfPair4 (2 ^ 35 * 3 ^ 1 * 5 ^ 4) :=
  hp235_18_0_2.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_35_4_1 : HalfPair4 (2 ^ 35 * 3 ^ 4 * 5 ^ 1) :=
  hp235_18_2_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_37_1_2 : HalfPair4 (2 ^ 37 * 3 ^ 1 * 5 ^ 2) :=
  hp235_19_0_1.cone235_mul_half_three (by decide) rfl rfl rfl

private theorem hp235_37_2_1 : HalfPair4 (2 ^ 37 * 3 ^ 2 * 5 ^ 1) :=
  hp235_19_1_0.cone235_mul_half_five (by decide) rfl rfl rfl

private theorem hp235_13_4_24 : HalfPair4 (2 ^ 13 * 3 ^ 4 * 5 ^ 24) :=
  hp235_6_2_12.cone235_mul_two rfl rfl rfl

private theorem hp235_13_8_20 : HalfPair4 (2 ^ 13 * 3 ^ 8 * 5 ^ 20) :=
  hp235_6_4_10.cone235_mul_two rfl rfl rfl

private theorem hp235_13_12_16 : HalfPair4 (2 ^ 13 * 3 ^ 12 * 5 ^ 16) :=
  hp235_6_6_8.cone235_mul_two rfl rfl rfl

private theorem hp235_13_16_12 : HalfPair4 (2 ^ 13 * 3 ^ 16 * 5 ^ 12) :=
  hp235_6_8_6.cone235_mul_two rfl rfl rfl

private theorem hp235_13_20_8 : HalfPair4 (2 ^ 13 * 3 ^ 20 * 5 ^ 8) :=
  hp235_6_10_4.cone235_mul_two rfl rfl rfl

private theorem hp235_13_24_4 : HalfPair4 (2 ^ 13 * 3 ^ 24 * 5 ^ 4) :=
  hp235_6_12_2.cone235_mul_two rfl rfl rfl

private theorem hp235_14_1_26 : HalfPair4 (2 ^ 14 * 3 ^ 1 * 5 ^ 26) :=
  hp235_7_0_13.cone235_mul_three rfl rfl rfl

private theorem hp235_14_2_25 : HalfPair4 (2 ^ 14 * 3 ^ 2 * 5 ^ 25) :=
  hp235_7_1_12.cone235_mul_five rfl rfl rfl

private theorem hp235_14_3_24 : HalfPair4 (2 ^ 14 * 3 ^ 3 * 5 ^ 24) :=
  hp235_7_1_12.cone235_mul_three rfl rfl rfl

private theorem hp235_14_8_19 : HalfPair4 (2 ^ 14 * 3 ^ 8 * 5 ^ 19) :=
  hp235_7_4_9.cone235_mul_five rfl rfl rfl

private theorem hp235_14_9_18 : HalfPair4 (2 ^ 14 * 3 ^ 9 * 5 ^ 18) :=
  hp235_7_4_9.cone235_mul_three rfl rfl rfl

private theorem hp235_14_10_17 : HalfPair4 (2 ^ 14 * 3 ^ 10 * 5 ^ 17) :=
  hp235_7_5_8.cone235_mul_five rfl rfl rfl

private theorem hp235_14_11_16 : HalfPair4 (2 ^ 14 * 3 ^ 11 * 5 ^ 16) :=
  hp235_7_5_8.cone235_mul_three rfl rfl rfl

private theorem hp235_14_16_11 : HalfPair4 (2 ^ 14 * 3 ^ 16 * 5 ^ 11) :=
  hp235_7_8_5.cone235_mul_five rfl rfl rfl

private theorem hp235_14_17_10 : HalfPair4 (2 ^ 14 * 3 ^ 17 * 5 ^ 10) :=
  hp235_7_8_5.cone235_mul_three rfl rfl rfl

private theorem hp235_14_18_9 : HalfPair4 (2 ^ 14 * 3 ^ 18 * 5 ^ 9) :=
  hp235_7_9_4.cone235_mul_five rfl rfl rfl

private theorem hp235_14_19_8 : HalfPair4 (2 ^ 14 * 3 ^ 19 * 5 ^ 8) :=
  hp235_7_9_4.cone235_mul_three rfl rfl rfl

private theorem hp235_14_24_3 : HalfPair4 (2 ^ 14 * 3 ^ 24 * 5 ^ 3) :=
  hp235_7_12_1.cone235_mul_five rfl rfl rfl

private theorem hp235_14_25_2 : HalfPair4 (2 ^ 14 * 3 ^ 25 * 5 ^ 2) :=
  hp235_7_12_1.cone235_mul_three rfl rfl rfl

private theorem hp235_14_26_1 : HalfPair4 (2 ^ 14 * 3 ^ 26 * 5 ^ 1) :=
  hp235_7_13_0.cone235_mul_five rfl rfl rfl

private theorem hp235_15_2_24 : HalfPair4 (2 ^ 15 * 3 ^ 2 * 5 ^ 24) :=
  hp235_7_1_12.cone235_mul_two rfl rfl rfl

private theorem hp235_15_8_18 : HalfPair4 (2 ^ 15 * 3 ^ 8 * 5 ^ 18) :=
  hp235_7_4_9.cone235_mul_two rfl rfl rfl

private theorem hp235_15_10_16 : HalfPair4 (2 ^ 15 * 3 ^ 10 * 5 ^ 16) :=
  hp235_7_5_8.cone235_mul_two rfl rfl rfl

private theorem hp235_15_16_10 : HalfPair4 (2 ^ 15 * 3 ^ 16 * 5 ^ 10) :=
  hp235_7_8_5.cone235_mul_two rfl rfl rfl

private theorem hp235_15_18_8 : HalfPair4 (2 ^ 15 * 3 ^ 18 * 5 ^ 8) :=
  hp235_7_9_4.cone235_mul_two rfl rfl rfl

private theorem hp235_15_24_2 : HalfPair4 (2 ^ 15 * 3 ^ 24 * 5 ^ 2) :=
  hp235_7_12_1.cone235_mul_two rfl rfl rfl

private theorem hp235_16_1_24 : HalfPair4 (2 ^ 16 * 3 ^ 1 * 5 ^ 24) :=
  hp235_8_0_12.cone235_mul_three rfl rfl rfl

private theorem hp235_16_8_17 : HalfPair4 (2 ^ 16 * 3 ^ 8 * 5 ^ 17) :=
  hp235_8_4_8.cone235_mul_five rfl rfl rfl

private theorem hp235_16_9_16 : HalfPair4 (2 ^ 16 * 3 ^ 9 * 5 ^ 16) :=
  hp235_8_4_8.cone235_mul_three rfl rfl rfl

private theorem hp235_16_16_9 : HalfPair4 (2 ^ 16 * 3 ^ 16 * 5 ^ 9) :=
  hp235_8_8_4.cone235_mul_five rfl rfl rfl

private theorem hp235_16_17_8 : HalfPair4 (2 ^ 16 * 3 ^ 17 * 5 ^ 8) :=
  hp235_8_8_4.cone235_mul_three rfl rfl rfl

private theorem hp235_16_24_1 : HalfPair4 (2 ^ 16 * 3 ^ 24 * 5 ^ 1) :=
  hp235_8_12_0.cone235_mul_five rfl rfl rfl

private theorem hp235_17_8_16 : HalfPair4 (2 ^ 17 * 3 ^ 8 * 5 ^ 16) :=
  hp235_8_4_8.cone235_mul_two rfl rfl rfl

private theorem hp235_17_16_8 : HalfPair4 (2 ^ 17 * 3 ^ 16 * 5 ^ 8) :=
  hp235_8_8_4.cone235_mul_two rfl rfl rfl

private theorem hp235_18_1_22 : HalfPair4 (2 ^ 18 * 3 ^ 1 * 5 ^ 22) :=
  hp235_9_0_11.cone235_mul_three rfl rfl rfl

private theorem hp235_18_2_21 : HalfPair4 (2 ^ 18 * 3 ^ 2 * 5 ^ 21) :=
  hp235_9_1_10.cone235_mul_five rfl rfl rfl

private theorem hp235_18_3_20 : HalfPair4 (2 ^ 18 * 3 ^ 3 * 5 ^ 20) :=
  hp235_9_1_10.cone235_mul_three rfl rfl rfl

private theorem hp235_18_4_19 : HalfPair4 (2 ^ 18 * 3 ^ 4 * 5 ^ 19) :=
  hp235_9_2_9.cone235_mul_five rfl rfl rfl

private theorem hp235_18_5_18 : HalfPair4 (2 ^ 18 * 3 ^ 5 * 5 ^ 18) :=
  hp235_9_2_9.cone235_mul_three rfl rfl rfl

private theorem hp235_18_6_17 : HalfPair4 (2 ^ 18 * 3 ^ 6 * 5 ^ 17) :=
  hp235_9_3_8.cone235_mul_five rfl rfl rfl

private theorem hp235_18_7_16 : HalfPair4 (2 ^ 18 * 3 ^ 7 * 5 ^ 16) :=
  hp235_9_3_8.cone235_mul_three rfl rfl rfl

private theorem hp235_18_16_7 : HalfPair4 (2 ^ 18 * 3 ^ 16 * 5 ^ 7) :=
  hp235_9_8_3.cone235_mul_five rfl rfl rfl

private theorem hp235_18_17_6 : HalfPair4 (2 ^ 18 * 3 ^ 17 * 5 ^ 6) :=
  hp235_9_8_3.cone235_mul_three rfl rfl rfl

private theorem hp235_18_18_5 : HalfPair4 (2 ^ 18 * 3 ^ 18 * 5 ^ 5) :=
  hp235_9_9_2.cone235_mul_five rfl rfl rfl

private theorem hp235_18_19_4 : HalfPair4 (2 ^ 18 * 3 ^ 19 * 5 ^ 4) :=
  hp235_9_9_2.cone235_mul_three rfl rfl rfl

private theorem hp235_18_20_3 : HalfPair4 (2 ^ 18 * 3 ^ 20 * 5 ^ 3) :=
  hp235_9_10_1.cone235_mul_five rfl rfl rfl

private theorem hp235_18_21_2 : HalfPair4 (2 ^ 18 * 3 ^ 21 * 5 ^ 2) :=
  hp235_9_10_1.cone235_mul_three rfl rfl rfl

private theorem hp235_18_22_1 : HalfPair4 (2 ^ 18 * 3 ^ 22 * 5 ^ 1) :=
  hp235_9_11_0.cone235_mul_five rfl rfl rfl

private theorem hp235_19_2_20 : HalfPair4 (2 ^ 19 * 3 ^ 2 * 5 ^ 20) :=
  hp235_9_1_10.cone235_mul_two rfl rfl rfl

private theorem hp235_19_4_18 : HalfPair4 (2 ^ 19 * 3 ^ 4 * 5 ^ 18) :=
  hp235_9_2_9.cone235_mul_two rfl rfl rfl

private theorem hp235_19_6_16 : HalfPair4 (2 ^ 19 * 3 ^ 6 * 5 ^ 16) :=
  hp235_9_3_8.cone235_mul_two rfl rfl rfl

private theorem hp235_19_16_6 : HalfPair4 (2 ^ 19 * 3 ^ 16 * 5 ^ 6) :=
  hp235_9_8_3.cone235_mul_two rfl rfl rfl

private theorem hp235_19_18_4 : HalfPair4 (2 ^ 19 * 3 ^ 18 * 5 ^ 4) :=
  hp235_9_9_2.cone235_mul_two rfl rfl rfl

private theorem hp235_19_20_2 : HalfPair4 (2 ^ 19 * 3 ^ 20 * 5 ^ 2) :=
  hp235_9_10_1.cone235_mul_two rfl rfl rfl

private theorem hp235_20_1_20 : HalfPair4 (2 ^ 20 * 3 ^ 1 * 5 ^ 20) :=
  hp235_10_0_10.cone235_mul_three rfl rfl rfl

private theorem hp235_20_4_17 : HalfPair4 (2 ^ 20 * 3 ^ 4 * 5 ^ 17) :=
  hp235_10_2_8.cone235_mul_five rfl rfl rfl

private theorem hp235_20_5_16 : HalfPair4 (2 ^ 20 * 3 ^ 5 * 5 ^ 16) :=
  hp235_10_2_8.cone235_mul_three rfl rfl rfl

private theorem hp235_20_16_5 : HalfPair4 (2 ^ 20 * 3 ^ 16 * 5 ^ 5) :=
  hp235_10_8_2.cone235_mul_five rfl rfl rfl

private theorem hp235_20_17_4 : HalfPair4 (2 ^ 20 * 3 ^ 17 * 5 ^ 4) :=
  hp235_10_8_2.cone235_mul_three rfl rfl rfl

private theorem hp235_20_20_1 : HalfPair4 (2 ^ 20 * 3 ^ 20 * 5 ^ 1) :=
  hp235_10_10_0.cone235_mul_five rfl rfl rfl

private theorem hp235_21_4_16 : HalfPair4 (2 ^ 21 * 3 ^ 4 * 5 ^ 16) :=
  hp235_10_2_8.cone235_mul_two rfl rfl rfl

private theorem hp235_21_16_4 : HalfPair4 (2 ^ 21 * 3 ^ 16 * 5 ^ 4) :=
  hp235_10_8_2.cone235_mul_two rfl rfl rfl

private theorem hp235_22_1_18 : HalfPair4 (2 ^ 22 * 3 ^ 1 * 5 ^ 18) :=
  hp235_11_0_9.cone235_mul_three rfl rfl rfl

private theorem hp235_22_2_17 : HalfPair4 (2 ^ 22 * 3 ^ 2 * 5 ^ 17) :=
  hp235_11_1_8.cone235_mul_five rfl rfl rfl

private theorem hp235_22_3_16 : HalfPair4 (2 ^ 22 * 3 ^ 3 * 5 ^ 16) :=
  hp235_11_1_8.cone235_mul_three rfl rfl rfl

private theorem hp235_22_16_3 : HalfPair4 (2 ^ 22 * 3 ^ 16 * 5 ^ 3) :=
  hp235_11_8_1.cone235_mul_five rfl rfl rfl

private theorem hp235_22_17_2 : HalfPair4 (2 ^ 22 * 3 ^ 17 * 5 ^ 2) :=
  hp235_11_8_1.cone235_mul_three rfl rfl rfl

private theorem hp235_22_18_1 : HalfPair4 (2 ^ 22 * 3 ^ 18 * 5 ^ 1) :=
  hp235_11_9_0.cone235_mul_five rfl rfl rfl

private theorem hp235_23_2_16 : HalfPair4 (2 ^ 23 * 3 ^ 2 * 5 ^ 16) :=
  hp235_11_1_8.cone235_mul_two rfl rfl rfl

private theorem hp235_23_16_2 : HalfPair4 (2 ^ 23 * 3 ^ 16 * 5 ^ 2) :=
  hp235_11_8_1.cone235_mul_two rfl rfl rfl

private theorem hp235_24_1_16 : HalfPair4 (2 ^ 24 * 3 ^ 1 * 5 ^ 16) :=
  hp235_12_0_8.cone235_mul_three rfl rfl rfl

private theorem hp235_24_16_1 : HalfPair4 (2 ^ 24 * 3 ^ 16 * 5 ^ 1) :=
  hp235_12_8_0.cone235_mul_five rfl rfl rfl

private theorem hp235_26_1_14 : HalfPair4 (2 ^ 26 * 3 ^ 1 * 5 ^ 14) :=
  hp235_13_0_7.cone235_mul_three rfl rfl rfl

private theorem hp235_26_2_13 : HalfPair4 (2 ^ 26 * 3 ^ 2 * 5 ^ 13) :=
  hp235_13_1_6.cone235_mul_five rfl rfl rfl

private theorem hp235_26_3_12 : HalfPair4 (2 ^ 26 * 3 ^ 3 * 5 ^ 12) :=
  hp235_13_1_6.cone235_mul_three rfl rfl rfl

private theorem hp235_26_4_11 : HalfPair4 (2 ^ 26 * 3 ^ 4 * 5 ^ 11) :=
  hp235_13_2_5.cone235_mul_five rfl rfl rfl

private theorem hp235_26_5_10 : HalfPair4 (2 ^ 26 * 3 ^ 5 * 5 ^ 10) :=
  hp235_13_2_5.cone235_mul_three rfl rfl rfl

private theorem hp235_26_6_9 : HalfPair4 (2 ^ 26 * 3 ^ 6 * 5 ^ 9) :=
  hp235_13_3_4.cone235_mul_five rfl rfl rfl

private theorem hp235_26_7_8 : HalfPair4 (2 ^ 26 * 3 ^ 7 * 5 ^ 8) :=
  hp235_13_3_4.cone235_mul_three rfl rfl rfl

private theorem hp235_26_8_7 : HalfPair4 (2 ^ 26 * 3 ^ 8 * 5 ^ 7) :=
  hp235_13_4_3.cone235_mul_five rfl rfl rfl

private theorem hp235_26_9_6 : HalfPair4 (2 ^ 26 * 3 ^ 9 * 5 ^ 6) :=
  hp235_13_4_3.cone235_mul_three rfl rfl rfl

private theorem hp235_26_10_5 : HalfPair4 (2 ^ 26 * 3 ^ 10 * 5 ^ 5) :=
  hp235_13_5_2.cone235_mul_five rfl rfl rfl

private theorem hp235_26_11_4 : HalfPair4 (2 ^ 26 * 3 ^ 11 * 5 ^ 4) :=
  hp235_13_5_2.cone235_mul_three rfl rfl rfl

private theorem hp235_26_12_3 : HalfPair4 (2 ^ 26 * 3 ^ 12 * 5 ^ 3) :=
  hp235_13_6_1.cone235_mul_five rfl rfl rfl

private theorem hp235_26_13_2 : HalfPair4 (2 ^ 26 * 3 ^ 13 * 5 ^ 2) :=
  hp235_13_6_1.cone235_mul_three rfl rfl rfl

private theorem hp235_26_14_1 : HalfPair4 (2 ^ 26 * 3 ^ 14 * 5 ^ 1) :=
  hp235_13_7_0.cone235_mul_five rfl rfl rfl

private theorem hp235_27_2_12 : HalfPair4 (2 ^ 27 * 3 ^ 2 * 5 ^ 12) :=
  hp235_13_1_6.cone235_mul_two rfl rfl rfl

private theorem hp235_27_4_10 : HalfPair4 (2 ^ 27 * 3 ^ 4 * 5 ^ 10) :=
  hp235_13_2_5.cone235_mul_two rfl rfl rfl

private theorem hp235_27_6_8 : HalfPair4 (2 ^ 27 * 3 ^ 6 * 5 ^ 8) :=
  hp235_13_3_4.cone235_mul_two rfl rfl rfl

private theorem hp235_27_8_6 : HalfPair4 (2 ^ 27 * 3 ^ 8 * 5 ^ 6) :=
  hp235_13_4_3.cone235_mul_two rfl rfl rfl

private theorem hp235_27_10_4 : HalfPair4 (2 ^ 27 * 3 ^ 10 * 5 ^ 4) :=
  hp235_13_5_2.cone235_mul_two rfl rfl rfl

private theorem hp235_27_12_2 : HalfPair4 (2 ^ 27 * 3 ^ 12 * 5 ^ 2) :=
  hp235_13_6_1.cone235_mul_two rfl rfl rfl

private theorem hp235_28_1_12 : HalfPair4 (2 ^ 28 * 3 ^ 1 * 5 ^ 12) :=
  hp235_14_0_6.cone235_mul_three rfl rfl rfl

private theorem hp235_28_4_9 : HalfPair4 (2 ^ 28 * 3 ^ 4 * 5 ^ 9) :=
  hp235_14_2_4.cone235_mul_five rfl rfl rfl

private theorem hp235_28_5_8 : HalfPair4 (2 ^ 28 * 3 ^ 5 * 5 ^ 8) :=
  hp235_14_2_4.cone235_mul_three rfl rfl rfl

private theorem hp235_28_8_5 : HalfPair4 (2 ^ 28 * 3 ^ 8 * 5 ^ 5) :=
  hp235_14_4_2.cone235_mul_five rfl rfl rfl

private theorem hp235_28_9_4 : HalfPair4 (2 ^ 28 * 3 ^ 9 * 5 ^ 4) :=
  hp235_14_4_2.cone235_mul_three rfl rfl rfl

private theorem hp235_28_12_1 : HalfPair4 (2 ^ 28 * 3 ^ 12 * 5 ^ 1) :=
  hp235_14_6_0.cone235_mul_five rfl rfl rfl

private theorem hp235_29_4_8 : HalfPair4 (2 ^ 29 * 3 ^ 4 * 5 ^ 8) :=
  hp235_14_2_4.cone235_mul_two rfl rfl rfl

private theorem hp235_29_8_4 : HalfPair4 (2 ^ 29 * 3 ^ 8 * 5 ^ 4) :=
  hp235_14_4_2.cone235_mul_two rfl rfl rfl

private theorem hp235_30_1_10 : HalfPair4 (2 ^ 30 * 3 ^ 1 * 5 ^ 10) :=
  hp235_15_0_5.cone235_mul_three rfl rfl rfl

private theorem hp235_30_2_9 : HalfPair4 (2 ^ 30 * 3 ^ 2 * 5 ^ 9) :=
  hp235_15_1_4.cone235_mul_five rfl rfl rfl

private theorem hp235_30_3_8 : HalfPair4 (2 ^ 30 * 3 ^ 3 * 5 ^ 8) :=
  hp235_15_1_4.cone235_mul_three rfl rfl rfl

private theorem hp235_30_8_3 : HalfPair4 (2 ^ 30 * 3 ^ 8 * 5 ^ 3) :=
  hp235_15_4_1.cone235_mul_five rfl rfl rfl

private theorem hp235_30_9_2 : HalfPair4 (2 ^ 30 * 3 ^ 9 * 5 ^ 2) :=
  hp235_15_4_1.cone235_mul_three rfl rfl rfl

private theorem hp235_30_10_1 : HalfPair4 (2 ^ 30 * 3 ^ 10 * 5 ^ 1) :=
  hp235_15_5_0.cone235_mul_five rfl rfl rfl

private theorem hp235_31_2_8 : HalfPair4 (2 ^ 31 * 3 ^ 2 * 5 ^ 8) :=
  hp235_15_1_4.cone235_mul_two rfl rfl rfl

private theorem hp235_31_8_2 : HalfPair4 (2 ^ 31 * 3 ^ 8 * 5 ^ 2) :=
  hp235_15_4_1.cone235_mul_two rfl rfl rfl

private theorem hp235_32_1_8 : HalfPair4 (2 ^ 32 * 3 ^ 1 * 5 ^ 8) :=
  hp235_16_0_4.cone235_mul_three rfl rfl rfl

private theorem hp235_32_8_1 : HalfPair4 (2 ^ 32 * 3 ^ 8 * 5 ^ 1) :=
  hp235_16_4_0.cone235_mul_five rfl rfl rfl

private theorem hp235_34_1_6 : HalfPair4 (2 ^ 34 * 3 ^ 1 * 5 ^ 6) :=
  hp235_17_0_3.cone235_mul_three rfl rfl rfl

private theorem hp235_34_2_5 : HalfPair4 (2 ^ 34 * 3 ^ 2 * 5 ^ 5) :=
  hp235_17_1_2.cone235_mul_five rfl rfl rfl

private theorem hp235_34_3_4 : HalfPair4 (2 ^ 34 * 3 ^ 3 * 5 ^ 4) :=
  hp235_17_1_2.cone235_mul_three rfl rfl rfl

private theorem hp235_34_4_3 : HalfPair4 (2 ^ 34 * 3 ^ 4 * 5 ^ 3) :=
  hp235_17_2_1.cone235_mul_five rfl rfl rfl

private theorem hp235_34_5_2 : HalfPair4 (2 ^ 34 * 3 ^ 5 * 5 ^ 2) :=
  hp235_17_2_1.cone235_mul_three rfl rfl rfl

private theorem hp235_34_6_1 : HalfPair4 (2 ^ 34 * 3 ^ 6 * 5 ^ 1) :=
  hp235_17_3_0.cone235_mul_five rfl rfl rfl

private theorem hp235_35_2_4 : HalfPair4 (2 ^ 35 * 3 ^ 2 * 5 ^ 4) :=
  hp235_17_1_2.cone235_mul_two rfl rfl rfl

private theorem hp235_35_4_2 : HalfPair4 (2 ^ 35 * 3 ^ 4 * 5 ^ 2) :=
  hp235_17_2_1.cone235_mul_two rfl rfl rfl

private theorem hp235_36_1_4 : HalfPair4 (2 ^ 36 * 3 ^ 1 * 5 ^ 4) :=
  hp235_18_0_2.cone235_mul_three rfl rfl rfl

private theorem hp235_36_4_1 : HalfPair4 (2 ^ 36 * 3 ^ 4 * 5 ^ 1) :=
  hp235_18_2_0.cone235_mul_five rfl rfl rfl

private theorem hp235_38_1_2 : HalfPair4 (2 ^ 38 * 3 ^ 1 * 5 ^ 2) :=
  hp235_19_0_1.cone235_mul_three rfl rfl rfl

private theorem hp235_38_2_1 : HalfPair4 (2 ^ 38 * 3 ^ 2 * 5 ^ 1) :=
  hp235_19_1_0.cone235_mul_five rfl rfl rfl

/-! ### Section 2. Finite Dyadic Shell `20 ≤ a + b + c < 42` and Infinite Closure -/

private theorem sh235_s20_a6 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 6 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_6_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_6_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_6_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_6_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_6_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_6_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s20_a7 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 7 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_7_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_4_9
  · exact hp235_7_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_8_5
  · exact hp235_7_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_12_1

private theorem sh235_s20_a8 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s20_a9 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_9_1_10
  · exact hp235_9_2_9
  · exact hp235_9_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_8_3
  · exact hp235_9_9_2
  · exact hp235_9_10_1

private theorem sh235_s20_a10 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_10_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s20_a11 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_11_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_1

private theorem sh235_s20_a12 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s20_a13 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_13_1_6
  · exact hp235_13_2_5
  · exact hp235_13_3_4
  · exact hp235_13_4_3
  · exact hp235_13_5_2
  · exact hp235_13_6_1

private theorem sh235_s20_a14 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_14_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_14_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s20_a15 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_15_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_4_1

private theorem sh235_s20_a16 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s20_a17 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_17_1_2
  · exact hp235_17_2_1

private theorem sh235_s20_a18 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s20 {a b c : ℕ} (hs : a + b + c = 20) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 18 := by omega
  interval_cases a
  · exact sh235_s20_a6 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a7 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s20_a18 (by omega) hb1 hc1 hdisj

private theorem sh235_s21_a6 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 6 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_6_1_14
  · exact hp235_6_2_13
  · exact hp235_6_3_12
  · exact hp235_6_4_11
  · exact hp235_6_5_10
  · exact hp235_6_6_9
  · exact hp235_6_7_8
  · exact hp235_6_8_7
  · exact hp235_6_9_6
  · exact hp235_6_10_5
  · exact hp235_6_11_4
  · exact hp235_6_12_3
  · exact hp235_6_13_2
  · exact hp235_6_14_1

private theorem sh235_s21_a7 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 7 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_7_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_7_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_7_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_7_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_7_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_7_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s21_a8 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_8_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_4_9
  · exact hp235_8_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_8_5
  · exact hp235_8_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_12_1

private theorem sh235_s21_a9 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s21_a10 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_10_1_10
  · exact hp235_10_2_9
  · exact hp235_10_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_8_3
  · exact hp235_10_9_2
  · exact hp235_10_10_1

private theorem sh235_s21_a11 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_11_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s21_a12 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_12_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_1

private theorem sh235_s21_a13 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s21_a14 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_14_1_6
  · exact hp235_14_2_5
  · exact hp235_14_3_4
  · exact hp235_14_4_3
  · exact hp235_14_5_2
  · exact hp235_14_6_1

private theorem sh235_s21_a15 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_15_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_15_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s21_a16 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_16_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_4_1

private theorem sh235_s21_a17 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s21_a18 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_18_1_2
  · exact hp235_18_2_1

private theorem sh235_s21_a19 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s21 {a b c : ℕ} (hs : a + b + c = 21) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 19 := by omega
  interval_cases a
  · exact sh235_s21_a6 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a7 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s21_a19 (by omega) hb1 hc1 hdisj

private theorem sh235_s22_a6 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 6 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s22_a7 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 7 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_7_1_14
  · exact hp235_7_2_13
  · exact hp235_7_3_12
  · exact hp235_7_4_11
  · exact hp235_7_5_10
  · exact hp235_7_6_9
  · exact hp235_7_7_8
  · exact hp235_7_8_7
  · exact hp235_7_9_6
  · exact hp235_7_10_5
  · exact hp235_7_11_4
  · exact hp235_7_12_3
  · exact hp235_7_13_2
  · exact hp235_7_14_1

private theorem sh235_s22_a8 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_8_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_8_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_8_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_8_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_8_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_8_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s22_a9 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_9_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_4_9
  · exact hp235_9_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_8_5
  · exact hp235_9_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_12_1

private theorem sh235_s22_a10 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s22_a11 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_11_1_10
  · exact hp235_11_2_9
  · exact hp235_11_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_3
  · exact hp235_11_9_2
  · exact hp235_11_10_1

private theorem sh235_s22_a12 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_12_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s22_a13 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_13_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_1

private theorem sh235_s22_a14 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s22_a15 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_15_1_6
  · exact hp235_15_2_5
  · exact hp235_15_3_4
  · exact hp235_15_4_3
  · exact hp235_15_5_2
  · exact hp235_15_6_1

private theorem sh235_s22_a16 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_16_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_16_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s22_a17 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_17_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_4_1

private theorem sh235_s22_a18 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s22_a19 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_19_1_2
  · exact hp235_19_2_1

private theorem sh235_s22_a20 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s22 {a b c : ℕ} (hs : a + b + c = 22) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 6 ≤ a := by omega
  have hhi : a ≤ 20 := by omega
  interval_cases a
  · exact sh235_s22_a6 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a7 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s22_a20 (by omega) hb1 hc1 hdisj

private theorem sh235_s23_a7 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 7 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s23_a8 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_8_1_14
  · exact hp235_8_2_13
  · exact hp235_8_3_12
  · exact hp235_8_4_11
  · exact hp235_8_5_10
  · exact hp235_8_6_9
  · exact hp235_8_7_8
  · exact hp235_8_8_7
  · exact hp235_8_9_6
  · exact hp235_8_10_5
  · exact hp235_8_11_4
  · exact hp235_8_12_3
  · exact hp235_8_13_2
  · exact hp235_8_14_1

private theorem sh235_s23_a9 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_9_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_9_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_9_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_9_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_9_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_9_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s23_a10 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_10_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_4_9
  · exact hp235_10_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_8_5
  · exact hp235_10_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_12_1

private theorem sh235_s23_a11 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s23_a12 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_12_1_10
  · exact hp235_12_2_9
  · exact hp235_12_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_3
  · exact hp235_12_9_2
  · exact hp235_12_10_1

private theorem sh235_s23_a13 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_13_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s23_a14 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_14_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_1

private theorem sh235_s23_a15 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s23_a16 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_16_1_6
  · exact hp235_16_2_5
  · exact hp235_16_3_4
  · exact hp235_16_4_3
  · exact hp235_16_5_2
  · exact hp235_16_6_1

private theorem sh235_s23_a17 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_17_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_17_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s23_a18 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_18_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_4_1

private theorem sh235_s23_a19 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s23_a20 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_20_1_2
  · exact hp235_20_2_1

private theorem sh235_s23_a21 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s23 {a b c : ℕ} (hs : a + b + c = 23) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 21 := by omega
  interval_cases a
  · exact sh235_s23_a7 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s23_a21 (by omega) hb1 hc1 hdisj

private theorem sh235_s24_a7 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 7 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_7_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_16_1

private theorem sh235_s24_a8 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s24_a9 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_9_1_14
  · exact hp235_9_2_13
  · exact hp235_9_3_12
  · exact hp235_9_4_11
  · exact hp235_9_5_10
  · exact hp235_9_6_9
  · exact hp235_9_7_8
  · exact hp235_9_8_7
  · exact hp235_9_9_6
  · exact hp235_9_10_5
  · exact hp235_9_11_4
  · exact hp235_9_12_3
  · exact hp235_9_13_2
  · exact hp235_9_14_1

private theorem sh235_s24_a10 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_10_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_10_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_10_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_10_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_10_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_10_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s24_a11 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_11_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_4_9
  · exact hp235_11_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_5
  · exact hp235_11_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_12_1

private theorem sh235_s24_a12 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s24_a13 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_13_1_10
  · exact hp235_13_2_9
  · exact hp235_13_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_3
  · exact hp235_13_9_2
  · exact hp235_13_10_1

private theorem sh235_s24_a14 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_14_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s24_a15 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_15_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_1

private theorem sh235_s24_a16 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s24_a17 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_17_1_6
  · exact hp235_17_2_5
  · exact hp235_17_3_4
  · exact hp235_17_4_3
  · exact hp235_17_5_2
  · exact hp235_17_6_1

private theorem sh235_s24_a18 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_18_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_18_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s24_a19 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_19_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_4_1

private theorem sh235_s24_a20 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s24_a21 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_21_1_2
  · exact hp235_21_2_1

private theorem sh235_s24_a22 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s24 {a b c : ℕ} (hs : a + b + c = 24) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 22 := by omega
  interval_cases a
  · exact sh235_s24_a7 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s24_a22 (by omega) hb1 hc1 hdisj

private theorem sh235_s25_a7 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 7 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_7_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s25_a8 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_8_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_16_1

private theorem sh235_s25_a9 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s25_a10 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_10_1_14
  · exact hp235_10_2_13
  · exact hp235_10_3_12
  · exact hp235_10_4_11
  · exact hp235_10_5_10
  · exact hp235_10_6_9
  · exact hp235_10_7_8
  · exact hp235_10_8_7
  · exact hp235_10_9_6
  · exact hp235_10_10_5
  · exact hp235_10_11_4
  · exact hp235_10_12_3
  · exact hp235_10_13_2
  · exact hp235_10_14_1

private theorem sh235_s25_a11 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_11_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_11_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_11_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_11_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_11_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s25_a12 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_12_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_9
  · exact hp235_12_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_5
  · exact hp235_12_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_12_1

private theorem sh235_s25_a13 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s25_a14 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_14_1_10
  · exact hp235_14_2_9
  · exact hp235_14_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_3
  · exact hp235_14_9_2
  · exact hp235_14_10_1

private theorem sh235_s25_a15 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_15_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s25_a16 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_16_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_8_1

private theorem sh235_s25_a17 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s25_a18 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_18_1_6
  · exact hp235_18_2_5
  · exact hp235_18_3_4
  · exact hp235_18_4_3
  · exact hp235_18_5_2
  · exact hp235_18_6_1

private theorem sh235_s25_a19 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_19_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_19_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s25_a20 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_20_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_4_1

private theorem sh235_s25_a21 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s25_a22 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_22_1_2
  · exact hp235_22_2_1

private theorem sh235_s25_a23 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s25 {a b c : ℕ} (hs : a + b + c = 25) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 7 ≤ a := by omega
  have hhi : a ≤ 23 := by omega
  interval_cases a
  · exact sh235_s25_a7 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s25_a23 (by omega) hb1 hc1 hdisj

private theorem sh235_s26_a8 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_8_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s26_a9 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_9_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_16_1

private theorem sh235_s26_a10 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s26_a11 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_11_1_14
  · exact hp235_11_2_13
  · exact hp235_11_3_12
  · exact hp235_11_4_11
  · exact hp235_11_5_10
  · exact hp235_11_6_9
  · exact hp235_11_7_8
  · exact hp235_11_8_7
  · exact hp235_11_9_6
  · exact hp235_11_10_5
  · exact hp235_11_11_4
  · exact hp235_11_12_3
  · exact hp235_11_13_2
  · exact hp235_11_14_1

private theorem sh235_s26_a12 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_12_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_12_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_12_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_12_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s26_a13 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_13_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_9
  · exact hp235_13_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_5
  · exact hp235_13_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_12_1

private theorem sh235_s26_a14 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s26_a15 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_15_1_10
  · exact hp235_15_2_9
  · exact hp235_15_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_3
  · exact hp235_15_9_2
  · exact hp235_15_10_1

private theorem sh235_s26_a16 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_16_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s26_a17 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_17_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_8_1

private theorem sh235_s26_a18 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s26_a19 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_19_1_6
  · exact hp235_19_2_5
  · exact hp235_19_3_4
  · exact hp235_19_4_3
  · exact hp235_19_5_2
  · exact hp235_19_6_1

private theorem sh235_s26_a20 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_20_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_20_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s26_a21 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_21_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_4_1

private theorem sh235_s26_a22 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s26_a23 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_23_1_2
  · exact hp235_23_2_1

private theorem sh235_s26_a24 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s26 {a b c : ℕ} (hs : a + b + c = 26) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 24 := by omega
  interval_cases a
  · exact sh235_s26_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s26_a24 (by omega) hb1 hc1 hdisj

private theorem sh235_s27_a8 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_8_1_18
  · exact hp235_8_2_17
  · exact hp235_8_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_16_3
  · exact hp235_8_17_2
  · exact hp235_8_18_1

private theorem sh235_s27_a9 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_9_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s27_a10 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_10_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_16_1

private theorem sh235_s27_a11 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s27_a12 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_12_1_14
  · exact hp235_12_2_13
  · exact hp235_12_3_12
  · exact hp235_12_4_11
  · exact hp235_12_5_10
  · exact hp235_12_6_9
  · exact hp235_12_7_8
  · exact hp235_12_8_7
  · exact hp235_12_9_6
  · exact hp235_12_10_5
  · exact hp235_12_11_4
  · exact hp235_12_12_3
  · exact hp235_12_13_2
  · exact hp235_12_14_1

private theorem sh235_s27_a13 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_13_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_13_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_13_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_13_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s27_a14 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_14_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_4_9
  · exact hp235_14_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_5
  · exact hp235_14_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_12_1

private theorem sh235_s27_a15 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s27_a16 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_16_1_10
  · exact hp235_16_2_9
  · exact hp235_16_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_8_3
  · exact hp235_16_9_2
  · exact hp235_16_10_1

private theorem sh235_s27_a17 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_17_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s27_a18 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_18_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_8_1

private theorem sh235_s27_a19 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s27_a20 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_20_1_6
  · exact hp235_20_2_5
  · exact hp235_20_3_4
  · exact hp235_20_4_3
  · exact hp235_20_5_2
  · exact hp235_20_6_1

private theorem sh235_s27_a21 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_21_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_21_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s27_a22 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_22_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_4_1

private theorem sh235_s27_a23 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s27_a24 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_24_1_2
  · exact hp235_24_2_1

private theorem sh235_s27_a25 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s27 {a b c : ℕ} (hs : a + b + c = 27) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 25 := by omega
  interval_cases a
  · exact sh235_s27_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s27_a25 (by omega) hb1 hc1 hdisj

private theorem sh235_s28_a8 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 8 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a9 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_9_1_18
  · exact hp235_9_2_17
  · exact hp235_9_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_16_3
  · exact hp235_9_17_2
  · exact hp235_9_18_1

private theorem sh235_s28_a10 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_10_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a11 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_11_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_1

private theorem sh235_s28_a12 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a13 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_13_1_14
  · exact hp235_13_2_13
  · exact hp235_13_3_12
  · exact hp235_13_4_11
  · exact hp235_13_5_10
  · exact hp235_13_6_9
  · exact hp235_13_7_8
  · exact hp235_13_8_7
  · exact hp235_13_9_6
  · exact hp235_13_10_5
  · exact hp235_13_11_4
  · exact hp235_13_12_3
  · exact hp235_13_13_2
  · exact hp235_13_14_1

private theorem sh235_s28_a14 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_14_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_14_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_14_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_14_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_14_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a15 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_15_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_4_9
  · exact hp235_15_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_5
  · exact hp235_15_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_12_1

private theorem sh235_s28_a16 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a17 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_17_1_10
  · exact hp235_17_2_9
  · exact hp235_17_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_8_3
  · exact hp235_17_9_2
  · exact hp235_17_10_1

private theorem sh235_s28_a18 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_18_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a19 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_19_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_8_1

private theorem sh235_s28_a20 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a21 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_21_1_6
  · exact hp235_21_2_5
  · exact hp235_21_3_4
  · exact hp235_21_4_3
  · exact hp235_21_5_2
  · exact hp235_21_6_1

private theorem sh235_s28_a22 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_22_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_22_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a23 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_23_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_4_1

private theorem sh235_s28_a24 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s28_a25 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_25_1_2
  · exact hp235_25_2_1

private theorem sh235_s28_a26 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s28 {a b c : ℕ} (hs : a + b + c = 28) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 8 ≤ a := by omega
  have hhi : a ≤ 26 := by omega
  interval_cases a
  · exact sh235_s28_a8 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s28_a26 (by omega) hb1 hc1 hdisj

private theorem sh235_s29_a9 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a10 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_10_1_18
  · exact hp235_10_2_17
  · exact hp235_10_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_16_3
  · exact hp235_10_17_2
  · exact hp235_10_18_1

private theorem sh235_s29_a11 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_11_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a12 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_12_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_1

private theorem sh235_s29_a13 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a14 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_14_1_14
  · exact hp235_14_2_13
  · exact hp235_14_3_12
  · exact hp235_14_4_11
  · exact hp235_14_5_10
  · exact hp235_14_6_9
  · exact hp235_14_7_8
  · exact hp235_14_8_7
  · exact hp235_14_9_6
  · exact hp235_14_10_5
  · exact hp235_14_11_4
  · exact hp235_14_12_3
  · exact hp235_14_13_2
  · exact hp235_14_14_1

private theorem sh235_s29_a15 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_15_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_15_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_15_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_15_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_15_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a16 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_16_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_4_9
  · exact hp235_16_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_8_5
  · exact hp235_16_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_12_1

private theorem sh235_s29_a17 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a18 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_18_1_10
  · exact hp235_18_2_9
  · exact hp235_18_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_8_3
  · exact hp235_18_9_2
  · exact hp235_18_10_1

private theorem sh235_s29_a19 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_19_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a20 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_20_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_8_1

private theorem sh235_s29_a21 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a22 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_22_1_6
  · exact hp235_22_2_5
  · exact hp235_22_3_4
  · exact hp235_22_4_3
  · exact hp235_22_5_2
  · exact hp235_22_6_1

private theorem sh235_s29_a23 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_23_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_23_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a24 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_24_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_4_1

private theorem sh235_s29_a25 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s29_a26 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_26_1_2
  · exact hp235_26_2_1

private theorem sh235_s29_a27 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s29 {a b c : ℕ} (hs : a + b + c = 29) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 27 := by omega
  interval_cases a
  · exact sh235_s29_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s29_a27 (by omega) hb1 hc1 hdisj

private theorem sh235_s30_a9 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_9_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_4_17
  · exact hp235_9_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_16_5
  · exact hp235_9_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_20_1

private theorem sh235_s30_a10 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a11 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_11_1_18
  · exact hp235_11_2_17
  · exact hp235_11_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_3
  · exact hp235_11_17_2
  · exact hp235_11_18_1

private theorem sh235_s30_a12 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_12_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a13 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_13_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_1

private theorem sh235_s30_a14 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a15 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_15_1_14
  · exact hp235_15_2_13
  · exact hp235_15_3_12
  · exact hp235_15_4_11
  · exact hp235_15_5_10
  · exact hp235_15_6_9
  · exact hp235_15_7_8
  · exact hp235_15_8_7
  · exact hp235_15_9_6
  · exact hp235_15_10_5
  · exact hp235_15_11_4
  · exact hp235_15_12_3
  · exact hp235_15_13_2
  · exact hp235_15_14_1

private theorem sh235_s30_a16 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_16_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_16_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_16_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_16_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_16_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_16_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a17 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_17_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_4_9
  · exact hp235_17_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_8_5
  · exact hp235_17_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_12_1

private theorem sh235_s30_a18 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a19 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_19_1_10
  · exact hp235_19_2_9
  · exact hp235_19_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_8_3
  · exact hp235_19_9_2
  · exact hp235_19_10_1

private theorem sh235_s30_a20 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_20_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a21 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_21_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_8_1

private theorem sh235_s30_a22 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a23 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_23_1_6
  · exact hp235_23_2_5
  · exact hp235_23_3_4
  · exact hp235_23_4_3
  · exact hp235_23_5_2
  · exact hp235_23_6_1

private theorem sh235_s30_a24 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_24_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_24_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a25 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_25_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_4_1

private theorem sh235_s30_a26 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s30_a27 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_27_1_2
  · exact hp235_27_2_1

private theorem sh235_s30_a28 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s30 {a b c : ℕ} (hs : a + b + c = 30) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 28 := by omega
  interval_cases a
  · exact sh235_s30_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s30_a28 (by omega) hb1 hc1 hdisj

private theorem sh235_s31_a9 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 9 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_9_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_9_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_9_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_9_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_9_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a10 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_10_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_4_17
  · exact hp235_10_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_16_5
  · exact hp235_10_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_20_1

private theorem sh235_s31_a11 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a12 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_12_1_18
  · exact hp235_12_2_17
  · exact hp235_12_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_3
  · exact hp235_12_17_2
  · exact hp235_12_18_1

private theorem sh235_s31_a13 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_13_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a14 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_14_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_1

private theorem sh235_s31_a15 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a16 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_16_1_14
  · exact hp235_16_2_13
  · exact hp235_16_3_12
  · exact hp235_16_4_11
  · exact hp235_16_5_10
  · exact hp235_16_6_9
  · exact hp235_16_7_8
  · exact hp235_16_8_7
  · exact hp235_16_9_6
  · exact hp235_16_10_5
  · exact hp235_16_11_4
  · exact hp235_16_12_3
  · exact hp235_16_13_2
  · exact hp235_16_14_1

private theorem sh235_s31_a17 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_17_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_17_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_17_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_17_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_17_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_17_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a18 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_18_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_4_9
  · exact hp235_18_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_8_5
  · exact hp235_18_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_12_1

private theorem sh235_s31_a19 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a20 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_20_1_10
  · exact hp235_20_2_9
  · exact hp235_20_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_8_3
  · exact hp235_20_9_2
  · exact hp235_20_10_1

private theorem sh235_s31_a21 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_21_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a22 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_22_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_8_1

private theorem sh235_s31_a23 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a24 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_24_1_6
  · exact hp235_24_2_5
  · exact hp235_24_3_4
  · exact hp235_24_4_3
  · exact hp235_24_5_2
  · exact hp235_24_6_1

private theorem sh235_s31_a25 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_25_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_25_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a26 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_26_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_4_1

private theorem sh235_s31_a27 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s31_a28 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_28_1_2
  · exact hp235_28_2_1

private theorem sh235_s31_a29 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s31 {a b c : ℕ} (hs : a + b + c = 31) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 9 ≤ a := by omega
  have hhi : a ≤ 29 := by omega
  interval_cases a
  · exact sh235_s31_a9 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s31_a29 (by omega) hb1 hc1 hdisj

private theorem sh235_s32_a10 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_10_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_10_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_10_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_10_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_10_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a11 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_11_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_4_17
  · exact hp235_11_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_5
  · exact hp235_11_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_20_1

private theorem sh235_s32_a12 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a13 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_13_1_18
  · exact hp235_13_2_17
  · exact hp235_13_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_3
  · exact hp235_13_17_2
  · exact hp235_13_18_1

private theorem sh235_s32_a14 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_14_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a15 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_15_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_1

private theorem sh235_s32_a16 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a17 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_17_1_14
  · exact hp235_17_2_13
  · exact hp235_17_3_12
  · exact hp235_17_4_11
  · exact hp235_17_5_10
  · exact hp235_17_6_9
  · exact hp235_17_7_8
  · exact hp235_17_8_7
  · exact hp235_17_9_6
  · exact hp235_17_10_5
  · exact hp235_17_11_4
  · exact hp235_17_12_3
  · exact hp235_17_13_2
  · exact hp235_17_14_1

private theorem sh235_s32_a18 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_18_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_18_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_18_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_18_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_18_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_18_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a19 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_19_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_4_9
  · exact hp235_19_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_8_5
  · exact hp235_19_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_12_1

private theorem sh235_s32_a20 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a21 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_21_1_10
  · exact hp235_21_2_9
  · exact hp235_21_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_8_3
  · exact hp235_21_9_2
  · exact hp235_21_10_1

private theorem sh235_s32_a22 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_22_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a23 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_23_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_8_1

private theorem sh235_s32_a24 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a25 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_25_1_6
  · exact hp235_25_2_5
  · exact hp235_25_3_4
  · exact hp235_25_4_3
  · exact hp235_25_5_2
  · exact hp235_25_6_1

private theorem sh235_s32_a26 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_26_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_26_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a27 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_27_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_4_1

private theorem sh235_s32_a28 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s32_a29 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_29_1_2
  · exact hp235_29_2_1

private theorem sh235_s32_a30 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s32 {a b c : ℕ} (hs : a + b + c = 32) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 30 := by omega
  interval_cases a
  · exact sh235_s32_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s32_a30 (by omega) hb1 hc1 hdisj

private theorem sh235_s33_a10 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_10_1_22
  · exact hp235_10_2_21
  · exact hp235_10_3_20
  · exact hp235_10_4_19
  · exact hp235_10_5_18
  · exact hp235_10_6_17
  · exact hp235_10_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_16_7
  · exact hp235_10_17_6
  · exact hp235_10_18_5
  · exact hp235_10_19_4
  · exact hp235_10_20_3
  · exact hp235_10_21_2
  · exact hp235_10_22_1

private theorem sh235_s33_a11 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_11_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_11_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_11_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_11_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_11_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a12 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_12_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_17
  · exact hp235_12_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_5
  · exact hp235_12_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_20_1

private theorem sh235_s33_a13 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a14 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_14_1_18
  · exact hp235_14_2_17
  · exact hp235_14_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_3
  · exact hp235_14_17_2
  · exact hp235_14_18_1

private theorem sh235_s33_a15 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_15_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a16 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_16_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_1

private theorem sh235_s33_a17 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a18 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_18_1_14
  · exact hp235_18_2_13
  · exact hp235_18_3_12
  · exact hp235_18_4_11
  · exact hp235_18_5_10
  · exact hp235_18_6_9
  · exact hp235_18_7_8
  · exact hp235_18_8_7
  · exact hp235_18_9_6
  · exact hp235_18_10_5
  · exact hp235_18_11_4
  · exact hp235_18_12_3
  · exact hp235_18_13_2
  · exact hp235_18_14_1

private theorem sh235_s33_a19 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_19_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_19_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_19_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_19_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_19_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_19_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a20 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_20_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_4_9
  · exact hp235_20_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_8_5
  · exact hp235_20_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_12_1

private theorem sh235_s33_a21 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a22 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_22_1_10
  · exact hp235_22_2_9
  · exact hp235_22_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_8_3
  · exact hp235_22_9_2
  · exact hp235_22_10_1

private theorem sh235_s33_a23 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_23_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a24 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_24_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_8_1

private theorem sh235_s33_a25 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a26 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_26_1_6
  · exact hp235_26_2_5
  · exact hp235_26_3_4
  · exact hp235_26_4_3
  · exact hp235_26_5_2
  · exact hp235_26_6_1

private theorem sh235_s33_a27 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_27_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_27_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a28 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_28_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_4_1

private theorem sh235_s33_a29 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s33_a30 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_30_1_2
  · exact hp235_30_2_1

private theorem sh235_s33_a31 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s33 {a b c : ℕ} (hs : a + b + c = 33) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 31 := by omega
  interval_cases a
  · exact sh235_s33_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s33_a31 (by omega) hb1 hc1 hdisj

private theorem sh235_s34_a10 {b c : ℕ} (hbc : b + c = 24) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 10 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 24 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 23 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_8_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_16_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a11 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_11_1_22
  · exact hp235_11_2_21
  · exact hp235_11_3_20
  · exact hp235_11_4_19
  · exact hp235_11_5_18
  · exact hp235_11_6_17
  · exact hp235_11_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_7
  · exact hp235_11_17_6
  · exact hp235_11_18_5
  · exact hp235_11_19_4
  · exact hp235_11_20_3
  · exact hp235_11_21_2
  · exact hp235_11_22_1

private theorem sh235_s34_a12 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_12_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_12_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_12_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_12_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a13 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_13_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_17
  · exact hp235_13_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_5
  · exact hp235_13_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_20_1

private theorem sh235_s34_a14 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a15 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_15_1_18
  · exact hp235_15_2_17
  · exact hp235_15_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_3
  · exact hp235_15_17_2
  · exact hp235_15_18_1

private theorem sh235_s34_a16 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_16_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a17 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_17_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_16_1

private theorem sh235_s34_a18 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a19 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_19_1_14
  · exact hp235_19_2_13
  · exact hp235_19_3_12
  · exact hp235_19_4_11
  · exact hp235_19_5_10
  · exact hp235_19_6_9
  · exact hp235_19_7_8
  · exact hp235_19_8_7
  · exact hp235_19_9_6
  · exact hp235_19_10_5
  · exact hp235_19_11_4
  · exact hp235_19_12_3
  · exact hp235_19_13_2
  · exact hp235_19_14_1

private theorem sh235_s34_a20 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_20_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_20_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_20_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_20_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_20_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_20_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a21 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_21_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_4_9
  · exact hp235_21_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_8_5
  · exact hp235_21_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_12_1

private theorem sh235_s34_a22 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a23 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_23_1_10
  · exact hp235_23_2_9
  · exact hp235_23_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_8_3
  · exact hp235_23_9_2
  · exact hp235_23_10_1

private theorem sh235_s34_a24 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_24_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a25 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_25_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_8_1

private theorem sh235_s34_a26 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a27 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_27_1_6
  · exact hp235_27_2_5
  · exact hp235_27_3_4
  · exact hp235_27_4_3
  · exact hp235_27_5_2
  · exact hp235_27_6_1

private theorem sh235_s34_a28 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_28_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_28_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a29 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_29_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_29_4_1

private theorem sh235_s34_a30 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s34_a31 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_31_1_2
  · exact hp235_31_2_1

private theorem sh235_s34_a32 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 32 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s34 {a b c : ℕ} (hs : a + b + c = 34) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 10 ≤ a := by omega
  have hhi : a ≤ 32 := by omega
  interval_cases a
  · exact sh235_s34_a10 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a31 (by omega) hb1 hc1 hdisj
  · exact sh235_s34_a32 (by omega) hb1 hc1 hdisj

private theorem sh235_s35_a11 {b c : ℕ} (hbc : b + c = 24) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 24 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 23 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a12 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_12_1_22
  · exact hp235_12_2_21
  · exact hp235_12_3_20
  · exact hp235_12_4_19
  · exact hp235_12_5_18
  · exact hp235_12_6_17
  · exact hp235_12_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_7
  · exact hp235_12_17_6
  · exact hp235_12_18_5
  · exact hp235_12_19_4
  · exact hp235_12_20_3
  · exact hp235_12_21_2
  · exact hp235_12_22_1

private theorem sh235_s35_a13 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_13_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_13_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_13_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_13_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a14 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_14_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_4_17
  · exact hp235_14_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_5
  · exact hp235_14_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_20_1

private theorem sh235_s35_a15 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a16 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_16_1_18
  · exact hp235_16_2_17
  · exact hp235_16_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_3
  · exact hp235_16_17_2
  · exact hp235_16_18_1

private theorem sh235_s35_a17 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_17_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a18 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_18_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_16_1

private theorem sh235_s35_a19 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a20 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_20_1_14
  · exact hp235_20_2_13
  · exact hp235_20_3_12
  · exact hp235_20_4_11
  · exact hp235_20_5_10
  · exact hp235_20_6_9
  · exact hp235_20_7_8
  · exact hp235_20_8_7
  · exact hp235_20_9_6
  · exact hp235_20_10_5
  · exact hp235_20_11_4
  · exact hp235_20_12_3
  · exact hp235_20_13_2
  · exact hp235_20_14_1

private theorem sh235_s35_a21 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_21_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_21_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_21_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_21_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_21_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_21_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a22 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_22_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_4_9
  · exact hp235_22_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_8_5
  · exact hp235_22_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_12_1

private theorem sh235_s35_a23 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a24 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_24_1_10
  · exact hp235_24_2_9
  · exact hp235_24_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_8_3
  · exact hp235_24_9_2
  · exact hp235_24_10_1

private theorem sh235_s35_a25 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_25_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a26 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_26_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_8_1

private theorem sh235_s35_a27 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a28 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_28_1_6
  · exact hp235_28_2_5
  · exact hp235_28_3_4
  · exact hp235_28_4_3
  · exact hp235_28_5_2
  · exact hp235_28_6_1

private theorem sh235_s35_a29 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_29_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_29_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a30 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_30_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_30_4_1

private theorem sh235_s35_a31 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s35_a32 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 32 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_32_1_2
  · exact hp235_32_2_1

private theorem sh235_s35_a33 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 33 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s35 {a b c : ℕ} (hs : a + b + c = 35) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 33 := by omega
  interval_cases a
  · exact sh235_s35_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a31 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a32 (by omega) hb1 hc1 hdisj
  · exact sh235_s35_a33 (by omega) hb1 hc1 hdisj

private theorem sh235_s36_a11 {b c : ℕ} (hbc : b + c = 25) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 25 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 24 := by omega
  interval_cases b
  · exact hp235_11_1_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_17
  · exact hp235_11_9_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_9
  · exact hp235_11_17_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_24_1

private theorem sh235_s36_a12 {b c : ℕ} (hbc : b + c = 24) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 24 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 23 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a13 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_13_1_22
  · exact hp235_13_2_21
  · exact hp235_13_3_20
  · exact hp235_13_4_19
  · exact hp235_13_5_18
  · exact hp235_13_6_17
  · exact hp235_13_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_7
  · exact hp235_13_17_6
  · exact hp235_13_18_5
  · exact hp235_13_19_4
  · exact hp235_13_20_3
  · exact hp235_13_21_2
  · exact hp235_13_22_1

private theorem sh235_s36_a14 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_14_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_14_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_14_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_14_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_14_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a15 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_15_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_4_17
  · exact hp235_15_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_5
  · exact hp235_15_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_20_1

private theorem sh235_s36_a16 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a17 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_17_1_18
  · exact hp235_17_2_17
  · exact hp235_17_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_16_3
  · exact hp235_17_17_2
  · exact hp235_17_18_1

private theorem sh235_s36_a18 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_18_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a19 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_19_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_16_1

private theorem sh235_s36_a20 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a21 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_21_1_14
  · exact hp235_21_2_13
  · exact hp235_21_3_12
  · exact hp235_21_4_11
  · exact hp235_21_5_10
  · exact hp235_21_6_9
  · exact hp235_21_7_8
  · exact hp235_21_8_7
  · exact hp235_21_9_6
  · exact hp235_21_10_5
  · exact hp235_21_11_4
  · exact hp235_21_12_3
  · exact hp235_21_13_2
  · exact hp235_21_14_1

private theorem sh235_s36_a22 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_22_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_22_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_22_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_22_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_22_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_22_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a23 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_23_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_4_9
  · exact hp235_23_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_8_5
  · exact hp235_23_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_12_1

private theorem sh235_s36_a24 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a25 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_25_1_10
  · exact hp235_25_2_9
  · exact hp235_25_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_8_3
  · exact hp235_25_9_2
  · exact hp235_25_10_1

private theorem sh235_s36_a26 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_26_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a27 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_27_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_8_1

private theorem sh235_s36_a28 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a29 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_29_1_6
  · exact hp235_29_2_5
  · exact hp235_29_3_4
  · exact hp235_29_4_3
  · exact hp235_29_5_2
  · exact hp235_29_6_1

private theorem sh235_s36_a30 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_30_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_30_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a31 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_31_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_31_4_1

private theorem sh235_s36_a32 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 32 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s36_a33 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 33 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_33_1_2
  · exact hp235_33_2_1

private theorem sh235_s36_a34 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 34 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s36 {a b c : ℕ} (hs : a + b + c = 36) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 34 := by omega
  interval_cases a
  · exact sh235_s36_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a31 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a32 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a33 (by omega) hb1 hc1 hdisj
  · exact sh235_s36_a34 (by omega) hb1 hc1 hdisj

private theorem sh235_s37_a11 {b c : ℕ} (hbc : b + c = 26) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 11 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 26 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 25 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_11_2_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_8_18
  · exact absurd hdisj (by decide)
  · exact hp235_11_10_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_16_10
  · exact absurd hdisj (by decide)
  · exact hp235_11_18_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_11_24_2
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a12 {b c : ℕ} (hbc : b + c = 25) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 25 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 24 := by omega
  interval_cases b
  · exact hp235_12_1_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_17
  · exact hp235_12_9_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_9
  · exact hp235_12_17_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_24_1

private theorem sh235_s37_a13 {b c : ℕ} (hbc : b + c = 24) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 24 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 23 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a14 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_14_1_22
  · exact hp235_14_2_21
  · exact hp235_14_3_20
  · exact hp235_14_4_19
  · exact hp235_14_5_18
  · exact hp235_14_6_17
  · exact hp235_14_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_7
  · exact hp235_14_17_6
  · exact hp235_14_18_5
  · exact hp235_14_19_4
  · exact hp235_14_20_3
  · exact hp235_14_21_2
  · exact hp235_14_22_1

private theorem sh235_s37_a15 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_15_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_15_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_15_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_15_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_15_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a16 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_16_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_4_17
  · exact hp235_16_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_5
  · exact hp235_16_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_20_1

private theorem sh235_s37_a17 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a18 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_18_1_18
  · exact hp235_18_2_17
  · exact hp235_18_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_16_3
  · exact hp235_18_17_2
  · exact hp235_18_18_1

private theorem sh235_s37_a19 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_19_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a20 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_20_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_16_1

private theorem sh235_s37_a21 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a22 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_22_1_14
  · exact hp235_22_2_13
  · exact hp235_22_3_12
  · exact hp235_22_4_11
  · exact hp235_22_5_10
  · exact hp235_22_6_9
  · exact hp235_22_7_8
  · exact hp235_22_8_7
  · exact hp235_22_9_6
  · exact hp235_22_10_5
  · exact hp235_22_11_4
  · exact hp235_22_12_3
  · exact hp235_22_13_2
  · exact hp235_22_14_1

private theorem sh235_s37_a23 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_23_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_23_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_23_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_23_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_23_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_23_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a24 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_24_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_4_9
  · exact hp235_24_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_8_5
  · exact hp235_24_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_12_1

private theorem sh235_s37_a25 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a26 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_26_1_10
  · exact hp235_26_2_9
  · exact hp235_26_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_8_3
  · exact hp235_26_9_2
  · exact hp235_26_10_1

private theorem sh235_s37_a27 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_27_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a28 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_28_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_8_1

private theorem sh235_s37_a29 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a30 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_30_1_6
  · exact hp235_30_2_5
  · exact hp235_30_3_4
  · exact hp235_30_4_3
  · exact hp235_30_5_2
  · exact hp235_30_6_1

private theorem sh235_s37_a31 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_31_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_31_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a32 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 32 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_32_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_32_4_1

private theorem sh235_s37_a33 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 33 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s37_a34 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 34 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_34_1_2
  · exact hp235_34_2_1

private theorem sh235_s37_a35 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 35 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s37 {a b c : ℕ} (hs : a + b + c = 37) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 11 ≤ a := by omega
  have hhi : a ≤ 35 := by omega
  interval_cases a
  · exact sh235_s37_a11 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a31 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a32 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a33 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a34 (by omega) hb1 hc1 hdisj
  · exact sh235_s37_a35 (by omega) hb1 hc1 hdisj

private theorem sh235_s38_a12 {b c : ℕ} (hbc : b + c = 26) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 26 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 25 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_12_2_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_18
  · exact absurd hdisj (by decide)
  · exact hp235_12_10_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_10
  · exact absurd hdisj (by decide)
  · exact hp235_12_18_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_24_2
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a13 {b c : ℕ} (hbc : b + c = 25) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 25 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 24 := by omega
  interval_cases b
  · exact hp235_13_1_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_17
  · exact hp235_13_9_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_9
  · exact hp235_13_17_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_24_1

private theorem sh235_s38_a14 {b c : ℕ} (hbc : b + c = 24) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 24 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 23 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a15 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_15_1_22
  · exact hp235_15_2_21
  · exact hp235_15_3_20
  · exact hp235_15_4_19
  · exact hp235_15_5_18
  · exact hp235_15_6_17
  · exact hp235_15_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_7
  · exact hp235_15_17_6
  · exact hp235_15_18_5
  · exact hp235_15_19_4
  · exact hp235_15_20_3
  · exact hp235_15_21_2
  · exact hp235_15_22_1

private theorem sh235_s38_a16 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_16_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_16_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_16_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_16_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_16_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a17 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_17_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_4_17
  · exact hp235_17_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_16_5
  · exact hp235_17_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_20_1

private theorem sh235_s38_a18 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a19 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_19_1_18
  · exact hp235_19_2_17
  · exact hp235_19_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_16_3
  · exact hp235_19_17_2
  · exact hp235_19_18_1

private theorem sh235_s38_a20 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_20_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a21 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_21_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_16_1

private theorem sh235_s38_a22 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a23 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_23_1_14
  · exact hp235_23_2_13
  · exact hp235_23_3_12
  · exact hp235_23_4_11
  · exact hp235_23_5_10
  · exact hp235_23_6_9
  · exact hp235_23_7_8
  · exact hp235_23_8_7
  · exact hp235_23_9_6
  · exact hp235_23_10_5
  · exact hp235_23_11_4
  · exact hp235_23_12_3
  · exact hp235_23_13_2
  · exact hp235_23_14_1

private theorem sh235_s38_a24 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_24_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_24_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_24_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_24_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_24_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_24_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a25 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_25_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_4_9
  · exact hp235_25_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_8_5
  · exact hp235_25_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_25_12_1

private theorem sh235_s38_a26 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a27 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_27_1_10
  · exact hp235_27_2_9
  · exact hp235_27_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_8_3
  · exact hp235_27_9_2
  · exact hp235_27_10_1

private theorem sh235_s38_a28 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_28_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a29 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_29_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_29_8_1

private theorem sh235_s38_a30 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a31 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_31_1_6
  · exact hp235_31_2_5
  · exact hp235_31_3_4
  · exact hp235_31_4_3
  · exact hp235_31_5_2
  · exact hp235_31_6_1

private theorem sh235_s38_a32 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 32 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_32_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_32_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a33 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 33 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_33_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_33_4_1

private theorem sh235_s38_a34 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 34 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s38_a35 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 35 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_35_1_2
  · exact hp235_35_2_1

private theorem sh235_s38_a36 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 36 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s38 {a b c : ℕ} (hs : a + b + c = 38) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 36 := by omega
  interval_cases a
  · exact sh235_s38_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a31 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a32 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a33 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a34 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a35 (by omega) hb1 hc1 hdisj
  · exact sh235_s38_a36 (by omega) hb1 hc1 hdisj

private theorem sh235_s39_a12 {b c : ℕ} (hbc : b + c = 27) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 27 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 26 := by omega
  interval_cases b
  · exact hp235_12_1_26
  · exact hp235_12_2_25
  · exact hp235_12_3_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_19
  · exact hp235_12_9_18
  · exact hp235_12_10_17
  · exact hp235_12_11_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_11
  · exact hp235_12_17_10
  · exact hp235_12_18_9
  · exact hp235_12_19_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_24_3
  · exact hp235_12_25_2
  · exact hp235_12_26_1

private theorem sh235_s39_a13 {b c : ℕ} (hbc : b + c = 26) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 26 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 25 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_13_2_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_18
  · exact absurd hdisj (by decide)
  · exact hp235_13_10_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_10
  · exact absurd hdisj (by decide)
  · exact hp235_13_18_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_24_2
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a14 {b c : ℕ} (hbc : b + c = 25) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 25 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 24 := by omega
  interval_cases b
  · exact hp235_14_1_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_17
  · exact hp235_14_9_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_9
  · exact hp235_14_17_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_24_1

private theorem sh235_s39_a15 {b c : ℕ} (hbc : b + c = 24) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 24 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 23 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a16 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_16_1_22
  · exact hp235_16_2_21
  · exact hp235_16_3_20
  · exact hp235_16_4_19
  · exact hp235_16_5_18
  · exact hp235_16_6_17
  · exact hp235_16_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_7
  · exact hp235_16_17_6
  · exact hp235_16_18_5
  · exact hp235_16_19_4
  · exact hp235_16_20_3
  · exact hp235_16_21_2
  · exact hp235_16_22_1

private theorem sh235_s39_a17 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_17_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_17_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_17_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_17_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_17_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a18 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_18_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_4_17
  · exact hp235_18_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_16_5
  · exact hp235_18_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_20_1

private theorem sh235_s39_a19 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a20 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_20_1_18
  · exact hp235_20_2_17
  · exact hp235_20_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_16_3
  · exact hp235_20_17_2
  · exact hp235_20_18_1

private theorem sh235_s39_a21 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_21_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a22 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_22_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_16_1

private theorem sh235_s39_a23 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a24 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_24_1_14
  · exact hp235_24_2_13
  · exact hp235_24_3_12
  · exact hp235_24_4_11
  · exact hp235_24_5_10
  · exact hp235_24_6_9
  · exact hp235_24_7_8
  · exact hp235_24_8_7
  · exact hp235_24_9_6
  · exact hp235_24_10_5
  · exact hp235_24_11_4
  · exact hp235_24_12_3
  · exact hp235_24_13_2
  · exact hp235_24_14_1

private theorem sh235_s39_a25 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_25_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_25_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_25_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_25_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_25_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_25_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a26 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_26_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_4_9
  · exact hp235_26_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_8_5
  · exact hp235_26_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_26_12_1

private theorem sh235_s39_a27 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a28 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_28_1_10
  · exact hp235_28_2_9
  · exact hp235_28_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_8_3
  · exact hp235_28_9_2
  · exact hp235_28_10_1

private theorem sh235_s39_a29 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_29_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_29_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a30 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_30_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_30_8_1

private theorem sh235_s39_a31 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a32 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 32 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_32_1_6
  · exact hp235_32_2_5
  · exact hp235_32_3_4
  · exact hp235_32_4_3
  · exact hp235_32_5_2
  · exact hp235_32_6_1

private theorem sh235_s39_a33 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 33 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_33_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_33_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a34 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 34 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_34_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_34_4_1

private theorem sh235_s39_a35 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 35 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s39_a36 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 36 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_36_1_2
  · exact hp235_36_2_1

private theorem sh235_s39_a37 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 37 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s39 {a b c : ℕ} (hs : a + b + c = 39) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 37 := by omega
  interval_cases a
  · exact sh235_s39_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a31 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a32 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a33 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a34 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a35 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a36 (by omega) hb1 hc1 hdisj
  · exact sh235_s39_a37 (by omega) hb1 hc1 hdisj

private theorem sh235_s40_a12 {b c : ℕ} (hbc : b + c = 28) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 12 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 28 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 27 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_8_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_12_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_16_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_20_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_24_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a13 {b c : ℕ} (hbc : b + c = 27) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 27 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 26 := by omega
  interval_cases b
  · exact hp235_13_1_26
  · exact hp235_13_2_25
  · exact hp235_13_3_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_19
  · exact hp235_13_9_18
  · exact hp235_13_10_17
  · exact hp235_13_11_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_11
  · exact hp235_13_17_10
  · exact hp235_13_18_9
  · exact hp235_13_19_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_24_3
  · exact hp235_13_25_2
  · exact hp235_13_26_1

private theorem sh235_s40_a14 {b c : ℕ} (hbc : b + c = 26) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 26 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 25 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_14_2_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_18
  · exact absurd hdisj (by decide)
  · exact hp235_14_10_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_10
  · exact absurd hdisj (by decide)
  · exact hp235_14_18_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_24_2
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a15 {b c : ℕ} (hbc : b + c = 25) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 25 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 24 := by omega
  interval_cases b
  · exact hp235_15_1_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_17
  · exact hp235_15_9_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_9
  · exact hp235_15_17_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_24_1

private theorem sh235_s40_a16 {b c : ℕ} (hbc : b + c = 24) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 24 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 23 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_8_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a17 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_17_1_22
  · exact hp235_17_2_21
  · exact hp235_17_3_20
  · exact hp235_17_4_19
  · exact hp235_17_5_18
  · exact hp235_17_6_17
  · exact hp235_17_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_16_7
  · exact hp235_17_17_6
  · exact hp235_17_18_5
  · exact hp235_17_19_4
  · exact hp235_17_20_3
  · exact hp235_17_21_2
  · exact hp235_17_22_1

private theorem sh235_s40_a18 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_18_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_18_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_18_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_18_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_18_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a19 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_19_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_4_17
  · exact hp235_19_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_16_5
  · exact hp235_19_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_20_1

private theorem sh235_s40_a20 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a21 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_21_1_18
  · exact hp235_21_2_17
  · exact hp235_21_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_16_3
  · exact hp235_21_17_2
  · exact hp235_21_18_1

private theorem sh235_s40_a22 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_22_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a23 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_23_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_16_1

private theorem sh235_s40_a24 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a25 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_25_1_14
  · exact hp235_25_2_13
  · exact hp235_25_3_12
  · exact hp235_25_4_11
  · exact hp235_25_5_10
  · exact hp235_25_6_9
  · exact hp235_25_7_8
  · exact hp235_25_8_7
  · exact hp235_25_9_6
  · exact hp235_25_10_5
  · exact hp235_25_11_4
  · exact hp235_25_12_3
  · exact hp235_25_13_2
  · exact hp235_25_14_1

private theorem sh235_s40_a26 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_26_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_26_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_26_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_26_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_26_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_26_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a27 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_27_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_4_9
  · exact hp235_27_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_8_5
  · exact hp235_27_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_27_12_1

private theorem sh235_s40_a28 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a29 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_29_1_10
  · exact hp235_29_2_9
  · exact hp235_29_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_29_8_3
  · exact hp235_29_9_2
  · exact hp235_29_10_1

private theorem sh235_s40_a30 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_30_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_30_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a31 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_31_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_31_8_1

private theorem sh235_s40_a32 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 32 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a33 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 33 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_33_1_6
  · exact hp235_33_2_5
  · exact hp235_33_3_4
  · exact hp235_33_4_3
  · exact hp235_33_5_2
  · exact hp235_33_6_1

private theorem sh235_s40_a34 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 34 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_34_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_34_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a35 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 35 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_35_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_35_4_1

private theorem sh235_s40_a36 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 36 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s40_a37 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 37 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_37_1_2
  · exact hp235_37_2_1

private theorem sh235_s40_a38 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 38 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s40 {a b c : ℕ} (hs : a + b + c = 40) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 12 ≤ a := by omega
  have hhi : a ≤ 38 := by omega
  interval_cases a
  · exact sh235_s40_a12 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a31 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a32 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a33 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a34 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a35 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a36 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a37 (by omega) hb1 hc1 hdisj
  · exact sh235_s40_a38 (by omega) hb1 hc1 hdisj

private theorem sh235_s41_a13 {b c : ℕ} (hbc : b + c = 28) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 13 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 28 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 27 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_8_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_12_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_16_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_20_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_24_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a14 {b c : ℕ} (hbc : b + c = 27) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 14 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 27 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 26 := by omega
  interval_cases b
  · exact hp235_14_1_26
  · exact hp235_14_2_25
  · exact hp235_14_3_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_8_19
  · exact hp235_14_9_18
  · exact hp235_14_10_17
  · exact hp235_14_11_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_16_11
  · exact hp235_14_17_10
  · exact hp235_14_18_9
  · exact hp235_14_19_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_24_3
  · exact hp235_14_25_2
  · exact hp235_14_26_1

private theorem sh235_s41_a15 {b c : ℕ} (hbc : b + c = 26) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 15 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 26 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 25 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_15_2_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_8_18
  · exact absurd hdisj (by decide)
  · exact hp235_15_10_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_16_10
  · exact absurd hdisj (by decide)
  · exact hp235_15_18_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_15_24_2
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a16 {b c : ℕ} (hbc : b + c = 25) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 16 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 25 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 24 := by omega
  interval_cases b
  · exact hp235_16_1_24
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_8_17
  · exact hp235_16_9_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_16_9
  · exact hp235_16_17_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_16_24_1

private theorem sh235_s41_a17 {b c : ℕ} (hbc : b + c = 24) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 17 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 24 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 23 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_8_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_17_16_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a18 {b c : ℕ} (hbc : b + c = 23) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 18 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 23 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 22 := by omega
  interval_cases b
  · exact hp235_18_1_22
  · exact hp235_18_2_21
  · exact hp235_18_3_20
  · exact hp235_18_4_19
  · exact hp235_18_5_18
  · exact hp235_18_6_17
  · exact hp235_18_7_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_18_16_7
  · exact hp235_18_17_6
  · exact hp235_18_18_5
  · exact hp235_18_19_4
  · exact hp235_18_20_3
  · exact hp235_18_21_2
  · exact hp235_18_22_1

private theorem sh235_s41_a19 {b c : ℕ} (hbc : b + c = 22) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 19 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 22 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 21 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_19_2_20
  · exact absurd hdisj (by decide)
  · exact hp235_19_4_18
  · exact absurd hdisj (by decide)
  · exact hp235_19_6_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_19_16_6
  · exact absurd hdisj (by decide)
  · exact hp235_19_18_4
  · exact absurd hdisj (by decide)
  · exact hp235_19_20_2
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a20 {b c : ℕ} (hbc : b + c = 21) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 20 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 21 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 20 := by omega
  interval_cases b
  · exact hp235_20_1_20
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_4_17
  · exact hp235_20_5_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_16_5
  · exact hp235_20_17_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_20_20_1

private theorem sh235_s41_a21 {b c : ℕ} (hbc : b + c = 20) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 21 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 20 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 19 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_4_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_21_16_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a22 {b c : ℕ} (hbc : b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 22 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 19 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 18 := by omega
  interval_cases b
  · exact hp235_22_1_18
  · exact hp235_22_2_17
  · exact hp235_22_3_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_22_16_3
  · exact hp235_22_17_2
  · exact hp235_22_18_1

private theorem sh235_s41_a23 {b c : ℕ} (hbc : b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 23 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 18 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 17 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_23_2_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_23_16_2
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a24 {b c : ℕ} (hbc : b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 24 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 17 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 16 := by omega
  interval_cases b
  · exact hp235_24_1_16
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_24_16_1

private theorem sh235_s41_a25 {b c : ℕ} (hbc : b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 25 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 16 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 15 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a26 {b c : ℕ} (hbc : b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 26 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 15 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 14 := by omega
  interval_cases b
  · exact hp235_26_1_14
  · exact hp235_26_2_13
  · exact hp235_26_3_12
  · exact hp235_26_4_11
  · exact hp235_26_5_10
  · exact hp235_26_6_9
  · exact hp235_26_7_8
  · exact hp235_26_8_7
  · exact hp235_26_9_6
  · exact hp235_26_10_5
  · exact hp235_26_11_4
  · exact hp235_26_12_3
  · exact hp235_26_13_2
  · exact hp235_26_14_1

private theorem sh235_s41_a27 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 27 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_27_2_12
  · exact absurd hdisj (by decide)
  · exact hp235_27_4_10
  · exact absurd hdisj (by decide)
  · exact hp235_27_6_8
  · exact absurd hdisj (by decide)
  · exact hp235_27_8_6
  · exact absurd hdisj (by decide)
  · exact hp235_27_10_4
  · exact absurd hdisj (by decide)
  · exact hp235_27_12_2
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a28 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 28 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_28_1_12
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_4_9
  · exact hp235_28_5_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_8_5
  · exact hp235_28_9_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_28_12_1

private theorem sh235_s41_a29 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 29 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_29_4_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_29_8_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a30 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 30 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_30_1_10
  · exact hp235_30_2_9
  · exact hp235_30_3_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_30_8_3
  · exact hp235_30_9_2
  · exact hp235_30_10_1

private theorem sh235_s41_a31 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 31 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_31_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_31_8_2
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a32 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 32 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_32_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_32_8_1

private theorem sh235_s41_a33 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 33 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a34 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 34 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_34_1_6
  · exact hp235_34_2_5
  · exact hp235_34_3_4
  · exact hp235_34_4_3
  · exact hp235_34_5_2
  · exact hp235_34_6_1

private theorem sh235_s41_a35 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 35 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_35_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_35_4_2
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a36 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 36 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_36_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_36_4_1

private theorem sh235_s41_a37 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 37 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sh235_s41_a38 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 38 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_38_1_2
  · exact hp235_38_2_1

private theorem sh235_s41_a39 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hdisj : b &&& c = 0) :
    HalfPair4 (2 ^ 39 * 3 ^ b * 5 ^ c) := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sh235_s41 {a b c : ℕ} (hs : a + b + c = 41) (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) : HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  have hlo : 13 ≤ a := by omega
  have hhi : a ≤ 39 := by omega
  interval_cases a
  · exact sh235_s41_a13 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a14 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a15 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a16 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a17 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a18 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a19 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a20 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a21 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a22 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a23 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a24 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a25 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a26 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a27 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a28 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a29 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a30 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a31 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a32 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a33 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a34 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a35 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a36 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a37 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a38 (by omega) hb1 hc1 hdisj
  · exact sh235_s41_a39 (by omega) hb1 hc1 hdisj

private theorem halfPair4_cone235_ge20 {a b c : ℕ}
    (ha2 : 2 ≤ a) (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) (hs : 20 ≤ a + b + c) :
    HalfPair4 (2 ^ a * 3 ^ b * 5 ^ c) := by
  refine coneHalfPair4_five_smooth_of_shell (fun x y z hx2 hxyz hdz hlo hhi => ?_) a b c ha2 hcone hdisj hs
  by_cases hy0 : y = 0
  · subst hy0; simpa using halfPair4_cone5_ge20 hx2 (by omega) (by omega)
  · by_cases hz0 : z = 0
    · subst hz0; simpa using halfPair4_cone3_ge20 hx2 (by omega) (by omega)
    · have hy1 : 1 ≤ y := by omega
      have hz1 : 1 ≤ z := by omega
      set s : ℕ := x + y + z with hs_def
      interval_cases s
      · exact sh235_s20 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s21 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s22 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s23 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s24 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s25 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s26 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s27 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s28 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s29 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s30 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s31 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s32 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s33 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s34 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s35 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s36 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s37 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s38 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s39 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s40 hs_def.symm hx2 hy1 hz1 hxyz hdz
      · exact sh235_s41 hs_def.symm hx2 hy1 hz1 hxyz hdz

/-! ### Section 3. Low-Sum Single-Word Certificates (`a + b + c < 20`) and Full Theorem -/

private theorem sg235_0_1_2 : ZarembaBounded (2 ^ 0 * 3 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 2, 2, 3]) rfl

private theorem sg235_0_2_1 : ZarembaBounded (2 ^ 0 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 4, 1, 2]) rfl

private theorem sg235_1_2_1 : ZarembaBounded (2 ^ 1 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 4]) rfl

private theorem sg235_2_1_2 : ZarembaBounded (2 ^ 2 * 3 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 4, 2, 3, 2]) rfl

private theorem sg235_2_2_1 : ZarembaBounded (2 ^ 2 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 2, 1, 1, 3, 2]) rfl

private theorem sg235_1_1_4 : ZarembaBounded (2 ^ 1 * 3 ^ 1 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 2, 4, 1, 3, 1, 2]) rfl

private theorem sg235_1_4_1 : ZarembaBounded (2 ^ 1 * 3 ^ 4 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 1, 1, 1, 2, 1, 1, 3, 3]) rfl

private theorem sg235_3_1_2 : ZarembaBounded (2 ^ 3 * 3 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 1, 1, 2, 4]) rfl

private theorem sg235_3_2_1 : ZarembaBounded (2 ^ 3 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [3, 1, 1, 3, 2, 1, 1, 2]) rfl

private theorem sg235_1_2_4 : ZarembaBounded (2 ^ 1 * 3 ^ 2 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 1, 4, 4, 3, 1, 1, 2, 3]) rfl

private theorem sg235_1_4_2 : ZarembaBounded (2 ^ 1 * 3 ^ 4 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 2, 1, 2, 4, 2]) rfl

private theorem sg235_2_1_4 : ZarembaBounded (2 ^ 2 * 3 ^ 1 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 4, 2, 1, 1, 3, 4]) rfl

private theorem sg235_2_4_1 : ZarembaBounded (2 ^ 2 * 3 ^ 4 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 2, 2, 2, 2, 2, 1, 3]) rfl

private theorem sg235_4_2_1 : ZarembaBounded (2 ^ 4 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 3, 4, 1, 2, 1, 2]) rfl

private theorem sg235_2_4_2 : ZarembaBounded (2 ^ 2 * 3 ^ 4 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 3, 4, 2, 2, 1, 2]) rfl

private theorem sg235_3_1_4 : ZarembaBounded (2 ^ 3 * 3 ^ 1 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 3, 1, 1, 4, 1, 1, 1, 4]) rfl

private theorem sg235_3_4_1 : ZarembaBounded (2 ^ 3 * 3 ^ 4 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 2, 2, 1, 1, 1, 2, 1, 1, 2, 2]) rfl

private theorem sg235_2_1_6 : ZarembaBounded (2 ^ 2 * 3 ^ 1 * 5 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 3, 1, 4]) rfl

private theorem sg235_2_2_5 : ZarembaBounded (2 ^ 2 * 3 ^ 2 * 5 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 4, 3, 4, 4, 2, 4]) rfl

private theorem sg235_2_3_4 : ZarembaBounded (2 ^ 2 * 3 ^ 3 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 3]) rfl

private theorem sg235_2_5_2 : ZarembaBounded (2 ^ 2 * 3 ^ 5 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 4, 2, 1, 3, 1, 2, 1, 4]) rfl

private theorem sg235_3_2_4 : ZarembaBounded (2 ^ 3 * 3 ^ 2 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 1, 3, 4, 1, 1, 2, 1, 1, 2]) rfl

private theorem sg235_4_1_4 : ZarembaBounded (2 ^ 4 * 3 ^ 1 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 2, 1, 2, 2, 1, 2, 1, 1, 4]) rfl

private theorem sg235_3_3_4 : ZarembaBounded (2 ^ 3 * 3 ^ 3 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 2, 1, 4, 2, 4, 1, 1, 3]) rfl

private theorem sg235_3_4_3 : ZarembaBounded (2 ^ 3 * 3 ^ 4 * 5 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 4, 2, 2, 2, 1, 2, 1, 3, 2]) rfl

private theorem sg235_3_5_2 : ZarembaBounded (2 ^ 3 * 3 ^ 5 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 1, 2, 4, 2, 3, 1, 1, 3]) rfl

private theorem sg235_4_2_4 : ZarembaBounded (2 ^ 4 * 3 ^ 2 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 1, 4, 1, 3, 1, 2, 3, 4]) rfl

private theorem sg235_4_4_2 : ZarembaBounded (2 ^ 4 * 3 ^ 4 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 2, 1, 2, 1, 1, 1, 1, 2, 3, 1, 2]) rfl

private theorem sg235_5_1_4 : ZarembaBounded (2 ^ 5 * 3 ^ 1 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 2, 1, 2, 1, 3, 3, 4, 1, 1, 1, 4]) rfl

private theorem sg235_4_3_4 : ZarembaBounded (2 ^ 4 * 3 ^ 3 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 3, 2, 1, 1, 2, 2, 1, 1, 1, 2, 3, 2, 2]) rfl

private theorem sg235_4_5_2 : ZarembaBounded (2 ^ 4 * 3 ^ 5 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 4, 1, 3, 3, 4, 3, 3]) rfl

private theorem sg235_4_6_1 : ZarembaBounded (2 ^ 4 * 3 ^ 6 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 3, 2]) rfl

private theorem sg235_5_1_6 : ZarembaBounded (2 ^ 5 * 3 ^ 1 * 5 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 3, 2, 1, 3, 3, 1, 3, 2, 4, 2, 2, 3]) rfl

private theorem sg235_6_2_4 : ZarembaBounded (2 ^ 6 * 3 ^ 2 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 2, 1, 3, 1, 2, 4, 1, 3, 2, 1, 2]) rfl

private theorem sg235_7_4_1 : ZarembaBounded (2 ^ 7 * 3 ^ 4 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 1, 1, 1, 1, 2, 4, 4, 1, 1, 3]) rfl

private theorem sg235_9_1_2 : ZarembaBounded (2 ^ 9 * 3 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 3, 1, 1, 1, 4, 1, 2, 1, 1, 4]) rfl

private theorem sg235_9_2_1 : ZarembaBounded (2 ^ 9 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 3, 1, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 2]) rfl

private theorem sg235_4_1_8 : ZarembaBounded (2 ^ 4 * 3 ^ 1 * 5 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 3, 1, 3, 2, 1, 1, 4, 2, 1, 2, 1, 2, 2, 3]) rfl

private theorem sg235_6_1_6 : ZarembaBounded (2 ^ 6 * 3 ^ 1 * 5 ^ 6) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 4, 1, 1, 1, 2, 4, 3, 3]) rfl

private theorem sg235_6_2_5 : ZarembaBounded (2 ^ 6 * 3 ^ 2 * 5 ^ 5) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 1, 4, 1, 4, 1, 3, 3, 2, 3, 2]) rfl

private theorem sg235_6_6_1 : ZarembaBounded (2 ^ 6 * 3 ^ 6 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 1, 3, 1, 4, 1, 2, 4, 4]) rfl

private theorem sg235_7_2_4 : ZarembaBounded (2 ^ 7 * 3 ^ 2 * 5 ^ 4) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 1, 1, 3, 1, 2]) rfl

private theorem sg235_7_4_2 : ZarembaBounded (2 ^ 7 * 3 ^ 4 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 3, 2]) rfl

private theorem sg235_8_4_1 : ZarembaBounded (2 ^ 8 * 3 ^ 4 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 3, 2, 3, 3, 1, 3, 2, 1, 1, 3]) rfl

private theorem sg235_10_1_2 : ZarembaBounded (2 ^ 10 * 3 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 4, 1, 2, 1, 2, 2, 1, 2, 1, 4]) rfl

private theorem sg235_10_2_1 : ZarembaBounded (2 ^ 10 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [4, 1, 4, 3, 3, 1, 2, 2, 1, 1, 2, 3]) rfl

private theorem sg235_4_8_2 : ZarembaBounded (2 ^ 4 * 3 ^ 8 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 1, 2, 3, 1, 2, 2, 2, 1, 4, 2, 1, 1, 1, 3]) rfl

private theorem sg235_7_4_3 : ZarembaBounded (2 ^ 7 * 3 ^ 4 * 5 ^ 3) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 4, 2]) rfl

private theorem sg235_7_5_2 : ZarembaBounded (2 ^ 7 * 3 ^ 5 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 3, 1, 3, 3, 1, 4, 1, 1, 2]) rfl

private theorem sg235_9_4_1 : ZarembaBounded (2 ^ 9 * 3 ^ 4 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 2, 2]) rfl

private theorem sg235_4_1_10 : ZarembaBounded (2 ^ 4 * 3 ^ 1 * 5 ^ 10) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 3, 3, 1, 4, 2, 1, 2, 2, 1, 1, 4, 2, 3, 1, 1, 1, 2]) rfl

private theorem sg235_4_2_9 : ZarembaBounded (2 ^ 4 * 3 ^ 2 * 5 ^ 9) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 1, 1, 2, 2, 1, 2, 2, 4, 2, 3, 2, 3]) rfl

private theorem sg235_4_9_2 : ZarembaBounded (2 ^ 4 * 3 ^ 9 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 1, 1, 2, 1, 3, 1, 3, 1, 1, 2]) rfl

private theorem sg235_4_10_1 : ZarembaBounded (2 ^ 4 * 3 ^ 10 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 1, 1, 1, 3, 1, 1, 1, 1, 2, 1, 3, 2, 3, 3]) rfl

private theorem sg235_8_6_1 : ZarembaBounded (2 ^ 8 * 3 ^ 6 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 3, 2, 3, 3, 1, 2, 3, 2, 1, 2, 3]) rfl

private theorem sg235_9_4_2 : ZarembaBounded (2 ^ 9 * 3 ^ 4 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 1, 4, 1, 3, 4, 1, 1, 1, 1, 3, 3]) rfl

private theorem sg235_6_2_8 : ZarembaBounded (2 ^ 6 * 3 ^ 2 * 5 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 3, 1, 1, 2, 1, 1, 1, 2, 2, 1, 1, 3, 2, 2, 4, 2, 2]) rfl

private theorem sg235_10_4_2 : ZarembaBounded (2 ^ 10 * 3 ^ 4 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 1, 1, 1, 3, 1, 2, 1, 3, 1, 2, 1, 1, 2, 3]) rfl

private theorem sg235_11_4_1 : ZarembaBounded (2 ^ 11 * 3 ^ 4 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 1, 1, 1, 4, 1, 4, 1, 2, 1, 1, 2, 3]) rfl

private theorem sg235_13_1_2 : ZarembaBounded (2 ^ 13 * 3 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 1, 2, 2, 2, 3, 1, 1, 1, 3, 1, 2, 1, 2]) rfl

private theorem sg235_13_2_1 : ZarembaBounded (2 ^ 13 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 3, 1, 2, 2, 1, 3, 1, 1, 1, 3, 4]) rfl

private theorem sg235_6_9_2 : ZarembaBounded (2 ^ 6 * 3 ^ 9 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 1, 4, 3, 1, 2, 1, 1, 2, 1, 1, 4, 1, 2, 4]) rfl

private theorem sg235_7_2_8 : ZarembaBounded (2 ^ 7 * 3 ^ 2 * 5 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 4, 1, 1, 1, 2, 2, 3, 1, 1, 1, 1, 3, 1, 3, 1, 4, 2, 2]) rfl

private theorem sg235_8_1_8 : ZarembaBounded (2 ^ 8 * 3 ^ 1 * 5 ^ 8) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 3, 1, 1, 1, 4, 1, 4, 1, 1, 3, 1, 3]) rfl

private theorem sg235_14_1_2 : ZarembaBounded (2 ^ 14 * 3 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 4, 4]) rfl

private theorem sg235_15_1_2 : ZarembaBounded (2 ^ 15 * 3 ^ 1 * 5 ^ 2) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 2, 1, 4, 1, 1, 1, 1, 1, 3, 2, 4, 3, 1, 3]) rfl

private theorem sg235_15_2_1 : ZarembaBounded (2 ^ 15 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 4, 1, 2, 2, 2]) rfl

private theorem sg235_16_2_1 : ZarembaBounded (2 ^ 16 * 3 ^ 2 * 5 ^ 1) 4 :=
  zarembaBounded_of_checkSingle4 (w := [2, 2, 2, 2, 3, 1, 3, 2, 2, 2, 1, 3, 2, 1, 1, 4, 1, 2]) rfl

private theorem sm235_s2_a0 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 0 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s2 {a b c : ℕ} (hs : a + b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 0 ≤ a := by omega
  have hhi : a ≤ 0 := by omega
  interval_cases a
  · exact sm235_s2_a0 (by omega) hb1 hc1 hdisj

private theorem sm235_s3_a0 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 0 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact sg235_0_1_2
  · exact sg235_0_2_1

private theorem sm235_s3_a1 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 1 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s3 {a b c : ℕ} (hs : a + b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 0 ≤ a := by omega
  have hhi : a ≤ 1 := by omega
  interval_cases a
  · exact sm235_s3_a0 (by omega) hb1 hc1 hdisj
  · exact sm235_s3_a1 (by omega) hb1 hc1 hdisj

private theorem sm235_s4_a0 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 0 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s4_a1 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) (hne150 : ¬ (1 = 1 ∧ b = 1 ∧ c = 2)) :
    ZarembaBounded (2 ^ 1 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj hne150 ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact absurd ⟨rfl, rfl, rfl⟩ hne150
  · exact sg235_1_2_1

private theorem sm235_s4_a2 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 2 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s4 {a b c : ℕ} (hs : a + b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) (hne150 : ¬ (a = 1 ∧ b = 1 ∧ c = 2)) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 0 ≤ a := by omega
  have hhi : a ≤ 2 := by omega
  interval_cases a
  · exact sm235_s4_a0 (by omega) hb1 hc1 hdisj
  · exact sm235_s4_a1 (by omega) hb1 hc1 hdisj hne150
  · exact sm235_s4_a2 (by omega) hb1 hc1 hdisj

private theorem sm235_s5_a1 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 1 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s5_a2 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 2 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact sg235_2_1_2
  · exact sg235_2_2_1

private theorem sm235_s5_a3 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s5 {a b c : ℕ} (hs : a + b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 3 := by omega
  interval_cases a
  · exact sm235_s5_a1 (by omega) hb1 hc1 hdisj
  · exact sm235_s5_a2 (by omega) hb1 hc1 hdisj
  · exact sm235_s5_a3 (by omega) hb1 hc1 hdisj

private theorem sm235_s6_a1 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 1 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact sg235_1_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact sg235_1_4_1

private theorem sm235_s6_a2 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 2 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s6_a3 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact sg235_3_1_2
  · exact sg235_3_2_1

private theorem sm235_s6_a4 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s6 {a b c : ℕ} (hs : a + b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 4 := by omega
  interval_cases a
  · exact sm235_s6_a1 (by omega) hb1 hc1 hdisj
  · exact sm235_s6_a2 (by omega) hb1 hc1 hdisj
  · exact sm235_s6_a3 (by omega) hb1 hc1 hdisj
  · exact sm235_s6_a4 (by omega) hb1 hc1 hdisj

private theorem sm235_s7_a1 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 1 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact sg235_1_2_4
  · exact absurd hdisj (by decide)
  · exact sg235_1_4_2
  · exact absurd hdisj (by decide)

private theorem sm235_s7_a2 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 2 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact sg235_2_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact sg235_2_4_1

private theorem sm235_s7_a3 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s7_a4 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_4_1_2.zarembaBounded
  · exact sg235_4_2_1

private theorem sm235_s7_a5 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s7 {a b c : ℕ} (hs : a + b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 1 ≤ a := by omega
  have hhi : a ≤ 5 := by omega
  interval_cases a
  · exact sm235_s7_a1 (by omega) hb1 hc1 hdisj
  · exact sm235_s7_a2 (by omega) hb1 hc1 hdisj
  · exact sm235_s7_a3 (by omega) hb1 hc1 hdisj
  · exact sm235_s7_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s7_a5 (by omega) hb1 hc1 hdisj

private theorem sm235_s8_a2 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 2 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_2_2_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact sg235_2_4_2
  · exact absurd hdisj (by decide)

private theorem sm235_s8_a3 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact sg235_3_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact sg235_3_4_1

private theorem sm235_s8_a4 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s8_a5 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_5_1_2.zarembaBounded
  · exact hp235_5_2_1.zarembaBounded

private theorem sm235_s8_a6 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s8 {a b c : ℕ} (hs : a + b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 6 := by omega
  interval_cases a
  · exact sm235_s8_a2 (by omega) hb1 hc1 hdisj
  · exact sm235_s8_a3 (by omega) hb1 hc1 hdisj
  · exact sm235_s8_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s8_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s8_a6 (by omega) hb1 hc1 hdisj

private theorem sm235_s9_a2 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 2 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact sg235_2_1_6
  · exact sg235_2_2_5
  · exact sg235_2_3_4
  · exact hp235_2_4_3.zarembaBounded
  · exact sg235_2_5_2
  · exact hp235_2_6_1.zarembaBounded

private theorem sm235_s9_a3 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact sg235_3_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_3_4_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s9_a4 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact sg235_4_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_4_4_1.zarembaBounded

private theorem sm235_s9_a5 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s9_a6 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_6_1_2.zarembaBounded
  · exact hp235_6_2_1.zarembaBounded

private theorem sm235_s9_a7 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s9 {a b c : ℕ} (hs : a + b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 7 := by omega
  interval_cases a
  · exact sm235_s9_a2 (by omega) hb1 hc1 hdisj
  · exact sm235_s9_a3 (by omega) hb1 hc1 hdisj
  · exact sm235_s9_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s9_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s9_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s9_a7 (by omega) hb1 hc1 hdisj

private theorem sm235_s10_a2 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 2 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s10_a3 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_3_1_6.zarembaBounded
  · exact hp235_3_2_5.zarembaBounded
  · exact sg235_3_3_4
  · exact sg235_3_4_3
  · exact sg235_3_5_2
  · exact hp235_3_6_1.zarembaBounded

private theorem sm235_s10_a4 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact sg235_4_2_4
  · exact absurd hdisj (by decide)
  · exact sg235_4_4_2
  · exact absurd hdisj (by decide)

private theorem sm235_s10_a5 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact sg235_5_1_4
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_4_1.zarembaBounded

private theorem sm235_s10_a6 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s10_a7 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_7_1_2.zarembaBounded
  · exact hp235_7_2_1.zarembaBounded

private theorem sm235_s10_a8 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s10 {a b c : ℕ} (hs : a + b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 2 ≤ a := by omega
  have hhi : a ≤ 8 := by omega
  interval_cases a
  · exact sm235_s10_a2 (by omega) hb1 hc1 hdisj
  · exact sm235_s10_a3 (by omega) hb1 hc1 hdisj
  · exact sm235_s10_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s10_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s10_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s10_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s10_a8 (by omega) hb1 hc1 hdisj

private theorem sm235_s11_a3 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s11_a4 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_4_1_6.zarembaBounded
  · exact hp235_4_2_5.zarembaBounded
  · exact sg235_4_3_4
  · exact hp235_4_4_3.zarembaBounded
  · exact sg235_4_5_2
  · exact sg235_4_6_1

private theorem sm235_s11_a5 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_5_2_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_5_4_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s11_a6 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_6_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_4_1.zarembaBounded

private theorem sm235_s11_a7 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s11_a8 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_8_1_2.zarembaBounded
  · exact hp235_8_2_1.zarembaBounded

private theorem sm235_s11_a9 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s11 {a b c : ℕ} (hs : a + b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 9 := by omega
  interval_cases a
  · exact sm235_s11_a3 (by omega) hb1 hc1 hdisj
  · exact sm235_s11_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s11_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s11_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s11_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s11_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s11_a9 (by omega) hb1 hc1 hdisj

private theorem sm235_s12_a3 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_3_1_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_3_8_1.zarembaBounded

private theorem sm235_s12_a4 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s12_a5 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact sg235_5_1_6
  · exact hp235_5_2_5.zarembaBounded
  · exact hp235_5_3_4.zarembaBounded
  · exact hp235_5_4_3.zarembaBounded
  · exact hp235_5_5_2.zarembaBounded
  · exact hp235_5_6_1.zarembaBounded

private theorem sm235_s12_a6 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact sg235_6_2_4
  · exact absurd hdisj (by decide)
  · exact hp235_6_4_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s12_a7 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_7_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact sg235_7_4_1

private theorem sm235_s12_a8 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s12_a9 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact sg235_9_1_2
  · exact sg235_9_2_1

private theorem sm235_s12_a10 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 10 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s12 {a b c : ℕ} (hs : a + b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 10 := by omega
  interval_cases a
  · exact sm235_s12_a3 (by omega) hb1 hc1 hdisj
  · exact sm235_s12_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s12_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s12_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s12_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s12_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s12_a9 (by omega) hb1 hc1 hdisj
  · exact sm235_s12_a10 (by omega) hb1 hc1 hdisj

private theorem sm235_s13_a3 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 3 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_3_2_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_3_8_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s13_a4 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact sg235_4_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_4_8_1.zarembaBounded

private theorem sm235_s13_a5 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s13_a6 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact sg235_6_1_6
  · exact sg235_6_2_5
  · exact hp235_6_3_4.zarembaBounded
  · exact hp235_6_4_3.zarembaBounded
  · exact hp235_6_5_2.zarembaBounded
  · exact sg235_6_6_1

private theorem sm235_s13_a7 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact sg235_7_2_4
  · exact absurd hdisj (by decide)
  · exact sg235_7_4_2
  · exact absurd hdisj (by decide)

private theorem sm235_s13_a8 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_8_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact sg235_8_4_1

private theorem sm235_s13_a9 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s13_a10 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 10 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact sg235_10_1_2
  · exact sg235_10_2_1

private theorem sm235_s13_a11 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 11 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s13 {a b c : ℕ} (hs : a + b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 3 ≤ a := by omega
  have hhi : a ≤ 11 := by omega
  interval_cases a
  · exact sm235_s13_a3 (by omega) hb1 hc1 hdisj
  · exact sm235_s13_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s13_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s13_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s13_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s13_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s13_a9 (by omega) hb1 hc1 hdisj
  · exact sm235_s13_a10 (by omega) hb1 hc1 hdisj
  · exact sm235_s13_a11 (by omega) hb1 hc1 hdisj

private theorem sm235_s14_a4 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_4_2_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact sg235_4_8_2
  · exact absurd hdisj (by decide)

private theorem sm235_s14_a5 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_5_1_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_8_1.zarembaBounded

private theorem sm235_s14_a6 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s14_a7 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_7_1_6.zarembaBounded
  · exact hp235_7_2_5.zarembaBounded
  · exact hp235_7_3_4.zarembaBounded
  · exact sg235_7_4_3
  · exact sg235_7_5_2
  · exact hp235_7_6_1.zarembaBounded

private theorem sm235_s14_a8 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_8_2_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_8_4_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s14_a9 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_9_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact sg235_9_4_1

private theorem sm235_s14_a10 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 10 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s14_a11 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 11 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_11_1_2.zarembaBounded
  · exact hp235_11_2_1.zarembaBounded

private theorem sm235_s14_a12 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 12 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s14 {a b c : ℕ} (hs : a + b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 12 := by omega
  interval_cases a
  · exact sm235_s14_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s14_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s14_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s14_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s14_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s14_a9 (by omega) hb1 hc1 hdisj
  · exact sm235_s14_a10 (by omega) hb1 hc1 hdisj
  · exact sm235_s14_a11 (by omega) hb1 hc1 hdisj
  · exact sm235_s14_a12 (by omega) hb1 hc1 hdisj

private theorem sm235_s15_a4 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact sg235_4_1_10
  · exact sg235_4_2_9
  · exact hp235_4_3_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_4_8_3.zarembaBounded
  · exact sg235_4_9_2
  · exact sg235_4_10_1

private theorem sm235_s15_a5 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_5_2_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_8_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s15_a6 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_6_1_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_8_1.zarembaBounded

private theorem sm235_s15_a7 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s15_a8 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_8_1_6.zarembaBounded
  · exact hp235_8_2_5.zarembaBounded
  · exact hp235_8_3_4.zarembaBounded
  · exact hp235_8_4_3.zarembaBounded
  · exact hp235_8_5_2.zarembaBounded
  · exact sg235_8_6_1

private theorem sm235_s15_a9 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_9_2_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact sg235_9_4_2
  · exact absurd hdisj (by decide)

private theorem sm235_s15_a10 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 10 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_10_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_4_1.zarembaBounded

private theorem sm235_s15_a11 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 11 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s15_a12 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 12 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_12_1_2.zarembaBounded
  · exact hp235_12_2_1.zarembaBounded

private theorem sm235_s15_a13 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 13 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s15 {a b c : ℕ} (hs : a + b + c = 15) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 13 := by omega
  interval_cases a
  · exact sm235_s15_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a9 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a10 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a11 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a12 (by omega) hb1 hc1 hdisj
  · exact sm235_s15_a13 (by omega) hb1 hc1 hdisj

private theorem sm235_s16_a4 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 4 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_4_4_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_4_8_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s16_a5 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_5_1_10.zarembaBounded
  · exact hp235_5_2_9.zarembaBounded
  · exact hp235_5_3_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_8_3.zarembaBounded
  · exact hp235_5_9_2.zarembaBounded
  · exact hp235_5_10_1.zarembaBounded

private theorem sm235_s16_a6 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact sg235_6_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_8_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s16_a7 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_7_1_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_8_1.zarembaBounded

private theorem sm235_s16_a8 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s16_a9 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_9_1_6.zarembaBounded
  · exact hp235_9_2_5.zarembaBounded
  · exact hp235_9_3_4.zarembaBounded
  · exact hp235_9_4_3.zarembaBounded
  · exact hp235_9_5_2.zarembaBounded
  · exact hp235_9_6_1.zarembaBounded

private theorem sm235_s16_a10 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 10 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_10_2_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact sg235_10_4_2
  · exact absurd hdisj (by decide)

private theorem sm235_s16_a11 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 11 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_11_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact sg235_11_4_1

private theorem sm235_s16_a12 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 12 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s16_a13 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 13 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact sg235_13_1_2
  · exact sg235_13_2_1

private theorem sm235_s16_a14 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 14 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s16 {a b c : ℕ} (hs : a + b + c = 16) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 4 ≤ a := by omega
  have hhi : a ≤ 14 := by omega
  interval_cases a
  · exact sm235_s16_a4 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a9 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a10 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a11 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a12 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a13 (by omega) hb1 hc1 hdisj
  · exact sm235_s16_a14 (by omega) hb1 hc1 hdisj

private theorem sm235_s17_a5 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_4_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_8_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s17_a6 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_6_1_10.zarembaBounded
  · exact hp235_6_2_9.zarembaBounded
  · exact hp235_6_3_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_8_3.zarembaBounded
  · exact sg235_6_9_2
  · exact hp235_6_10_1.zarembaBounded

private theorem sm235_s17_a7 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact sg235_7_2_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_8_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s17_a8 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact sg235_8_1_8
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_8_1.zarembaBounded

private theorem sm235_s17_a9 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s17_a10 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 10 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_10_1_6.zarembaBounded
  · exact hp235_10_2_5.zarembaBounded
  · exact hp235_10_3_4.zarembaBounded
  · exact hp235_10_4_3.zarembaBounded
  · exact hp235_10_5_2.zarembaBounded
  · exact hp235_10_6_1.zarembaBounded

private theorem sm235_s17_a11 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 11 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_11_2_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_11_4_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s17_a12 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 12 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_12_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_1.zarembaBounded

private theorem sm235_s17_a13 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 13 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s17_a14 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 14 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact sg235_14_1_2
  · exact hp235_14_2_1.zarembaBounded

private theorem sm235_s17_a15 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 15 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s17 {a b c : ℕ} (hs : a + b + c = 17) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 15 := by omega
  interval_cases a
  · exact sm235_s17_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a9 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a10 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a11 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a12 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a13 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a14 (by omega) hb1 hc1 hdisj
  · exact sm235_s17_a15 (by omega) hb1 hc1 hdisj

private theorem sm235_s18_a5 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_5_1_12.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_4_9.zarembaBounded
  · exact hp235_5_5_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_8_5.zarembaBounded
  · exact hp235_5_9_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_5_12_1.zarembaBounded

private theorem sm235_s18_a6 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_4_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_8_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s18_a7 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_7_1_10.zarembaBounded
  · exact hp235_7_2_9.zarembaBounded
  · exact hp235_7_3_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_8_3.zarembaBounded
  · exact hp235_7_9_2.zarembaBounded
  · exact hp235_7_10_1.zarembaBounded

private theorem sm235_s18_a8 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_8_2_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_8_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s18_a9 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_9_1_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_8_1.zarembaBounded

private theorem sm235_s18_a10 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 10 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s18_a11 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 11 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_11_1_6.zarembaBounded
  · exact hp235_11_2_5.zarembaBounded
  · exact hp235_11_3_4.zarembaBounded
  · exact hp235_11_4_3.zarembaBounded
  · exact hp235_11_5_2.zarembaBounded
  · exact hp235_11_6_1.zarembaBounded

private theorem sm235_s18_a12 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 12 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_12_2_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_12_4_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s18_a13 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 13 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_13_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_1.zarembaBounded

private theorem sm235_s18_a14 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 14 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s18_a15 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 15 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact sg235_15_1_2
  · exact sg235_15_2_1

private theorem sm235_s18_a16 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 16 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s18 {a b c : ℕ} (hs : a + b + c = 18) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 16 := by omega
  interval_cases a
  · exact sm235_s18_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a9 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a10 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a11 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a12 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a13 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a14 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a15 (by omega) hb1 hc1 hdisj
  · exact sm235_s18_a16 (by omega) hb1 hc1 hdisj

private theorem sm235_s19_a5 {b c : ℕ} (hbc : b + c = 14) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 5 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 14 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 13 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_5_2_12.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_5_4_10.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_5_6_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_5_8_6.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_5_10_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_5_12_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s19_a6 {b c : ℕ} (hbc : b + c = 13) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 6 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 13 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 12 := by omega
  interval_cases b
  · exact hp235_6_1_12.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_4_9.zarembaBounded
  · exact hp235_6_5_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_8_5.zarembaBounded
  · exact hp235_6_9_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_6_12_1.zarembaBounded

private theorem sm235_s19_a7 {b c : ℕ} (hbc : b + c = 12) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 7 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 12 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 11 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_4_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_7_8_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s19_a8 {b c : ℕ} (hbc : b + c = 11) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 8 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 11 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 10 := by omega
  interval_cases b
  · exact hp235_8_1_10.zarembaBounded
  · exact hp235_8_2_9.zarembaBounded
  · exact hp235_8_3_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_8_8_3.zarembaBounded
  · exact hp235_8_9_2.zarembaBounded
  · exact hp235_8_10_1.zarembaBounded

private theorem sm235_s19_a9 {b c : ℕ} (hbc : b + c = 10) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 9 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 10 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 9 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_9_2_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_9_8_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s19_a10 {b c : ℕ} (hbc : b + c = 9) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 10 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 9 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 8 := by omega
  interval_cases b
  · exact hp235_10_1_8.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_10_8_1.zarembaBounded

private theorem sm235_s19_a11 {b c : ℕ} (hbc : b + c = 8) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 11 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 8 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 7 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s19_a12 {b c : ℕ} (hbc : b + c = 7) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 12 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 7 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 6 := by omega
  interval_cases b
  · exact hp235_12_1_6.zarembaBounded
  · exact hp235_12_2_5.zarembaBounded
  · exact hp235_12_3_4.zarembaBounded
  · exact hp235_12_4_3.zarembaBounded
  · exact hp235_12_5_2.zarembaBounded
  · exact hp235_12_6_1.zarembaBounded

private theorem sm235_s19_a13 {b c : ℕ} (hbc : b + c = 6) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 13 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 6 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 5 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact hp235_13_2_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact hp235_13_4_2.zarembaBounded
  · exact absurd hdisj (by decide)

private theorem sm235_s19_a14 {b c : ℕ} (hbc : b + c = 5) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 14 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 5 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 4 := by omega
  interval_cases b
  · exact hp235_14_1_4.zarembaBounded
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact hp235_14_4_1.zarembaBounded

private theorem sm235_s19_a15 {b c : ℕ} (hbc : b + c = 4) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 15 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 4 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 3 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)
  · exact absurd hdisj (by decide)

private theorem sm235_s19_a16 {b c : ℕ} (hbc : b + c = 3) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 16 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 3 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 2 := by omega
  interval_cases b
  · exact hp235_16_1_2.zarembaBounded
  · exact sg235_16_2_1

private theorem sm235_s19_a17 {b c : ℕ} (hbc : b + c = 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ 17 * 3 ^ b * 5 ^ c) 4 := by
  have hc_eq : c = 2 - b := by omega
  rw [hc_eq] at hdisj ⊢
  have hhi : b ≤ 1 := by omega
  interval_cases b
  · exact absurd hdisj (by decide)

private theorem sm235_s19 {a b c : ℕ} (hs : a + b + c = 19) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  have hlo : 5 ≤ a := by omega
  have hhi : a ≤ 17 := by omega
  interval_cases a
  · exact sm235_s19_a5 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a6 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a7 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a8 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a9 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a10 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a11 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a12 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a13 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a14 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a15 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a16 (by omega) hb1 hc1 hdisj
  · exact sm235_s19_a17 (by omega) hb1 hc1 hdisj

/-- **Unconditional Three-Parameter `5`-Smooth Cone `4`-Zaremba Theorem**: for all `a, b, c : ℕ`
with `1 ≤ a + b + c`, `b + c ≤ 2 * a + 4`, and `b &&& c = 0`,
`ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4` holds whenever `(a, b, c)` is not one of the three
classical Hensley counterexamples `(1, 1, 0)` (`6`), `(1, 3, 0)` (`54`), or `(1, 1, 2)` (`150`)
(improving Shulga *Bull. London Math. Soc.* 2024, Theorem 1.2 from radical bound `29` to `4`). -/
theorem zarembaBounded_five_smooth_cone_four {a b c : ℕ}
    (habc : 1 ≤ a + b + c) (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0)
    (hne6 : ¬ (a = 1 ∧ b = 1 ∧ c = 0))
    (hne54 : ¬ (a = 1 ∧ b = 3 ∧ c = 0))
    (hne150 : ¬ (a = 1 ∧ b = 1 ∧ c = 2)) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 := by
  by_cases hc0 : c = 0
  · subst hc0
    have hz := zarembaBounded_two_pow_mul_three_pow_four_cone (a := a) (b := b)
      (by omega) (by omega) (fun ⟨h1, h2⟩ => hne6 ⟨h1, h2, rfl⟩) (fun ⟨h1, h2⟩ => hne54 ⟨h1, h2, rfl⟩)
    simpa using hz
  · by_cases hb0 : b = 0
    · subst hb0
      have hz := zarembaBounded_two_pow_mul_five_pow_four_cone (a := a) (c := c) (by omega) (by omega)
      simpa using hz
    · have hb1 : 1 ≤ b := by omega
      have hc1 : 1 ≤ c := by omega
      by_cases ha2 : 2 ≤ a
      · by_cases hs20 : 20 ≤ a + b + c
        · exact (halfPair4_cone235_ge20 ha2 hcone hdisj hs20).zarembaBounded
        · have hs_ge : 4 ≤ a + b + c := by omega
          set s : ℕ := a + b + c with hs_def
          interval_cases s
          · exact sm235_s4 hs_def.symm hb1 hc1 hcone hdisj hne150
          · exact sm235_s5 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s6 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s7 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s8 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s9 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s10 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s11 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s12 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s13 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s14 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s15 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s16 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s17 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s18 hs_def.symm hb1 hc1 hcone hdisj
          · exact sm235_s19 hs_def.symm hb1 hc1 hcone hdisj
      · have hs_ge : 2 ≤ a + b + c := by omega
        have hs_le : a + b + c ≤ 7 := by omega
        set s : ℕ := a + b + c with hs_def
        interval_cases s
        · exact sm235_s2 hs_def.symm hb1 hc1 hcone hdisj
        · exact sm235_s3 hs_def.symm hb1 hc1 hcone hdisj
        · exact sm235_s4 hs_def.symm hb1 hc1 hcone hdisj hne150
        · exact sm235_s5 hs_def.symm hb1 hc1 hcone hdisj
        · exact sm235_s6 hs_def.symm hb1 hc1 hcone hdisj
        · exact sm235_s7 hs_def.symm hb1 hc1 hcone hdisj

end TruthMines.Results.ZarembaFourPowers
