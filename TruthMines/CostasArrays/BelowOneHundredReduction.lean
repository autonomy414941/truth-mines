import Mathlib.Tactic.NormNum.Prime
import TruthMines.CostasArrays.WelchAndGolombConstructions

/-!
# Pure-Kernel Certification of All Solved Costas Orders `≤ 100` and Exact Eighteen-Order Reduction

Combining our general finite-field theorems from `WelchAndGolombConstructions.lean`
(`exists_costasPermutation_prime_sub_one`, `exists_costasPermutation_prime_sub_two`, and
`exists_costasPermutation_prime_pow_sub_two`, which handle `57` of the `82` solved orders
`1 ≤ n ≤ 100` directly by prime / prime-power algebra) with Chang's half-triangle soundness
theorem (`exists_costasPermutation_of_checkCostasList`) on the remaining `25` emergent,
corner-extended, and Rickard orders, this module proves in pure kernel (`0 native_decide`):

1. `exists_costasPermutation_below_firstOpenThreshold`: every order `1 ≤ n < 32` unconditionally
   admits a Costas array (`n = 32` is the sharp smallest open order).
2. `costas_below_oneHundred_iff_openEighteen`: existence of Costas arrays for all `1 ≤ n ≤ 100`
   is equivalent without weakening to existence on the `18`-element set
   `OpenOrdersBelowOneHundred` (`{32, 33, 43, 48, 49, 54, 63, 73, 74, 83, 84, 85, 89, 90, 91, 92, 93, 97}`).
-/

namespace TruthMines.CostasArrays

set_option autoImplicit false
set_option relaxedAutoImplicit false

private theorem residual_costas_eight : ∃ f : Fin 8 → Fin 8, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [1, 5, 2, 7, 6, 4, 0, 3]) (by decide)

private theorem residual_costas_thirteen : ∃ f : Fin 13 → Fin 13, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [12, 0, 1, 3, 7, 2, 5, 11, 10, 8, 4, 9, 6]) (by decide)

private theorem residual_costas_nineteen : ∃ f : Fin 19 → Fin 19, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [7, 15, 12, 6, 13, 8, 17, 16, 14, 10, 2, 5, 11, 4, 9, 0, 1, 3, 18]) (by decide)

private theorem residual_costas_twenty : ∃ f : Fin 20 → Fin 20, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [6, 12, 15, 16, 18, 4, 14, 19, 9, 8, 1, 5, 3, 10, 2, 11, 0, 17, 13, 7]) (by decide)

private theorem residual_costas_twentyFour : ∃ f : Fin 24 → Fin 24, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [15, 13, 23, 5, 4, 17, 8, 14, 21, 9, 10, 19, 11, 22, 16, 18, 7, 3, 0, 12, 2, 6, 1, 20]) (by decide)

private theorem residual_costas_twentySix : ∃ f : Fin 26 → Fin 26, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [1, 5, 13, 0, 3, 9, 21, 16, 6, 15, 4, 11, 25, 24, 22, 18, 10, 23, 20, 14, 2, 7, 17, 8, 19, 12]) (by decide)

private theorem residual_costas_thirtyOne : ∃ f : Fin 31 → Fin 31, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [0, 27, 19, 26, 16, 17, 20, 29, 25, 13, 8, 24, 10, 30, 28, 22, 4, 12, 5, 15, 14, 11, 2, 6, 18, 23, 7, 21, 1, 3, 9]) (by decide)

private theorem residual_costas_thirtyFour : ∃ f : Fin 34 → Fin 34, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [1, 5, 13, 29, 24, 14, 31, 28, 22, 10, 23, 12, 27, 20, 6, 15, 33, 32, 30, 26, 18, 2, 7, 17, 0, 3, 9, 21, 8, 19, 4, 11, 25, 16]) (by decide)

private theorem residual_costas_thirtySeven : ∃ f : Fin 37 → Fin 37, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [25, 30, 34, 12, 28, 7, 33, 5, 22, 32, 13, 11, 3, 10, 21, 27, 35, 23, 36, 29, 24, 14, 8, 17, 20, 0, 31, 15, 4, 19, 1, 26, 9, 6, 2, 16, 18]) (by decide)

private theorem residual_costas_thirtyEight : ∃ f : Fin 38 → Fin 38, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [37, 18, 23, 8, 5, 28, 15, 21, 24, 17, 35, 2, 30, 19, 36, 16, 27, 31, 1, 25, 20, 29, 4, 12, 11, 13, 3, 34, 6, 7, 33, 9, 22, 14, 10, 32, 26, 0]) (by decide)

private theorem residual_costas_fortyFour : ∃ f : Fin 44 → Fin 44, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [32, 36, 10, 25, 7, 40, 39, 6, 41, 22, 24, 30, 1, 2, 20, 23, 15, 5, 28, 42, 12, 38, 17, 3, 34, 29, 26, 14, 35, 8, 16, 9, 19, 13, 18, 27, 11, 33, 31, 43, 21, 4, 0, 37]) (by decide)

private theorem residual_costas_fifty : ∃ f : Fin 50 → Fin 50, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [1, 5, 13, 29, 8, 19, 41, 32, 14, 31, 12, 27, 4, 11, 25, 0, 3, 9, 21, 45, 40, 30, 10, 23, 49, 48, 46, 42, 34, 18, 39, 28, 6, 15, 33, 16, 35, 20, 43, 36, 22, 47, 44, 38, 26, 2, 7, 17, 37, 24]) (by decide)

private theorem residual_costas_fiftyThree : ∃ f : Fin 53 → Fin 53, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [23, 47, 42, 32, 12, 25, 51, 50, 48, 44, 36, 20, 41, 30, 8, 17, 35, 18, 37, 22, 45, 38, 24, 49, 46, 40, 28, 4, 9, 19, 39, 26, 0, 1, 3, 7, 15, 31, 10, 21, 43, 34, 16, 33, 14, 29, 6, 13, 27, 2, 5, 11, 52]) (by decide)

private theorem residual_costas_fiftyFive : ∃ f : Fin 55 → Fin 55, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [40, 6, 45, 24, 10, 28, 1, 41, 52, 17, 4, 50, 44, 16, 14, 22, 13, 9, 35, 30, 42, 46, 15, 36, 3, 53, 38, 54, 5, 39, 19, 51, 48, 37, 43, 18, 23, 33, 26, 29, 0, 7, 20, 34, 12, 2, 21, 49, 32, 47, 11, 31, 8, 25, 27]) (by decide)

private theorem residual_costas_fiftySix : ∃ f : Fin 56 → Fin 56, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [1, 5, 13, 29, 2, 7, 17, 37, 18, 39, 22, 47, 38, 20, 43, 30, 4, 11, 25, 53, 50, 44, 32, 8, 19, 41, 26, 55, 54, 52, 48, 40, 24, 51, 46, 36, 16, 35, 14, 31, 6, 15, 33, 10, 23, 49, 42, 28, 0, 3, 9, 21, 45, 34, 12, 27]) (by decide)

private theorem residual_costas_sixtyOne : ∃ f : Fin 61 → Fin 61, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [60, 22, 58, 10, 45, 12, 54, 8, 21, 39, 28, 11, 25, 1, 46, 49, 17, 2, 43, 20, 16, 13, 57, 4, 23, 44, 51, 55, 3, 59, 30, 42, 36, 37, 35, 19, 5, 0, 24, 32, 41, 6, 33, 53, 27, 29, 52, 18, 9, 31, 47, 34, 26, 14, 40, 15, 48, 38, 7, 50, 56]) (by decide)

private theorem residual_costas_sixtyFour : ∃ f : Fin 64 → Fin 64, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [1, 5, 13, 29, 61, 58, 52, 40, 16, 35, 6, 15, 33, 2, 7, 17, 37, 10, 23, 49, 34, 4, 11, 25, 53, 42, 20, 43, 22, 47, 30, 63, 62, 60, 56, 48, 32, 0, 3, 9, 21, 45, 26, 55, 46, 28, 59, 54, 44, 24, 51, 38, 12, 27, 57, 50, 36, 8, 19, 41, 18, 39, 14, 31]) (by decide)

private theorem residual_costas_sixtySeven : ∃ f : Fin 67 → Fin 67, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [57, 41, 63, 46, 54, 61, 16, 45, 11, 9, 52, 8, 60, 28, 25, 20, 6, 36, 59, 64, 15, 39, 48, 62, 26, 14, 24, 44, 13, 53, 38, 65, 55, 66, 40, 56, 17, 49, 30, 21, 34, 1, 58, 50, 27, 7, 3, 51, 22, 37, 43, 47, 10, 29, 4, 32, 35, 0, 42, 18, 12, 5, 23, 2, 19, 31, 33]) (by decide)

private theorem residual_costas_sixtyEight : ∃ f : Fin 68 → Fin 68, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [36, 15, 41, 1, 29, 3, 65, 30, 45, 11, 54, 51, 57, 20, 34, 61, 47, 19, 32, 44, 52, 42, 49, 26, 17, 0, 46, 48, 28, 39, 60, 12, 6, 5, 37, 4, 13, 23, 43, 24, 53, 38, 16, 56, 40, 64, 35, 58, 7, 25, 14, 59, 63, 10, 8, 33, 67, 55, 50, 66, 62, 31, 18, 21, 22, 27, 9, 2]) (by decide)

private theorem residual_costas_seventyFive : ∃ f : Fin 75 → Fin 75, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [49, 16, 6, 22, 54, 11, 2, 72, 68, 14, 62, 5, 28, 34, 9, 38, 1, 50, 64, 29, 44, 56, 3, 65, 27, 25, 43, 24, 12, 19, 61, 58, 66, 45, 13, 73, 47, 74, 15, 48, 70, 63, 67, 26, 20, 33, 53, 36, 39, 0, 17, 71, 60, 46, 4, 69, 21, 59, 31, 57, 52, 30, 10, 41, 18, 23, 32, 42, 8, 55, 40, 51, 7, 35, 37]) (by decide)

private theorem residual_costas_seventySix : ∃ f : Fin 76 → Fin 76, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [73, 69, 66, 45, 47, 29, 20, 50, 75, 5, 55, 23, 11, 9, 71, 10, 17, 58, 64, 8, 24, 25, 28, 4, 18, 44, 27, 51, 41, 56, 68, 54, 16, 15, 19, 12, 60, 37, 2, 72, 52, 39, 3, 34, 70, 65, 36, 59, 1, 46, 57, 31, 40, 61, 42, 74, 30, 49, 62, 13, 7, 35, 53, 26, 63, 32, 21, 6, 33, 43, 48, 14, 67, 22, 0, 38]) (by decide)

private theorem residual_costas_eighty : ∃ f : Fin 80 → Fin 80, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [1, 5, 13, 29, 61, 42, 4, 11, 25, 53, 26, 55, 30, 63, 46, 12, 27, 57, 34, 71, 62, 44, 8, 19, 41, 2, 7, 17, 37, 77, 74, 68, 56, 32, 67, 54, 28, 59, 38, 79, 78, 76, 72, 64, 48, 16, 35, 73, 66, 52, 24, 51, 22, 47, 14, 31, 65, 50, 20, 43, 6, 15, 33, 69, 58, 36, 75, 70, 60, 40, 0, 3, 9, 21, 45, 10, 23, 49, 18, 39]) (by decide)

private theorem residual_costas_eightySix : ∃ f : Fin 86 → Fin 86, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [27, 81, 30, 72, 48, 45, 52, 56, 21, 16, 77, 41, 58, 28, 7, 6, 66, 57, 8, 4, 47, 40, 23, 74, 9, 17, 61, 5, 51, 10, 65, 36, 39, 49, 82, 69, 80, 85, 42, 43, 59, 20, 68, 15, 53, 78, 14, 71, 55, 83, 63, 37, 35, 75, 50, 32, 46, 64, 2, 29, 70, 11, 76, 38, 60, 62, 54, 84, 73, 19, 13, 26, 12, 18, 33, 1, 22, 34, 24, 44, 25, 3, 79, 0, 31, 67]) (by decide)

private theorem residual_costas_ninetyFour : ∃ f : Fin 94 → Fin 94, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [41, 60, 28, 6, 10, 54, 30, 11, 73, 72, 13, 46, 93, 9, 79, 85, 43, 89, 34, 83, 47, 20, 76, 18, 35, 29, 57, 39, 24, 8, 74, 65, 81, 77, 26, 5, 58, 4, 88, 49, 80, 19, 21, 36, 44, 71, 33, 42, 82, 45, 1, 66, 2, 38, 48, 31, 56, 70, 62, 84, 59, 14, 90, 91, 78, 64, 53, 92, 69, 23, 52, 63, 61, 68, 86, 16, 37, 50, 15, 12, 67, 87, 25, 55, 27, 32, 22, 17, 40, 7, 0, 3, 51, 75]) (by decide)

private theorem residual_costas_ninetyEight : ∃ f : Fin 98 → Fin 98, IsCostasPermutation f :=
  exists_costasPermutation_of_checkCostasList (xs := [1, 5, 13, 29, 61, 24, 51, 4, 11, 25, 53, 8, 19, 41, 85, 72, 46, 95, 92, 86, 74, 50, 2, 7, 17, 37, 77, 56, 14, 31, 65, 32, 67, 36, 75, 52, 6, 15, 33, 69, 40, 83, 68, 38, 79, 60, 22, 47, 97, 96, 94, 90, 82, 66, 34, 71, 44, 91, 84, 70, 42, 87, 76, 54, 10, 23, 49, 0, 3, 9, 21, 45, 93, 88, 78, 58, 18, 39, 81, 64, 30, 63, 28, 59, 20, 43, 89, 80, 62, 26, 55, 12, 27, 57, 16, 35, 73, 48]) (by decide)

/-- Every order `1 ≤ n ≤ 100` outside `OpenOrdersBelowOneHundred` admits a pure-kernel verified
Costas permutation. -/
theorem exists_costasPermutation_of_le_oneHundred {n : ℕ}
    (hlo : 1 ≤ n) (hhi : n ≤ 100) (hnot : n ∉ OpenOrdersBelowOneHundred) :
    ∃ f : Fin n → Fin n, IsCostasPermutation f := by
  interval_cases n
  · simpa using exists_costasPermutation_prime_sub_one (p := 2) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_one (p := 3) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_two (p := 5) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 5) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_two (p := 7) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 7) (by norm_num)
  · obtain ⟨f, hf, _⟩ := exists_costasPermutation_prime_pow_sub_two (p := 3) (r := 2) (by norm_num) (by omega) (by norm_num); exact ⟨f, hf⟩
  · exact residual_costas_eight
  · simpa using exists_costasPermutation_prime_sub_two (p := 11) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 11) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_two (p := 13) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 13) (by norm_num)
  · exact residual_costas_thirteen
  · obtain ⟨f, hf, _⟩ := exists_costasPermutation_prime_pow_sub_two (p := 2) (r := 4) (by norm_num) (by omega) (by norm_num); exact ⟨f, hf⟩
  · simpa using exists_costasPermutation_prime_sub_two (p := 17) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 17) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_two (p := 19) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 19) (by norm_num)
  · exact residual_costas_nineteen
  · exact residual_costas_twenty
  · simpa using exists_costasPermutation_prime_sub_two (p := 23) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 23) (by norm_num)
  · obtain ⟨f, hf, _⟩ := exists_costasPermutation_prime_pow_sub_two (p := 5) (r := 2) (by norm_num) (by omega) (by norm_num); exact ⟨f, hf⟩
  · exact residual_costas_twentyFour
  · obtain ⟨f, hf, _⟩ := exists_costasPermutation_prime_pow_sub_two (p := 3) (r := 3) (by norm_num) (by omega) (by norm_num); exact ⟨f, hf⟩
  · exact residual_costas_twentySix
  · simpa using exists_costasPermutation_prime_sub_two (p := 29) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 29) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_two (p := 31) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 31) (by norm_num)
  · exact residual_costas_thirtyOne
  · exact absurd (by decide : 32 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 33 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_thirtyFour
  · simpa using exists_costasPermutation_prime_sub_two (p := 37) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 37) (by norm_num)
  · exact residual_costas_thirtySeven
  · exact residual_costas_thirtyEight
  · simpa using exists_costasPermutation_prime_sub_two (p := 41) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 41) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_two (p := 43) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 43) (by norm_num)
  · exact absurd (by decide : 43 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_fortyFour
  · simpa using exists_costasPermutation_prime_sub_two (p := 47) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 47) (by norm_num)
  · obtain ⟨f, hf, _⟩ := exists_costasPermutation_prime_pow_sub_two (p := 7) (r := 2) (by norm_num) (by omega) (by norm_num); exact ⟨f, hf⟩
  · exact absurd (by decide : 48 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 49 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_fifty
  · simpa using exists_costasPermutation_prime_sub_two (p := 53) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 53) (by norm_num)
  · exact residual_costas_fiftyThree
  · exact absurd (by decide : 54 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_fiftyFive
  · exact residual_costas_fiftySix
  · simpa using exists_costasPermutation_prime_sub_two (p := 59) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 59) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_two (p := 61) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 61) (by norm_num)
  · exact residual_costas_sixtyOne
  · obtain ⟨f, hf, _⟩ := exists_costasPermutation_prime_pow_sub_two (p := 2) (r := 6) (by norm_num) (by omega) (by norm_num); exact ⟨f, hf⟩
  · exact absurd (by decide : 63 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_sixtyFour
  · simpa using exists_costasPermutation_prime_sub_two (p := 67) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 67) (by norm_num)
  · exact residual_costas_sixtySeven
  · exact residual_costas_sixtyEight
  · simpa using exists_costasPermutation_prime_sub_two (p := 71) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 71) (by norm_num)
  · simpa using exists_costasPermutation_prime_sub_two (p := 73) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 73) (by norm_num)
  · exact absurd (by decide : 73 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 74 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_seventyFive
  · exact residual_costas_seventySix
  · simpa using exists_costasPermutation_prime_sub_two (p := 79) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 79) (by norm_num)
  · obtain ⟨f, hf, _⟩ := exists_costasPermutation_prime_pow_sub_two (p := 3) (r := 4) (by norm_num) (by omega) (by norm_num); exact ⟨f, hf⟩
  · exact residual_costas_eighty
  · simpa using exists_costasPermutation_prime_sub_two (p := 83) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 83) (by norm_num)
  · exact absurd (by decide : 83 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 84 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 85 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_eightySix
  · simpa using exists_costasPermutation_prime_sub_two (p := 89) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 89) (by norm_num)
  · exact absurd (by decide : 89 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 90 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 91 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 92 ∈ OpenOrdersBelowOneHundred) hnot
  · exact absurd (by decide : 93 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_ninetyFour
  · simpa using exists_costasPermutation_prime_sub_two (p := 97) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 97) (by norm_num)
  · exact absurd (by decide : 97 ∈ OpenOrdersBelowOneHundred) hnot
  · exact residual_costas_ninetyEight
  · simpa using exists_costasPermutation_prime_sub_two (p := 101) (by norm_num) (by omega)
  · simpa using exists_costasPermutation_prime_sub_one (p := 101) (by norm_num)

/-- **Complete Unconditional Resolution Below the First Open Order `32`**: every positive integer
order `1 ≤ n < 32` admits a Costas array. -/
theorem exists_costasPermutation_below_firstOpenThreshold {n : ℕ}
    (hlo : 1 ≤ n) (hlt : n < 32) :
    ∃ f : Fin n → Fin n, IsCostasPermutation f := by
  apply exists_costasPermutation_of_le_oneHundred hlo (by omega)
  intro hmem
  have hbounds := openOrdersBelowOneHundred_card_and_min.2.2.2 n hmem
  omega

/-- **Exact Non-Weakening Below-`100` Equivalence**: existence of Costas arrays for all orders
`1 ≤ n ≤ 100` is logically equivalent to existence on the `18` open orders in
`OpenOrdersBelowOneHundred`. -/
theorem costas_below_oneHundred_iff_openEighteen :
    (∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ f : Fin n → Fin n, IsCostasPermutation f) ↔
      (∀ n ∈ OpenOrdersBelowOneHundred, ∃ f : Fin n → Fin n, IsCostasPermutation f) := by
  constructor
  · intro hall n hn
    have hb := openOrdersBelowOneHundred_card_and_min.2.2.2 n hn
    exact hall n (by omega) hb.2
  · intro hopen n hlo hhi
    by_cases hmem : n ∈ OpenOrdersBelowOneHundred
    · exact hopen n hmem
    · exact exists_costasPermutation_of_le_oneHundred hlo hhi hmem

end TruthMines.CostasArrays
