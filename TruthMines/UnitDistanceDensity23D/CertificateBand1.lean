import TruthMines.UnitDistanceDensity23D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 1 of 10 for `ℝ²³` (`[32768, 1060382] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

def band1Start : Nat := 32768
def band1End : Nat := 1060382

private def band1Part1 : List Nat := [58586, 50430, 41983, 34630, 28654, 23913, 20170, 17208, 14836, 12938, 11371, 10140, 9049, 8132, 7353, 6801, 6207, 5692, 5243, 4848, 4660, 4329, 4034, 3770, 3533, 3320, 3127, 2951, 2791, 2857, 2701, 2559, 2428, 2308, 2197, 2095, 2000, 1912, 1830, 1753, 1682, 1615, 1553, 1494, 1439, 1608, 1543, 1481, 1423, 1369, 1318, 1270, 1225, 1182, 1142, 1104, 1068, 1033, 1000, 969, 940, 911, 885, 859, 834, 811, 788, 767, 746, 726, 707, 689, 672, 655, 639, 623, 608, 594, 723, 702, 683, 663, 645, 627]
private def band1Part2 : List Nat := [611, 594, 579, 564, 549, 536, 522, 509, 497, 485, 473, 462, 451, 441, 431, 421, 412, 403, 394, 385, 377, 369, 361, 353, 346, 339, 332, 325, 319, 312, 306, 300, 294, 289, 283, 278, 272, 267, 262, 257, 253, 248, 243, 239, 235, 231, 226, 222, 219, 215, 211, 207, 204, 200, 197, 194, 190, 187, 184, 181, 178, 175, 172, 169, 167, 164, 161, 159, 156, 154, 151, 149, 147, 144, 142, 140, 138, 136, 134, 132, 130, 128, 126, 124, 122]
private def band1Part3 : List Nat := [120, 118, 117, 115, 113, 112, 110, 108, 107, 105, 104, 102, 101, 99, 98, 97, 95, 94, 93, 91, 90, 89, 88, 86, 85, 84, 83, 82, 81, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 68, 67, 66, 65, 64, 63, 62, 62, 61, 60, 59, 58, 58, 57, 75, 73, 72, 71, 70, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 52, 51, 50, 49, 48, 47, 47, 46]
private def band1Part4 : List Nat := [45, 44, 44, 43, 42, 42, 41, 40, 40, 39, 38, 38, 37, 37, 36, 35, 35, 34, 34, 33, 33, 32, 32, 31, 31, 30, 30, 29, 29, 28, 28, 27, 27, 27, 26, 26, 25, 25, 25, 24, 24, 24, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 20, 19, 19, 19, 18, 18, 18, 18, 17, 17, 17, 16, 16, 16, 16, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 12, 12]
private def band1Part5 : List Nat := [12, 12, 12, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3]
private def band1Part6 : List Nat := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def band1Part7 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def band1Part8 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2]
private def band1Part9 : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5]
private def band1Part10 : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16]

def band1Widths : List Nat :=
  band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7 ++ band1Part8 ++ band1Part9 ++ band1Part10

private theorem band1_part1_ok :
    checkBandChain23D cert23D 32768 991476 band1Part1 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part2_ok :
    checkBandChain23D cert23D 991476 1039364 band1Part2 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part3_ok :
    checkBandChain23D cert23D 1039364 1052144 band1Part3 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part4_ok :
    checkBandChain23D cert23D 1052144 1056390 band1Part4 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part5_ok :
    checkBandChain23D cert23D 1056390 1057552 band1Part5 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part6_ok :
    checkBandChain23D cert23D 1057552 1057902 band1Part6 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part7_ok :
    checkBandChain23D cert23D 1057902 1058072 band1Part7 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part8_ok :
    checkBandChain23D cert23D 1058072 1058256 band1Part8 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part9_ok :
    checkBandChain23D cert23D 1058256 1058754 band1Part9 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band1_part10_ok :
    checkBandChain23D cert23D 1058754 1060382 band1Part10 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

theorem band1_ok :
    checkBandChain23D cert23D band1Start band1End band1Widths = true :=
  (checkBandChain23D_append cert23D 32768 1058754 1060382 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7 ++ band1Part8 ++ band1Part9) band1Part10 (checkBandChain23D_append cert23D 32768 1058256 1058754 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7 ++ band1Part8) band1Part9 (checkBandChain23D_append cert23D 32768 1058072 1058256 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7) band1Part8 (checkBandChain23D_append cert23D 32768 1057902 1058072 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6) band1Part7 (checkBandChain23D_append cert23D 32768 1057552 1057902 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5) band1Part6 (checkBandChain23D_append cert23D 32768 1056390 1057552 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4) band1Part5 (checkBandChain23D_append cert23D 32768 1052144 1056390 (band1Part1 ++ band1Part2 ++ band1Part3) band1Part4 (checkBandChain23D_append cert23D 32768 1039364 1052144 (band1Part1 ++ band1Part2) band1Part3 (checkBandChain23D_append cert23D 32768 991476 1039364 (band1Part1) band1Part2 band1_part1_ok band1_part2_ok) band1_part3_ok) band1_part4_ok) band1_part5_ok) band1_part6_ok) band1_part7_ok) band1_part8_ok) band1_part9_ok) band1_part10_ok)

end TruthMines.UnitDistanceDensity23D
