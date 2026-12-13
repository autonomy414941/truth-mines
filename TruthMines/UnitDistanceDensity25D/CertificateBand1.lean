import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 1 of 10 for `ℝ²⁵` (`[32768, 1129172] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band1Start : Nat := 32768
def band1End : Nat := 1129172

private def band1Part1 : List Nat := [46119, 42630, 37932, 33028, 28487, 24531, 21213, 18435, 16135, 14223, 12633, 11285, 10150, 9193, 8369, 7641, 7021, 6522, 6032, 5600, 5213, 4867, 4645, 4360, 4102, 3867, 3655, 3458, 3280, 3115, 2967, 2951, 2812, 2683, 2564, 2453, 2351, 2252, 2166, 2082, 2005, 1929, 1860, 1793, 2038, 1835, 1771, 1708, 1651, 1595, 1813, 1745, 1684, 1620, 1566, 1513, 1462, 1411, 1366, 1326, 1282, 1244, 1209, 1172, 1139, 1107, 1075, 1048, 1196, 1157]
private def band1Part2 : List Nat := [1123, 1093, 1059, 1030, 1002, 974, 946, 922, 899, 876, 854, 831, 812, 791, 773, 755, 737, 722, 705, 688, 674, 660, 647, 633, 620, 607, 594, 581, 571, 558, 548, 538, 529, 517, 507, 498, 488, 481, 472, 463, 457, 448, 553, 539, 528, 518, 507, 497, 487, 476, 466, 459, 449, 442, 432, 425, 418, 408, 401, 394, 388, 381, 374, 367, 361, 354, 350, 343, 337, 333]
private def band1Part3 : List Nat := [327, 320, 316, 310, 306, 302, 296, 292, 288, 282, 278, 274, 270, 267, 263, 259, 255, 251, 248, 244, 240, 237, 233, 230, 226, 224, 221, 217, 214, 212, 209, 207, 203, 200, 198, 195, 193, 190, 188, 185, 183, 180, 178, 177, 174, 172, 169, 167, 166, 164, 161, 159, 158, 156, 153, 152, 150, 149, 147, 144, 143, 141, 140, 138, 137, 135, 134, 132, 131, 129, 128]
private def band1Part4 : List Nat := [127, 125, 124, 122, 121, 119, 118, 117, 115, 114, 112, 111, 111, 110, 108, 107, 106, 104, 104, 103, 102, 100, 99, 99, 97, 96, 95, 95, 94, 92, 91, 91, 90, 88, 88, 87, 86, 84, 84, 83, 83, 82, 81, 81, 79, 78, 78, 77, 77, 76, 74, 74, 73, 73, 72, 71, 71, 69, 69, 68, 68, 67, 67, 66, 66, 65, 65, 85, 83, 83]
private def band1Part5 : List Nat := [81, 81, 80, 78, 78, 77, 75, 75, 73, 73, 72, 72, 70, 69, 69, 67, 67, 66, 66, 64, 64, 63, 63, 61, 61, 60, 60, 58, 58, 58, 57, 48, 55, 55, 54, 54, 45, 52, 52, 51, 51, 43, 49, 49, 49, 48, 40, 46, 46, 46, 45, 45, 38, 44, 37, 37, 42, 42, 42, 41, 41, 34, 34, 39, 39, 39, 38, 38, 32, 32, 36]
private def band1Part6 : List Nat := [36, 36, 35, 35, 35, 29, 34, 34, 28, 28, 32, 32, 32, 32, 31, 31, 31, 26, 29, 29, 29, 29, 29, 28, 28, 28, 23, 23, 27, 27, 22, 22, 22, 25, 25, 25, 25, 25, 24, 24, 24, 24, 20, 20, 23, 23, 19, 19, 19, 19, 21, 21, 21, 21, 21, 17, 20, 20, 20, 20, 17, 17, 17, 19, 19, 16, 16, 16, 16, 16]
private def band1Part7 : List Nat := [16, 17, 17, 17, 17, 17, 17, 14, 16, 16, 16, 16, 16, 13, 13, 13, 13, 15, 15, 15, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 11, 11, 12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 8, 8, 8, 8, 8, 8, 8]
private def band1Part8 : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
private def band1Part9 : List Nat := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]
private def band1Part10 : List Nat := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def band1Widths : List Nat :=
  band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7 ++ band1Part8 ++ band1Part9 ++ band1Part10

private theorem band1_part1_ok :
    checkBandChain25D cert25D 32768 989452 band1Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part2_ok :
    checkBandChain25D cert25D 989452 1072792 band1Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part3_ok :
    checkBandChain25D cert25D 1072792 1102026 band1Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part4_ok :
    checkBandChain25D cert25D 1102026 1114706 band1Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part5_ok :
    checkBandChain25D cert25D 1114706 1122434 band1Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part6_ok :
    checkBandChain25D cert25D 1122434 1125886 band1Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part7_ok :
    checkBandChain25D cert25D 1125886 1127572 band1Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part8_ok :
    checkBandChain25D cert25D 1127572 1128448 band1Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part9_ok :
    checkBandChain25D cert25D 1128448 1128914 band1Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band1_part10_ok :
    checkBandChain25D cert25D 1128914 1129172 band1Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band1_ok :
    checkBandChain25D cert25D band1Start band1End band1Widths = true :=
  checkBandChain25D_append cert25D 32768 1128914 1129172
    (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7 ++ band1Part8 ++ band1Part9) band1Part10
    (checkBandChain25D_append cert25D 32768 1128448 1128914
    (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7 ++ band1Part8) band1Part9
    (checkBandChain25D_append cert25D 32768 1127572 1128448
    (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7) band1Part8
    (checkBandChain25D_append cert25D 32768 1125886 1127572
    (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6) band1Part7
    (checkBandChain25D_append cert25D 32768 1122434 1125886
    (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5) band1Part6
    (checkBandChain25D_append cert25D 32768 1114706 1122434
    (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4) band1Part5
    (checkBandChain25D_append cert25D 32768 1102026 1114706
    (band1Part1 ++ band1Part2 ++ band1Part3) band1Part4
    (checkBandChain25D_append cert25D 32768 1072792 1102026
    (band1Part1 ++ band1Part2) band1Part3
    (checkBandChain25D_append cert25D 32768 989452 1072792
    (band1Part1) band1Part2
    (band1_part1_ok) band1_part2_ok) band1_part3_ok) band1_part4_ok) band1_part5_ok) band1_part6_ok) band1_part7_ok) band1_part8_ok) band1_part9_ok) band1_part10_ok

end TruthMines.UnitDistanceDensity25D
