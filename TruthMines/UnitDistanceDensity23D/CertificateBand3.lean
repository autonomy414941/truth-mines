import TruthMines.UnitDistanceDensity23D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 3 of 10 for `ℝ²³` (`[1321488, 1445148] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

def band3Start : Nat := 1321488
def band3End : Nat := 1445148

private def band3Part1 : List Nat := [9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
private def band3Part2 : List Nat := [5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
private def band3Part3 : List Nat := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5]
private def band3Part4 : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9]
private def band3Part5 : List Nat := [9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19]
private def band3Part6 : List Nat := [19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 24, 24, 24, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39]
private def band3Part7 : List Nat := [40, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 46, 46, 46, 47, 47, 48, 48, 48, 49, 49, 50, 50, 50, 51, 51, 52, 52, 53, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 71, 71, 72, 72, 73, 73, 74, 75, 75, 76, 76, 77, 77, 78, 79, 79]
private def band3Part8 : List Nat := [80, 80, 81, 82, 82, 83, 84, 84, 85, 86, 86, 87, 87, 88, 89, 89, 90, 91, 91, 92, 93, 93, 94, 95, 96, 96, 97, 98, 98, 99, 100, 100, 101, 102, 103, 103, 104, 105, 106, 106, 107, 108, 108, 109, 110, 111, 111, 112, 113, 114, 114, 115, 116, 117, 118, 118, 119, 120, 121, 121, 122, 123, 124, 125, 125, 126, 127, 128, 129, 129, 130, 131, 132, 133, 133, 134, 135, 136, 137, 138, 138, 139, 140, 141, 142]
private def band3Part9 : List Nat := [142, 143, 144, 145, 146, 147, 147, 148, 149, 150, 151, 152, 152, 153, 154, 155, 156, 156, 157, 158, 159, 160, 161, 161, 162, 163, 164, 165, 165, 166, 167, 168, 169, 169, 170, 171, 172, 173, 173, 174, 175, 176, 177, 177, 178, 179, 180, 180, 181, 237, 239, 240, 241, 242, 244, 245, 246, 247, 249, 250, 251, 252, 253, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 266, 267, 268, 269, 270, 271, 271, 272, 273, 274, 275, 276]
private def band3Part10 : List Nat := [277, 278, 279, 279, 280, 281, 282, 283, 283, 284, 285, 285, 286, 287, 287, 288, 289, 289, 290, 290, 291, 291, 292, 292, 293, 293, 293, 294, 294, 295, 295, 295, 296, 296, 296, 296, 297, 297, 297, 297, 297, 297, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 298, 297, 297, 297, 297, 297, 297, 296, 296, 296, 296, 295, 295, 295, 294, 294, 294, 293, 293, 293, 292, 292, 291, 291, 290, 290, 289, 289, 368, 367, 366, 366]

def band3Widths : List Nat :=
  band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7 ++ band3Part8 ++ band3Part9 ++ band3Part10

private theorem band3_part1_ok :
    checkBandChain23D cert23D 1321488 1322572 band3Part1 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part2_ok :
    checkBandChain23D cert23D 1322572 1323264 band3Part2 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part3_ok :
    checkBandChain23D cert23D 1323264 1323960 band3Part3 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part4_ok :
    checkBandChain23D cert23D 1323960 1325058 band3Part4 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part5_ok :
    checkBandChain23D cert23D 1325058 1327290 band3Part5 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part6_ok :
    checkBandChain23D cert23D 1327290 1332034 band3Part6 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part7_ok :
    checkBandChain23D cert23D 1332034 1341842 band3Part7 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part8_ok :
    checkBandChain23D cert23D 1341842 1360412 band3Part8 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part9_ok :
    checkBandChain23D cert23D 1360412 1394858 band3Part9 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band3_part10_ok :
    checkBandChain23D cert23D 1394858 1445148 band3Part10 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

theorem band3_ok :
    checkBandChain23D cert23D band3Start band3End band3Widths = true :=
  (checkBandChain23D_append cert23D 1321488 1394858 1445148 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7 ++ band3Part8 ++ band3Part9) band3Part10 (checkBandChain23D_append cert23D 1321488 1360412 1394858 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7 ++ band3Part8) band3Part9 (checkBandChain23D_append cert23D 1321488 1341842 1360412 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6 ++ band3Part7) band3Part8 (checkBandChain23D_append cert23D 1321488 1332034 1341842 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5 ++ band3Part6) band3Part7 (checkBandChain23D_append cert23D 1321488 1327290 1332034 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4 ++ band3Part5) band3Part6 (checkBandChain23D_append cert23D 1321488 1325058 1327290 (band3Part1 ++ band3Part2 ++ band3Part3 ++ band3Part4) band3Part5 (checkBandChain23D_append cert23D 1321488 1323960 1325058 (band3Part1 ++ band3Part2 ++ band3Part3) band3Part4 (checkBandChain23D_append cert23D 1321488 1323264 1323960 (band3Part1 ++ band3Part2) band3Part3 (checkBandChain23D_append cert23D 1321488 1322572 1323264 (band3Part1) band3Part2 band3_part1_ok band3_part2_ok) band3_part3_ok) band3_part4_ok) band3_part5_ok) band3_part6_ok) band3_part7_ok) band3_part8_ok) band3_part9_ok) band3_part10_ok)

end TruthMines.UnitDistanceDensity23D
