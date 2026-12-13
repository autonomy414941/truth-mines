import TruthMines.UnitDistanceDensity23D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 2 of 10 for `ℝ²³` (`[1060382, 1321488] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

def band2Start : Nat := 1060382
def band2End : Nat := 1321488

private def band2Part1 : List Nat := [17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 30, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 46, 46, 47, 48, 48, 49, 49, 50, 51, 51, 52]
private def band2Part2 : List Nat := [53, 53, 54, 55, 56, 56, 57, 58, 59, 59, 60, 61, 62, 62, 63, 64, 65, 66, 66, 67, 68, 69, 70, 71, 72, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 120, 121, 122, 124, 125, 126, 127, 129, 130, 131, 133, 134, 135, 137, 138, 139]
private def band2Part3 : List Nat := [141, 142, 143, 145, 146, 147, 149, 150, 151, 153, 154, 156, 157, 158, 160, 161, 163, 164, 165, 167, 168, 170, 171, 172, 174, 175, 177, 178, 179, 181, 182, 184, 185, 187, 188, 189, 191, 192, 193, 195, 196, 198, 199, 200, 202, 203, 204, 206, 207, 208, 210, 211, 212, 214, 215, 216, 218, 219, 220, 221, 223, 224, 225, 226, 227, 229, 230, 231, 232, 233, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 346]
private def band2Part4 : List Nat := [348, 350, 351, 353, 355, 356, 358, 359, 361, 362, 364, 365, 366, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 379, 380, 381, 381, 382, 382, 383, 383, 384, 384, 384, 385, 385, 385, 385, 385, 385, 385, 385, 385, 385, 385, 385, 384, 384, 384, 383, 383, 382, 382, 382, 381, 380, 380, 379, 379, 378, 377, 376, 376, 375, 374, 373, 372, 371, 371, 370, 369, 368, 367, 366, 365, 363, 362, 361, 360, 359, 358, 357, 355]
private def band2Part5 : List Nat := [354, 353, 495, 492, 490, 487, 484, 482, 479, 477, 474, 471, 468, 466, 463, 460, 457, 454, 452, 449, 446, 443, 440, 437, 434, 431, 429, 426, 423, 420, 417, 414, 411, 408, 405, 402, 400, 397, 394, 391, 388, 385, 382, 380, 377, 374, 371, 368, 366, 363, 360, 358, 355, 352, 349, 347, 344, 341, 339, 336, 334, 331, 329, 326, 323, 321, 318, 316, 314, 311, 309, 306, 304, 301, 299, 297, 294, 292, 290, 288, 285, 283, 281, 279, 277]
private def band2Part6 : List Nat := [274, 272, 270, 268, 363, 359, 355, 351, 347, 344, 340, 336, 333, 329, 326, 322, 319, 316, 312, 309, 306, 303, 299, 296, 293, 290, 287, 284, 281, 278, 275, 272, 269, 267, 264, 261, 259, 256, 253, 251, 248, 245, 243, 240, 238, 236, 233, 231, 229, 226, 224, 222, 219, 217, 215, 213, 211, 209, 207, 205, 202, 200, 199, 197, 195, 193, 191, 189, 187, 185, 183, 182, 180, 178, 176, 175, 173, 171, 170, 168, 166, 165, 163, 162, 160]
private def band2Part7 : List Nat := [159, 157, 156, 154, 153, 151, 150, 148, 147, 146, 144, 143, 142, 140, 139, 138, 136, 135, 134, 133, 132, 130, 129, 128, 127, 126, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 99, 98, 97, 96, 95, 94, 93, 93, 92, 91, 90, 90, 89, 88, 87, 86, 86, 85, 84, 84, 83, 82, 81, 81, 80, 79, 79, 78, 77, 77, 76, 75, 75]
private def band2Part8 : List Nat := [74, 74, 73, 72, 72, 71, 70, 70, 69, 69, 68, 68, 67, 66, 66, 65, 65, 64, 64, 63, 63, 62, 62, 61, 61, 60, 60, 59, 59, 58, 58, 57, 57, 56, 56, 55, 55, 55, 54, 54, 53, 53, 52, 52, 52, 51, 51, 50, 50, 49, 49, 49, 48, 48, 48, 47, 62, 62, 61, 60, 60, 59, 59, 58, 57, 57, 56, 56, 55, 54, 54, 53, 53, 52, 52, 51, 51, 50, 49, 49, 48, 48, 47, 47, 46]
private def band2Part9 : List Nat := [46, 46, 45, 45, 44, 44, 43, 43, 42, 42, 41, 41, 41, 40, 40, 39, 39, 39, 38, 38, 37, 37, 37, 36, 36, 36, 35, 35, 35, 34, 34, 34, 33, 33, 33, 32, 32, 32, 31, 31, 31, 30, 30, 30, 29, 29, 29, 29, 28, 28, 28, 27, 27, 27, 27, 26, 26, 26, 26, 25, 25, 25, 25, 24, 24, 24, 24, 23, 23, 23, 23, 22, 22, 22, 22, 22, 21, 21, 21, 21, 21, 20, 20, 20, 20]
private def band2Part10 : List Nat := [20, 19, 19, 19, 19, 19, 19, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9]

def band2Widths : List Nat :=
  band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7 ++ band2Part8 ++ band2Part9 ++ band2Part10

private theorem band2_part1_ok :
    checkBandChain23D cert23D 1060382 1065650 band2Part1 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part2_ok :
    checkBandChain23D cert23D 1065650 1081176 band2Part2 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part3_ok :
    checkBandChain23D cert23D 1081176 1114952 band2Part3 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part4_ok :
    checkBandChain23D cert23D 1114952 1178430 band2Part4 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part5_ok :
    checkBandChain23D cert23D 1178430 1243266 band2Part5 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part6_ok :
    checkBandChain23D cert23D 1243266 1285286 band2Part6 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part7_ok :
    checkBandChain23D cert23D 1285286 1304118 band2Part7 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part8_ok :
    checkBandChain23D cert23D 1304118 1313918 band2Part8 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part9_ok :
    checkBandChain23D cert23D 1313918 1319188 band2Part9 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band2_part10_ok :
    checkBandChain23D cert23D 1319188 1321488 band2Part10 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

theorem band2_ok :
    checkBandChain23D cert23D band2Start band2End band2Widths = true :=
  (checkBandChain23D_append cert23D 1060382 1319188 1321488 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7 ++ band2Part8 ++ band2Part9) band2Part10 (checkBandChain23D_append cert23D 1060382 1313918 1319188 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7 ++ band2Part8) band2Part9 (checkBandChain23D_append cert23D 1060382 1304118 1313918 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7) band2Part8 (checkBandChain23D_append cert23D 1060382 1285286 1304118 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6) band2Part7 (checkBandChain23D_append cert23D 1060382 1243266 1285286 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5) band2Part6 (checkBandChain23D_append cert23D 1060382 1178430 1243266 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4) band2Part5 (checkBandChain23D_append cert23D 1060382 1114952 1178430 (band2Part1 ++ band2Part2 ++ band2Part3) band2Part4 (checkBandChain23D_append cert23D 1060382 1081176 1114952 (band2Part1 ++ band2Part2) band2Part3 (checkBandChain23D_append cert23D 1060382 1065650 1081176 (band2Part1) band2Part2 band2_part1_ok band2_part2_ok) band2_part3_ok) band2_part4_ok) band2_part5_ok) band2_part6_ok) band2_part7_ok) band2_part8_ok) band2_part9_ok) band2_part10_ok)

end TruthMines.UnitDistanceDensity23D
