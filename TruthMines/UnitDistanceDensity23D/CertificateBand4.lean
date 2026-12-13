import TruthMines.UnitDistanceDensity23D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 4 of 10 for `ℝ²³` (`[1445148, 1580288] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

def band4Start : Nat := 1445148
def band4End : Nat := 1580288

private def band4Part1 : List Nat := [365, 364, 363, 361, 360, 359, 358, 357, 356, 355, 354, 352, 351, 350, 349, 347, 346, 345, 343, 342, 341, 339, 338, 336, 335, 334, 332, 331, 329, 328, 326, 325, 323, 322, 320, 319, 317, 316, 314, 312, 311, 309, 308, 306, 305, 303, 301, 300, 298, 297, 295, 293, 292, 290, 288, 287, 285, 284, 282, 280, 279, 277, 276, 274, 272, 271, 269, 267, 266, 264, 263, 261, 259, 258, 256, 255, 253, 252, 250, 248, 247, 245, 244, 242]
private def band4Part2 : List Nat := [241, 239, 238, 236, 235, 233, 232, 230, 229, 227, 226, 224, 223, 221, 220, 218, 217, 215, 214, 213, 211, 210, 208, 207, 258, 255, 253, 251, 249, 247, 245, 243, 241, 239, 236, 234, 232, 230, 228, 226, 224, 223, 221, 219, 217, 215, 213, 211, 209, 207, 206, 204, 202, 200, 199, 197, 195, 193, 192, 190, 188, 187, 185, 183, 182, 180, 179, 177, 175, 174, 172, 171, 169, 168, 166, 165, 163, 162, 161, 159, 158, 156, 155, 154, 152]
private def band4Part3 : List Nat := [151, 149, 148, 147, 146, 144, 143, 142, 140, 139, 138, 137, 136, 134, 133, 132, 131, 130, 128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 114, 113, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 99, 98, 97, 96, 95, 94, 93, 93, 92, 91, 90, 89, 89, 88, 87, 86, 86, 85, 84, 83, 83, 82, 81, 81, 80, 79, 78, 78, 77, 76, 76, 75, 74, 74, 73, 73, 72]
private def band4Part4 : List Nat := [71, 71, 70, 70, 69, 68, 68, 67, 67, 66, 65, 65, 64, 64, 63, 63, 62, 62, 61, 61, 60, 60, 59, 59, 58, 58, 57, 57, 56, 56, 55, 55, 54, 54, 53, 53, 52, 52, 52, 51, 51, 50, 50, 49, 49, 49, 48, 48, 47, 47, 47, 46, 46, 45, 45, 45, 44, 44, 44, 43, 43, 42, 42, 42, 41, 41, 41, 40, 40, 40, 39, 39, 39, 38, 38, 38, 38, 37, 37, 37, 36, 36, 36, 35, 35]
private def band4Part5 : List Nat := [35, 35, 34, 34, 34, 34, 33, 33, 33, 32, 32, 32, 32, 31, 31, 31, 31, 30, 30, 30, 30, 29, 29, 29, 29, 29, 28, 28, 28, 28, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 25, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23, 22, 22, 22, 22, 22, 22, 22, 21, 21, 21, 21, 21, 21, 20, 20, 20, 20, 20, 20, 20, 19, 19, 19, 19, 19, 19, 19, 19, 18]
private def band4Part6 : List Nat := [18, 18, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 12]
private def band4Part7 : List Nat := [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 11, 10, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
private def band4Part8 : List Nat := [10, 10, 10, 11, 10, 10, 10, 11, 11, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14]
private def band4Part9 : List Nat := [14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 25, 25, 25]
private def band4Part10 : List Nat := [25, 25, 26, 26, 26, 26, 26, 26, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 42, 42, 42, 43, 43, 44, 44, 44, 45, 45, 46, 46, 47, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 60, 60, 61, 62, 62, 63, 63, 64, 64, 65, 66, 66, 67]

def band4Widths : List Nat :=
  band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7 ++ band4Part8 ++ band4Part9 ++ band4Part10

private theorem band4_part1_ok :
    checkBandChain23D cert23D 1445148 1496700 band4Part1 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part2_ok :
    checkBandChain23D cert23D 1496700 1531924 band4Part2 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part3_ok :
    checkBandChain23D cert23D 1531924 1550024 band4Part3 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part4_ok :
    checkBandChain23D cert23D 1550024 1558694 band4Part4 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part5_ok :
    checkBandChain23D cert23D 1558694 1563040 band4Part5 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part6_ok :
    checkBandChain23D cert23D 1563040 1565472 band4Part6 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part7_ok :
    checkBandChain23D cert23D 1565472 1567234 band4Part7 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part8_ok :
    checkBandChain23D cert23D 1567234 1569254 band4Part8 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part9_ok :
    checkBandChain23D cert23D 1569254 1572478 band4Part9 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band4_part10_ok :
    checkBandChain23D cert23D 1572478 1580288 band4Part10 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

theorem band4_ok :
    checkBandChain23D cert23D band4Start band4End band4Widths = true :=
  (checkBandChain23D_append cert23D 1445148 1572478 1580288 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7 ++ band4Part8 ++ band4Part9) band4Part10 (checkBandChain23D_append cert23D 1445148 1569254 1572478 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7 ++ band4Part8) band4Part9 (checkBandChain23D_append cert23D 1445148 1567234 1569254 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7) band4Part8 (checkBandChain23D_append cert23D 1445148 1565472 1567234 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6) band4Part7 (checkBandChain23D_append cert23D 1445148 1563040 1565472 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5) band4Part6 (checkBandChain23D_append cert23D 1445148 1558694 1563040 (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4) band4Part5 (checkBandChain23D_append cert23D 1445148 1550024 1558694 (band4Part1 ++ band4Part2 ++ band4Part3) band4Part4 (checkBandChain23D_append cert23D 1445148 1531924 1550024 (band4Part1 ++ band4Part2) band4Part3 (checkBandChain23D_append cert23D 1445148 1496700 1531924 (band4Part1) band4Part2 band4_part1_ok band4_part2_ok) band4_part3_ok) band4_part4_ok) band4_part5_ok) band4_part6_ok) band4_part7_ok) band4_part8_ok) band4_part9_ok) band4_part10_ok)

end TruthMines.UnitDistanceDensity23D
