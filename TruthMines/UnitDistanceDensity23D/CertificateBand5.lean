import TruthMines.UnitDistanceDensity23D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 5 of 10 for `ℝ²³` (`[1580288, 2032036] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity23D

def band5Start : Nat := 1580288
def band5End : Nat := 2032036

private def band5Part1 : List Nat := [68, 68, 69, 69, 70, 71, 71, 72, 73, 73, 74, 75, 75, 76, 77, 78, 78, 79, 80, 80, 81, 82, 83, 83, 84, 85, 86, 86, 87, 88, 89, 90, 90, 91, 92, 93, 94, 95, 95, 96, 97, 98, 99, 100, 101, 102, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 141]
private def band5Part2 : List Nat := [142, 143, 144, 145, 146, 148, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 173, 174, 175, 176, 178, 179, 180, 182, 183, 184, 186, 187, 188, 190, 191, 192, 194, 195, 197, 198, 199, 201, 202, 203, 205, 206, 208, 209, 210, 212, 213, 215, 216, 217, 219, 220, 221, 223, 224, 226, 227, 228, 230, 231, 232, 234, 235, 237, 238, 239, 241, 242, 243, 245, 246, 247, 249, 250, 251, 253]
private def band5Part3 : List Nat := [254, 255, 257, 258, 259, 260, 262, 263, 264, 265, 267, 268, 269, 270, 271, 273, 333, 335, 337, 339, 340, 342, 343, 345, 347, 348, 350, 351, 353, 354, 356, 357, 358, 360, 361, 362, 363, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 377, 378, 379, 379, 380, 381, 381, 382, 382, 383, 383, 383, 384, 384, 384, 384, 385, 385, 385, 385, 385, 385, 385, 385, 384, 384, 384, 384, 383, 383, 382, 382, 382, 381, 380]
private def band5Part4 : List Nat := [380, 379, 379, 378, 377, 376, 375, 375, 374, 373, 372, 371, 370, 369, 368, 367, 366, 364, 363, 435, 433, 431, 429, 427, 425, 423, 421, 419, 417, 415, 413, 410, 408, 406, 403, 401, 399, 396, 394, 391, 389, 386, 384, 381, 378, 376, 373, 371, 368, 365, 362, 360, 357, 354, 352, 349, 346, 343, 340, 338, 335, 332, 329, 327, 324, 321, 318, 315, 313, 310, 307, 304, 301, 299, 296, 293, 290, 288, 285, 282, 279, 277, 274, 271, 269]
private def band5Part5 : List Nat := [266, 263, 261, 258, 255, 253, 250, 248, 245, 243, 240, 238, 235, 233, 230, 228, 225, 223, 221, 218, 216, 213, 211, 209, 206, 204, 202, 200, 198, 195, 193, 191, 189, 187, 185, 183, 180, 178, 176, 174, 172, 170, 168, 197, 195, 192, 189, 187, 184, 182, 179, 177, 174, 172, 169, 167, 165, 162, 160, 158, 155, 153, 151, 149, 147, 145, 143, 141, 139, 137, 135, 133, 131, 129, 127, 125, 123, 122, 120, 118, 117, 115, 113, 112, 110]
private def band5Part6 : List Nat := [108, 107, 105, 104, 102, 101, 99, 98, 96, 95, 94, 92, 91, 90, 88, 87, 86, 85, 83, 82, 81, 80, 79, 78, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 63, 62, 61, 60, 59, 58, 58, 57, 56, 55, 54, 54, 53, 52, 52, 51, 50, 50, 49, 48, 48, 47, 46, 46, 45, 45, 44, 44, 43, 43, 42, 41, 41, 41, 40, 40, 39, 38, 38, 38, 37, 37, 37, 36, 36, 35, 35]
private def band5Part7 : List Nat := [35, 34, 34, 33, 33, 33, 33, 32, 32, 32, 31, 31, 31, 30, 30, 30, 30, 30, 29, 29, 29, 29, 28, 28, 28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29]
private def band5Part8 : List Nat := [29, 30, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 52, 52, 53, 54, 55, 55, 56, 57, 58, 59, 60, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87]
private def band5Part9 : List Nat := [88, 90, 91, 93, 94, 96, 97, 99, 100, 102, 104, 105, 107, 109, 111, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 139, 141, 143, 146, 148, 151, 153, 156, 158, 161, 164, 166, 169, 172, 175, 178, 181, 184, 187, 190, 193, 196, 200, 203, 207, 210, 214, 217, 221, 225, 228, 232, 236, 240, 244, 249, 253, 257, 261, 266, 270, 275, 280, 285, 289, 294, 299, 304, 310, 315, 320, 326, 389, 397, 405, 413, 422]
private def band5Part10 : List Nat := [430, 439, 448, 457, 466, 475, 485, 494, 504, 514, 525, 535, 546, 556, 567, 579, 590, 602, 614, 626, 638, 650, 663, 676, 689, 702, 716, 729, 743, 757, 771, 786, 800, 815, 830, 845, 861, 876, 892, 907, 923, 939, 955, 972, 988, 1004, 1188, 1210, 1233, 1255, 1277, 1300, 1322, 1344, 1367, 1388, 1410, 1432, 1453, 1474, 1494, 1514, 1534, 1553, 1571, 1589, 1606, 1623, 1639, 1907, 1926, 1943, 1959, 1974, 1988, 1999, 2010, 2019, 2026, 2032, 2036, 2039, 2040, 2038, 2034]

def band5Widths : List Nat :=
  band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7 ++ band5Part8 ++ band5Part9 ++ band5Part10

private theorem band5_part1_ok :
    checkBandChain23D cert23D 1580288 1597152 band5Part1 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part2_ok :
    checkBandChain23D cert23D 1597152 1630462 band5Part2 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part3_ok :
    checkBandChain23D cert23D 1630462 1689992 band5Part3 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part4_ok :
    checkBandChain23D cert23D 1689992 1751158 band5Part4 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part5_ok :
    checkBandChain23D cert23D 1751158 1782222 band5Part5 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part6_ok :
    checkBandChain23D cert23D 1782222 1792998 band5Part6 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part7_ok :
    checkBandChain23D cert23D 1792998 1797762 band5Part7 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part8_ok :
    checkBandChain23D cert23D 1797762 1806376 band5Part8 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part9_ok :
    checkBandChain23D cert23D 1806376 1839386 band5Part9 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

private theorem band5_part10_ok :
    checkBandChain23D cert23D 1839386 2032036 band5Part10 = true :=
  checkBandChain23D_of_fast (by decide +kernel)

theorem band5_ok :
    checkBandChain23D cert23D band5Start band5End band5Widths = true :=
  (checkBandChain23D_append cert23D 1580288 1839386 2032036 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7 ++ band5Part8 ++ band5Part9) band5Part10 (checkBandChain23D_append cert23D 1580288 1806376 1839386 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7 ++ band5Part8) band5Part9 (checkBandChain23D_append cert23D 1580288 1797762 1806376 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7) band5Part8 (checkBandChain23D_append cert23D 1580288 1792998 1797762 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6) band5Part7 (checkBandChain23D_append cert23D 1580288 1782222 1792998 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5) band5Part6 (checkBandChain23D_append cert23D 1580288 1751158 1782222 (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4) band5Part5 (checkBandChain23D_append cert23D 1580288 1689992 1751158 (band5Part1 ++ band5Part2 ++ band5Part3) band5Part4 (checkBandChain23D_append cert23D 1580288 1630462 1689992 (band5Part1 ++ band5Part2) band5Part3 (checkBandChain23D_append cert23D 1580288 1597152 1630462 (band5Part1) band5Part2 band5_part1_ok band5_part2_ok) band5_part3_ok) band5_part4_ok) band5_part5_ok) band5_part6_ok) band5_part7_ok) band5_part8_ok) band5_part9_ok) band5_part10_ok)

end TruthMines.UnitDistanceDensity23D
