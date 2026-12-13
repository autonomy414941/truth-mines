import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 8 of 10 for `ℝ²⁵` (`[1693418, 1881664] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band8Start : Nat := 1693418
def band8End : Nat := 1881664

private def band8Part1 : List Nat := [131, 131, 132, 132, 133, 134, 134, 135, 135, 136, 136, 137, 137, 137, 138, 138, 139, 139, 140, 141, 141, 142, 142, 143, 143, 144, 144, 144, 145, 146, 146, 147, 147, 148, 148, 149, 149, 150, 186, 187, 187, 188, 189, 189, 190, 191, 192, 192, 193, 194, 195, 195, 196, 197, 198, 198, 199, 200, 200, 201, 202, 202, 203, 204, 205, 205, 206, 206, 207, 208]
private def band8Part2 : List Nat := [208, 209, 210, 210, 211, 212, 212, 213, 214, 214, 215, 215, 216, 216, 217, 217, 218, 219, 219, 220, 220, 221, 221, 222, 222, 223, 223, 224, 224, 224, 225, 225, 226, 226, 227, 227, 228, 228, 228, 229, 229, 230, 230, 230, 231, 231, 231, 232, 232, 232, 233, 233, 233, 233, 234, 234, 234, 234, 235, 235, 235, 235, 236, 236, 236, 236, 236, 236, 237, 237, 237]
private def band8Part3 : List Nat := [237, 237, 237, 237, 237, 237, 237, 237, 238, 238, 238, 238, 238, 238, 238, 238, 238, 238, 237, 237, 237, 237, 237, 237, 237, 237, 237, 237, 237, 236, 236, 236, 236, 236, 236, 235, 235, 235, 235, 234, 234, 234, 234, 233, 285, 284, 284, 284, 283, 282, 282, 282, 281, 280, 280, 279, 279, 278, 277, 277, 276, 276, 275, 275, 274, 273, 272, 272, 271, 270]
private def band8Part4 : List Nat := [270, 269, 268, 267, 266, 266, 265, 264, 263, 263, 262, 261, 260, 259, 258, 258, 257, 256, 255, 254, 253, 252, 251, 250, 249, 248, 247, 246, 245, 244, 243, 242, 242, 241, 240, 239, 238, 237, 235, 234, 234, 233, 232, 230, 229, 229, 228, 226, 225, 225, 223, 222, 221, 220, 219, 218, 217, 216, 215, 214, 213, 212, 210, 210, 208, 207, 207, 205, 205, 203, 202]
private def band8Part5 : List Nat := [201, 200, 199, 198, 197, 196, 195, 194, 193, 192, 191, 189, 189, 187, 187, 185, 184, 183, 182, 181, 180, 179, 178, 177, 176, 175, 174, 173, 172, 171, 170, 169, 168, 167, 166, 165, 164, 163, 162, 161, 160, 159, 158, 157, 156, 155, 154, 153, 153, 182, 181, 180, 178, 177, 175, 174, 173, 171, 171, 170, 168, 167, 166, 164, 163, 162, 161, 159, 158, 157]
private def band8Part6 : List Nat := [156, 154, 153, 152, 150, 149, 147, 146, 145, 144, 143, 142, 141, 140, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 124, 123, 121, 120, 119, 118, 117, 117, 116, 115, 114, 113, 112, 111, 110, 109, 109, 108, 107, 106, 104, 103, 103, 102, 101, 100, 99, 99, 98, 97, 96, 96, 95, 94, 93, 93, 92, 91, 89, 89, 88, 87, 87]
private def band8Part7 : List Nat := [86, 85, 85, 84, 83, 83, 82, 81, 81, 80, 80, 79, 78, 78, 77, 77, 76, 75, 75, 73, 73, 72, 71, 71, 70, 70, 69, 69, 68, 68, 67, 67, 66, 66, 65, 65, 64, 63, 63, 63, 62, 62, 61, 61, 60, 60, 59, 59, 58, 58, 57, 57, 56, 56, 56, 55, 55, 54, 54, 53, 53, 45, 52, 52, 51, 51, 51, 50, 50, 49]
private def band8Part8 : List Nat := [49, 49, 48, 48, 48, 47, 47, 46, 46, 46, 45, 45, 45, 44, 44, 44, 43, 43, 43, 42, 42, 42, 41, 41, 41, 40, 40, 40, 39, 39, 39, 39, 39, 39, 39, 38, 38, 32, 37, 37, 37, 37, 36, 36, 36, 35, 35, 35, 35, 34, 34, 34, 34, 34, 34, 34, 33, 33, 33, 33, 32, 32, 32, 32, 32, 32, 32, 32, 31, 31, 31]
private def band8Part9 : List Nat := [31, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27]
private def band8Part10 : List Nat := [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 25, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34]

def band8Widths : List Nat :=
  band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6 ++ band8Part7 ++ band8Part8 ++ band8Part9 ++ band8Part10

private theorem band8_part1_ok :
    checkBandChain25D cert25D 1693418 1716694 band8Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part2_ok :
    checkBandChain25D cert25D 1716694 1748736 band8Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part3_ok :
    checkBandChain25D cert25D 1748736 1784014 band8Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part4_ok :
    checkBandChain25D cert25D 1784014 1817764 band8Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part5_ok :
    checkBandChain25D cert25D 1817764 1842154 band8Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part6_ok :
    checkBandChain25D cert25D 1842154 1858930 band8Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part7_ok :
    checkBandChain25D cert25D 1858930 1868140 band8Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part8_ok :
    checkBandChain25D cert25D 1868140 1873610 band8Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part9_ok :
    checkBandChain25D cert25D 1873610 1877514 band8Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band8_part10_ok :
    checkBandChain25D cert25D 1877514 1881664 band8Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band8_ok :
    checkBandChain25D cert25D band8Start band8End band8Widths = true :=
  checkBandChain25D_append cert25D 1693418 1877514 1881664
    (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6 ++ band8Part7 ++ band8Part8 ++ band8Part9) band8Part10
    (checkBandChain25D_append cert25D 1693418 1873610 1877514
    (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6 ++ band8Part7 ++ band8Part8) band8Part9
    (checkBandChain25D_append cert25D 1693418 1868140 1873610
    (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6 ++ band8Part7) band8Part8
    (checkBandChain25D_append cert25D 1693418 1858930 1868140
    (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6) band8Part7
    (checkBandChain25D_append cert25D 1693418 1842154 1858930
    (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5) band8Part6
    (checkBandChain25D_append cert25D 1693418 1817764 1842154
    (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4) band8Part5
    (checkBandChain25D_append cert25D 1693418 1784014 1817764
    (band8Part1 ++ band8Part2 ++ band8Part3) band8Part4
    (checkBandChain25D_append cert25D 1693418 1748736 1784014
    (band8Part1 ++ band8Part2) band8Part3
    (checkBandChain25D_append cert25D 1693418 1716694 1748736
    (band8Part1) band8Part2
    (band8_part1_ok) band8_part2_ok) band8_part3_ok) band8_part4_ok) band8_part5_ok) band8_part6_ok) band8_part7_ok) band8_part8_ok) band8_part9_ok) band8_part10_ok

end TruthMines.UnitDistanceDensity25D
