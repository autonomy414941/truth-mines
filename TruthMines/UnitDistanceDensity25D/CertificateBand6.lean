import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 6 of 10 for `ℝ²⁵` (`[1471442, 1637748] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band6Start : Nat := 1471442
def band6End : Nat := 1637748

private def band6Part1 : List Nat := [174, 174, 174, 175, 175, 175, 176, 176, 176, 177, 177, 177, 177, 178, 178, 178, 178, 179, 179, 179, 179, 180, 180, 180, 180, 181, 181, 181, 181, 181, 182, 182, 182, 182, 182, 182, 183, 183, 183, 183, 183, 183, 184, 184, 184, 184, 184, 184, 184, 184, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 186, 186, 186, 186]
private def band6Part2 : List Nat := [186, 186, 186, 186, 186, 186, 186, 186, 186, 186, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 185, 184, 184, 184, 184, 239, 239, 239, 239, 238, 238, 238, 238, 238, 237, 237, 237, 236, 236, 236, 236, 235, 235, 234, 234, 234, 234, 233, 233, 232, 232, 232, 231, 231, 230, 230, 230, 229, 229, 228, 228, 228, 227, 227, 226, 225, 225]
private def band6Part3 : List Nat := [225, 224, 224, 223, 223, 222, 222, 221, 221, 220, 220, 219, 219, 218, 218, 217, 216, 216, 215, 215, 214, 214, 213, 213, 212, 211, 211, 210, 209, 209, 208, 208, 207, 207, 206, 205, 205, 204, 204, 203, 202, 202, 201, 200, 200, 199, 199, 198, 198, 197, 196, 196, 195, 194, 193, 193, 192, 192, 191, 190, 190, 189, 188, 188, 187, 187, 186, 185, 185, 184]
private def band6Part4 : List Nat := [183, 183, 182, 181, 181, 180, 179, 179, 178, 178, 177, 176, 176, 175, 174, 174, 173, 172, 172, 171, 170, 170, 169, 169, 168, 167, 167, 166, 166, 165, 164, 164, 163, 162, 162, 161, 160, 160, 159, 159, 158, 157, 157, 156, 155, 155, 154, 154, 153, 152, 152, 193, 192, 191, 190, 189, 188, 187, 186, 185, 184, 183, 182, 181, 180, 179, 178, 177, 176, 175, 175]
private def band6Part5 : List Nat := [173, 173, 172, 171, 170, 169, 168, 167, 167, 165, 164, 164, 163, 162, 161, 160, 159, 158, 158, 157, 156, 155, 154, 153, 153, 152, 151, 150, 149, 148, 148, 147, 146, 145, 144, 144, 143, 142, 141, 141, 139, 139, 138, 137, 137, 136, 135, 134, 134, 133, 132, 132, 131, 130, 129, 129, 128, 127, 127, 126, 125, 124, 124, 123, 122, 122, 121, 120, 119, 119]
private def band6Part6 : List Nat := [118, 117, 117, 116, 116, 115, 114, 114, 113, 112, 112, 111, 110, 110, 109, 109, 108, 107, 107, 106, 106, 105, 104, 104, 103, 103, 102, 102, 101, 100, 100, 99, 99, 98, 98, 97, 97, 96, 95, 95, 94, 94, 94, 93, 92, 92, 92, 91, 90, 89, 89, 89, 88, 88, 87, 87, 87, 86, 85, 85, 85, 84, 84, 83, 82, 82, 82, 81, 81, 80, 80]
private def band6Part7 : List Nat := [80, 79, 79, 78, 77, 77, 77, 77, 76, 75, 75, 75, 75, 74, 74, 73, 73, 73, 72, 72, 71, 71, 70, 70, 70, 69, 69, 68, 68, 68, 68, 67, 67, 66, 66, 66, 66, 65, 65, 64, 64, 63, 63, 63, 63, 62, 62, 61, 61, 61, 61, 60, 60, 59, 59, 59, 59, 58, 58, 58, 57, 57, 57, 57, 56, 56, 55, 55, 55, 54]
private def band6Part8 : List Nat := [54, 54, 54, 53, 53, 53, 52, 52, 52, 52, 52, 51, 51, 50, 50, 50, 50, 50, 49, 49, 49, 48, 48, 48, 48, 48, 47, 47, 47, 46, 46, 46, 46, 46, 45, 45, 45, 44, 44, 44, 44, 44, 44, 43, 43, 43, 42, 42, 42, 42, 42, 42, 41, 41, 41, 40, 40, 40, 40, 40, 40, 40, 39, 39, 39, 38, 38, 38, 38, 38, 38]
private def band6Part9 : List Nat := [38, 37, 37, 37, 36, 36, 36, 36, 36, 36, 36, 35, 35, 35, 35, 34, 34, 34, 34, 34, 34, 34, 33, 33, 33, 33, 32, 32, 32, 32, 32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 31, 26, 26, 30, 30, 30, 30, 29, 29, 29, 29, 29, 29, 29, 29, 29, 28, 28, 28, 28, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27]
private def band6Part10 : List Nat := [26, 26, 26, 26, 26, 26, 26, 22, 26, 22, 25, 25, 25, 25, 21, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 20, 23, 23, 23, 23, 23, 23, 23, 23, 19, 23, 19, 19, 22, 22, 22, 22, 22, 22, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 19, 19, 19]

def band6Widths : List Nat :=
  band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5 ++ band6Part6 ++ band6Part7 ++ band6Part8 ++ band6Part9 ++ band6Part10

private theorem band6_part1_ok :
    checkBandChain25D cert25D 1471442 1496846 band6Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part2_ok :
    checkBandChain25D cert25D 1496846 1527174 band6Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part3_ok :
    checkBandChain25D cert25D 1527174 1555910 band6Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part4_ok :
    checkBandChain25D cert25D 1555910 1580328 band6Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part5_ok :
    checkBandChain25D cert25D 1580328 1600598 band6Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part6_ok :
    checkBandChain25D cert25D 1600598 1614480 band6Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part7_ok :
    checkBandChain25D cert25D 1614480 1623756 band6Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part8_ok :
    checkBandChain25D cert25D 1623756 1630194 band6Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part9_ok :
    checkBandChain25D cert25D 1630194 1634592 band6Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band6_part10_ok :
    checkBandChain25D cert25D 1634592 1637748 band6Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band6_ok :
    checkBandChain25D cert25D band6Start band6End band6Widths = true :=
  checkBandChain25D_append cert25D 1471442 1634592 1637748
    (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5 ++ band6Part6 ++ band6Part7 ++ band6Part8 ++ band6Part9) band6Part10
    (checkBandChain25D_append cert25D 1471442 1630194 1634592
    (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5 ++ band6Part6 ++ band6Part7 ++ band6Part8) band6Part9
    (checkBandChain25D_append cert25D 1471442 1623756 1630194
    (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5 ++ band6Part6 ++ band6Part7) band6Part8
    (checkBandChain25D_append cert25D 1471442 1614480 1623756
    (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5 ++ band6Part6) band6Part7
    (checkBandChain25D_append cert25D 1471442 1600598 1614480
    (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4 ++ band6Part5) band6Part6
    (checkBandChain25D_append cert25D 1471442 1580328 1600598
    (band6Part1 ++ band6Part2 ++ band6Part3 ++ band6Part4) band6Part5
    (checkBandChain25D_append cert25D 1471442 1555910 1580328
    (band6Part1 ++ band6Part2 ++ band6Part3) band6Part4
    (checkBandChain25D_append cert25D 1471442 1527174 1555910
    (band6Part1 ++ band6Part2) band6Part3
    (checkBandChain25D_append cert25D 1471442 1496846 1527174
    (band6Part1) band6Part2
    (band6_part1_ok) band6_part2_ok) band6_part3_ok) band6_part4_ok) band6_part5_ok) band6_part6_ok) band6_part7_ok) band6_part8_ok) band6_part9_ok) band6_part10_ok

end TruthMines.UnitDistanceDensity25D
