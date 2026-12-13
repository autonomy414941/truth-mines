import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 5 of 10 for `ℝ²⁵` (`[1400876, 1471442] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band5Start : Nat := 1400876
def band5End : Nat := 1471442

private def band5Part1 : List Nat := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
private def band5Part2 : List Nat := [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]
private def band5Part3 : List Nat := [10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15]
private def band5Part4 : List Nat := [15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21]
private def band5Part5 : List Nat := [22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31]
private def band5Part6 : List Nat := [31, 31, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35, 35, 35, 35, 35, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 41, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 42, 43, 43, 43, 44, 44, 44, 44, 44, 44]
private def band5Part7 : List Nat := [45, 45, 45, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 48, 48, 48, 49, 49, 49, 49, 49, 50, 50, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52, 53, 53, 53, 54, 54, 54, 54, 54, 55, 55, 55, 55, 56, 56, 56, 57, 57, 57, 57, 58, 58, 58, 58, 59, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 62, 62]
private def band5Part8 : List Nat := [62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 69, 69, 69, 69, 70, 71, 71, 71, 71, 72, 72, 72, 72, 73, 73, 73, 74, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 77, 78, 78, 78, 79, 79, 79, 80, 80, 80, 81, 81, 81, 81, 82, 82, 82, 83]
private def band5Part9 : List Nat := [83, 83, 84, 84, 84, 85, 85, 85, 86, 86, 86, 87, 87, 87, 87, 88, 88, 88, 89, 89, 89, 90, 90, 90, 91, 91, 91, 91, 92, 92, 92, 93, 93, 93, 94, 94, 95, 95, 95, 95, 96, 96, 96, 97, 129, 129, 130, 130, 131, 131, 132, 133, 133, 134, 134, 135, 135, 136, 136, 137, 137, 138, 138, 139, 139, 140, 141, 141, 142, 142]
private def band5Part10 : List Nat := [143, 143, 143, 144, 145, 145, 146, 146, 147, 147, 148, 148, 149, 149, 150, 150, 151, 151, 152, 152, 153, 153, 153, 154, 155, 155, 155, 156, 157, 157, 157, 158, 159, 159, 159, 160, 160, 161, 161, 161, 162, 162, 163, 163, 164, 164, 164, 165, 165, 166, 166, 167, 167, 167, 168, 168, 168, 169, 169, 170, 170, 170, 171, 171, 171, 172, 172, 172, 173, 173, 173]

def band5Widths : List Nat :=
  band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7 ++ band5Part8 ++ band5Part9 ++ band5Part10

private theorem band5_part1_ok :
    checkBandChain25D cert25D 1400876 1401778 band5Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part2_ok :
    checkBandChain25D cert25D 1401778 1402986 band5Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part3_ok :
    checkBandChain25D cert25D 1402986 1404738 band5Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part4_ok :
    checkBandChain25D cert25D 1404738 1407238 band5Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part5_ok :
    checkBandChain25D cert25D 1407238 1410956 band5Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part6_ok :
    checkBandChain25D cert25D 1410956 1416228 band5Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part7_ok :
    checkBandChain25D cert25D 1416228 1423648 band5Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part8_ok :
    checkBandChain25D cert25D 1423648 1433900 band5Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part9_ok :
    checkBandChain25D cert25D 1433900 1448848 band5Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band5_part10_ok :
    checkBandChain25D cert25D 1448848 1471442 band5Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band5_ok :
    checkBandChain25D cert25D band5Start band5End band5Widths = true :=
  checkBandChain25D_append cert25D 1400876 1448848 1471442
    (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7 ++ band5Part8 ++ band5Part9) band5Part10
    (checkBandChain25D_append cert25D 1400876 1433900 1448848
    (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7 ++ band5Part8) band5Part9
    (checkBandChain25D_append cert25D 1400876 1423648 1433900
    (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6 ++ band5Part7) band5Part8
    (checkBandChain25D_append cert25D 1400876 1416228 1423648
    (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5 ++ band5Part6) band5Part7
    (checkBandChain25D_append cert25D 1400876 1410956 1416228
    (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4 ++ band5Part5) band5Part6
    (checkBandChain25D_append cert25D 1400876 1407238 1410956
    (band5Part1 ++ band5Part2 ++ band5Part3 ++ band5Part4) band5Part5
    (checkBandChain25D_append cert25D 1400876 1404738 1407238
    (band5Part1 ++ band5Part2 ++ band5Part3) band5Part4
    (checkBandChain25D_append cert25D 1400876 1402986 1404738
    (band5Part1 ++ band5Part2) band5Part3
    (checkBandChain25D_append cert25D 1400876 1401778 1402986
    (band5Part1) band5Part2
    (band5_part1_ok) band5_part2_ok) band5_part3_ok) band5_part4_ok) band5_part5_ok) band5_part6_ok) band5_part7_ok) band5_part8_ok) band5_part9_ok) band5_part10_ok

end TruthMines.UnitDistanceDensity25D
