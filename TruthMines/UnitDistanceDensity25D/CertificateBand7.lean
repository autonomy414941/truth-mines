import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 7 of 10 for `ℝ²⁵` (`[1637748, 1693418] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band7Start : Nat := 1637748
def band7End : Nat := 1693418

private def band7Part1 : List Nat := [19, 19, 19, 19, 19, 19, 19, 19, 16, 19, 16, 18, 18, 18, 18, 18, 18, 18, 22, 22, 22, 22, 22, 22, 22, 22, 18, 18, 18, 18, 22, 21, 21, 21, 21, 21, 21, 20, 20, 20, 20, 20, 20, 20, 20, 17, 17, 20, 20, 20, 19, 19, 19, 19, 19, 19, 19, 19, 16, 19, 16, 16, 16, 19, 18, 18, 18, 18, 18, 18]
private def band7Part2 : List Nat := [15, 15, 15, 18, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 14, 17, 14, 17, 14, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 13, 13, 16, 16, 13, 16, 13, 16, 16, 16, 13, 16, 13, 15, 15, 15, 15, 15, 12, 15, 12, 15, 15, 12, 15, 15, 15, 15, 15, 15, 15, 12, 15]
private def band7Part3 : List Nat := [15, 15, 15, 15, 12, 15, 12, 12, 15, 12, 15, 12, 12, 15, 12, 12, 15, 14, 14, 14, 14, 14, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14]
private def band7Part4 : List Nat := [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 12, 15, 12, 12, 15, 12, 15, 15, 15, 15, 15, 12, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 13, 16, 13, 16, 16, 13, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
private def band7Part5 : List Nat := [14, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 18, 22, 22]
private def band7Part6 : List Nat := [22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31]
private def band7Part7 : List Nat := [31, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 40, 40, 40, 41, 41, 41, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 44, 44, 44, 45, 45, 45, 46]
private def band7Part8 : List Nat := [46, 46, 46, 46, 46, 47, 47, 48, 48, 48, 48, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 54, 54, 54, 55, 55, 55, 55, 56, 56, 56, 57, 57, 58, 58, 58, 58, 59, 59, 60, 60, 60, 60, 60, 61, 61, 62, 62, 62, 62, 63, 63, 64, 64, 64, 64, 65, 65, 66, 66, 66, 66]
private def band7Part9 : List Nat := [67, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 78, 78, 79, 79, 79, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 84, 84, 84, 85, 86, 86, 86, 87, 87, 88, 88, 88, 89, 90, 90, 90, 91, 91, 91, 92, 93, 93, 93, 94, 95, 95, 95]
private def band7Part10 : List Nat := [96, 96, 96, 97, 98, 98, 98, 99, 99, 100, 101, 101, 101, 102, 102, 103, 103, 104, 104, 105, 105, 105, 106, 107, 107, 108, 108, 108, 109, 110, 110, 111, 111, 112, 112, 112, 113, 114, 114, 115, 115, 116, 116, 116, 117, 117, 118, 119, 119, 120, 120, 121, 121, 122, 122, 123, 123, 124, 124, 124, 125, 125, 126, 127, 127, 128, 128, 129, 129, 130, 130]

def band7Widths : List Nat :=
  band7Part1 ++ band7Part2 ++ band7Part3 ++ band7Part4 ++ band7Part5 ++ band7Part6 ++ band7Part7 ++ band7Part8 ++ band7Part9 ++ band7Part10

private theorem band7_part1_ok :
    checkBandChain25D cert25D 1637748 1640430 band7Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part2_ok :
    checkBandChain25D cert25D 1640430 1642572 band7Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part3_ok :
    checkBandChain25D cert25D 1642572 1644534 band7Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part4_ok :
    checkBandChain25D cert25D 1644534 1646616 band7Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part5_ok :
    checkBandChain25D cert25D 1646616 1649292 band7Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part6_ok :
    checkBandChain25D cert25D 1649292 1652944 band7Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part7_ok :
    checkBandChain25D cert25D 1652944 1658242 band7Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part8_ok :
    checkBandChain25D cert25D 1658242 1666130 band7Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part9_ok :
    checkBandChain25D cert25D 1666130 1677416 band7Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band7_part10_ok :
    checkBandChain25D cert25D 1677416 1693418 band7Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band7_ok :
    checkBandChain25D cert25D band7Start band7End band7Widths = true :=
  checkBandChain25D_append cert25D 1637748 1677416 1693418
    (band7Part1 ++ band7Part2 ++ band7Part3 ++ band7Part4 ++ band7Part5 ++ band7Part6 ++ band7Part7 ++ band7Part8 ++ band7Part9) band7Part10
    (checkBandChain25D_append cert25D 1637748 1666130 1677416
    (band7Part1 ++ band7Part2 ++ band7Part3 ++ band7Part4 ++ band7Part5 ++ band7Part6 ++ band7Part7 ++ band7Part8) band7Part9
    (checkBandChain25D_append cert25D 1637748 1658242 1666130
    (band7Part1 ++ band7Part2 ++ band7Part3 ++ band7Part4 ++ band7Part5 ++ band7Part6 ++ band7Part7) band7Part8
    (checkBandChain25D_append cert25D 1637748 1652944 1658242
    (band7Part1 ++ band7Part2 ++ band7Part3 ++ band7Part4 ++ band7Part5 ++ band7Part6) band7Part7
    (checkBandChain25D_append cert25D 1637748 1649292 1652944
    (band7Part1 ++ band7Part2 ++ band7Part3 ++ band7Part4 ++ band7Part5) band7Part6
    (checkBandChain25D_append cert25D 1637748 1646616 1649292
    (band7Part1 ++ band7Part2 ++ band7Part3 ++ band7Part4) band7Part5
    (checkBandChain25D_append cert25D 1637748 1644534 1646616
    (band7Part1 ++ band7Part2 ++ band7Part3) band7Part4
    (checkBandChain25D_append cert25D 1637748 1642572 1644534
    (band7Part1 ++ band7Part2) band7Part3
    (checkBandChain25D_append cert25D 1637748 1640430 1642572
    (band7Part1) band7Part2
    (band7_part1_ok) band7_part2_ok) band7_part3_ok) band7_part4_ok) band7_part5_ok) band7_part6_ok) band7_part7_ok) band7_part8_ok) band7_part9_ok) band7_part10_ok

end TruthMines.UnitDistanceDensity25D
