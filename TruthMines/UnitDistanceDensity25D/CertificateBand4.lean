import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 4 of 10 for `ℝ²⁵` (`[1370974, 1400876] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band4Start : Nat := 1370974
def band4End : Nat := 1400876

private def band4Part1 : List Nat := [73, 73, 73, 72, 72, 71, 71, 71, 71, 70, 70, 69, 68, 68, 68, 68, 67, 67, 66, 66, 65, 65, 65, 65, 64, 64, 63, 63, 63, 63, 62, 62, 61, 61, 60, 60, 60, 60, 59, 59, 59, 79, 78, 78, 77, 77, 76, 75, 75, 74, 74, 73, 73, 73, 72, 72, 71, 71, 70, 70, 69, 69, 68, 67, 67, 66, 66, 65, 65, 64]
private def band4Part2 : List Nat := [64, 63, 63, 62, 62, 61, 61, 60, 60, 60, 60, 60, 59, 59, 58, 58, 57, 57, 56, 56, 56, 55, 55, 54, 54, 53, 53, 53, 52, 52, 51, 51, 51, 50, 50, 50, 50, 50, 49, 49, 48, 48, 48, 47, 47, 47, 46, 46, 45, 45, 45, 44, 44, 44, 43, 43, 43, 43, 43, 43, 42, 42, 42, 41, 41, 41, 40, 40, 40, 39, 39]
private def band4Part3 : List Nat := [39, 39, 38, 38, 38, 37, 37, 37, 37, 37, 37, 31, 36, 36, 36, 30, 35, 35, 35, 34, 34, 34, 34, 33, 33, 33, 33, 32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 31, 26, 30, 30, 30, 30, 25, 29, 29, 29, 29, 28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 26, 26, 26, 22, 22, 25, 25]
private def band4Part4 : List Nat := [25, 25, 21, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23, 23, 22, 22, 22, 22, 22, 22, 22, 22, 22, 18, 18, 18, 21, 21, 21, 21, 17, 17, 20, 20, 20, 20, 20, 20, 20, 19, 19, 19, 19, 19, 19, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 14, 14, 16, 16, 16]
private def band4Part5 : List Nat := [16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 11, 14, 14, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11]
private def band4Part6 : List Nat := [11, 11, 11, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
private def band4Part7 : List Nat := [8, 6, 6, 6, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
private def band4Part8 : List Nat := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
private def band4Part9 : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
private def band4Part10 : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6]

def band4Widths : List Nat :=
  band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7 ++ band4Part8 ++ band4Part9 ++ band4Part10

private theorem band4_part1_ok :
    checkBandChain25D cert25D 1370974 1380516 band4Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part2_ok :
    checkBandChain25D cert25D 1380516 1387682 band4Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part3_ok :
    checkBandChain25D cert25D 1387682 1392012 band4Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part4_ok :
    checkBandChain25D cert25D 1392012 1394792 band4Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part5_ok :
    checkBandChain25D cert25D 1394792 1396586 band4Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part6_ok :
    checkBandChain25D cert25D 1396586 1397834 band4Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part7_ok :
    checkBandChain25D cert25D 1397834 1398718 band4Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part8_ok :
    checkBandChain25D cert25D 1398718 1399460 band4Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part9_ok :
    checkBandChain25D cert25D 1399460 1400160 band4Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band4_part10_ok :
    checkBandChain25D cert25D 1400160 1400876 band4Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band4_ok :
    checkBandChain25D cert25D band4Start band4End band4Widths = true :=
  checkBandChain25D_append cert25D 1370974 1400160 1400876
    (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7 ++ band4Part8 ++ band4Part9) band4Part10
    (checkBandChain25D_append cert25D 1370974 1399460 1400160
    (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7 ++ band4Part8) band4Part9
    (checkBandChain25D_append cert25D 1370974 1398718 1399460
    (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6 ++ band4Part7) band4Part8
    (checkBandChain25D_append cert25D 1370974 1397834 1398718
    (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5 ++ band4Part6) band4Part7
    (checkBandChain25D_append cert25D 1370974 1396586 1397834
    (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4 ++ band4Part5) band4Part6
    (checkBandChain25D_append cert25D 1370974 1394792 1396586
    (band4Part1 ++ band4Part2 ++ band4Part3 ++ band4Part4) band4Part5
    (checkBandChain25D_append cert25D 1370974 1392012 1394792
    (band4Part1 ++ band4Part2 ++ band4Part3) band4Part4
    (checkBandChain25D_append cert25D 1370974 1387682 1392012
    (band4Part1 ++ band4Part2) band4Part3
    (checkBandChain25D_append cert25D 1370974 1380516 1387682
    (band4Part1) band4Part2
    (band4_part1_ok) band4_part2_ok) band4_part3_ok) band4_part4_ok) band4_part5_ok) band4_part6_ok) band4_part7_ok) band4_part8_ok) band4_part9_ok) band4_part10_ok

end TruthMines.UnitDistanceDensity25D
