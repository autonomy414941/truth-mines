import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 2 of 10 for `ℝ²⁵` (`[1129172, 1136850] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band2Start : Nat := 1129172
def band2End : Nat := 1136850

private def band2Part1 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def band2Part2 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def band2Part3 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def band2Part4 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def band2Part5 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def band2Part6 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
private def band2Part7 : List Nat := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
private def band2Part8 : List Nat := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10]
private def band2Part9 : List Nat := [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18]
private def band2Part10 : List Nat := [18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 32, 32, 32, 32, 33, 33, 33]

def band2Widths : List Nat :=
  band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7 ++ band2Part8 ++ band2Part9 ++ band2Part10

private theorem band2_part1_ok :
    checkBandChain25D cert25D 1129172 1129312 band2Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part2_ok :
    checkBandChain25D cert25D 1129312 1129454 band2Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part3_ok :
    checkBandChain25D cert25D 1129454 1129594 band2Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part4_ok :
    checkBandChain25D cert25D 1129594 1129736 band2Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part5_ok :
    checkBandChain25D cert25D 1129736 1129876 band2Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part6_ok :
    checkBandChain25D cert25D 1129876 1130086 band2Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part7_ok :
    checkBandChain25D cert25D 1130086 1130618 band2Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part8_ok :
    checkBandChain25D cert25D 1130618 1131552 band2Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part9_ok :
    checkBandChain25D cert25D 1131552 1133374 band2Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band2_part10_ok :
    checkBandChain25D cert25D 1133374 1136850 band2Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band2_ok :
    checkBandChain25D cert25D band2Start band2End band2Widths = true :=
  checkBandChain25D_append cert25D 1129172 1133374 1136850
    (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7 ++ band2Part8 ++ band2Part9) band2Part10
    (checkBandChain25D_append cert25D 1129172 1131552 1133374
    (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7 ++ band2Part8) band2Part9
    (checkBandChain25D_append cert25D 1129172 1130618 1131552
    (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7) band2Part8
    (checkBandChain25D_append cert25D 1129172 1130086 1130618
    (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6) band2Part7
    (checkBandChain25D_append cert25D 1129172 1129876 1130086
    (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5) band2Part6
    (checkBandChain25D_append cert25D 1129172 1129736 1129876
    (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4) band2Part5
    (checkBandChain25D_append cert25D 1129172 1129594 1129736
    (band2Part1 ++ band2Part2 ++ band2Part3) band2Part4
    (checkBandChain25D_append cert25D 1129172 1129454 1129594
    (band2Part1 ++ band2Part2) band2Part3
    (checkBandChain25D_append cert25D 1129172 1129312 1129454
    (band2Part1) band2Part2
    (band2_part1_ok) band2_part2_ok) band2_part3_ok) band2_part4_ok) band2_part5_ok) band2_part6_ok) band2_part7_ok) band2_part8_ok) band2_part9_ok) band2_part10_ok

end TruthMines.UnitDistanceDensity25D
