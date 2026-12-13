import TruthMines.UnitDistanceDensity22D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 8 of 20 for `ℝ²²` (`[1725174, 1759150] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity22D

def band8Start : Nat := 1725174
def band8End : Nat := 1759150

private def band8Part1 : List Nat := [
  30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30,
  30, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28, 26, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26,
  26, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 22, 23, 23,
  23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23,
  23, 23, 23, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22
]

private def band8Part2 : List Nat := [
  22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 19, 20, 21,
  21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 18, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20,
  20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 17,
  18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19,
  19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 16, 17, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 15, 16, 17, 17, 17, 17, 17, 17, 17,
  17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17,
  17, 17, 17, 17, 14, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16
]

private def band8Part3 : List Nat := [
  16, 16, 16, 16, 16, 16, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 12, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11
]

private def band8Part4 : List Nat := [
  11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 7, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8
]

private def band8Part5 : List Nat := [
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 5, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5
]

private def band8Part6 : List Nat := [
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5
]

private def band8Part7 : List Nat := [
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  3, 4, 5, 5, 3, 4, 4, 5, 5, 5, 3, 4, 5, 5
]

private def band8Part8 : List Nat := [
  3, 4, 5, 3, 4, 4, 4, 4, 4, 4, 5, 3, 4, 4, 5, 3,
  4, 5, 3, 4, 4, 4, 5, 3, 4, 4, 4, 4, 5, 3, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 3, 4, 4, 4, 4, 4,
  4, 4, 5, 3, 4, 4, 4, 4, 4, 5, 3, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 5, 3, 4, 4, 4, 4, 5, 3, 4, 4, 4, 4, 4, 4,
  5, 3, 4, 5, 5, 3, 4, 5, 3, 4, 5, 5, 5, 5, 3, 4,
  4, 5, 3, 4, 5, 5, 5, 5, 5, 3, 4, 5, 5, 5, 5, 5,
  3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5
]

private def band8Part9 : List Nat := [
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5
]

private def band8Part10 : List Nat := [
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 7, 4, 5, 7, 4, 5,
  7, 7, 7, 7, 7, 7, 7, 7
]

def band8Widths : List Nat :=
  band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6 ++ band8Part7 ++ band8Part8 ++ band8Part9 ++ band8Part10

private theorem band8_part1_ok :
    checkBandChain22D cert22DGlobal 1725174 1734114 band8Part1 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part2_ok :
    checkBandChain22D cert22DGlobal 1734114 1740588 band8Part2 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part3_ok :
    checkBandChain22D cert22DGlobal 1740588 1745124 band8Part3 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part4_ok :
    checkBandChain22D cert22DGlobal 1745124 1748424 band8Part4 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part5_ok :
    checkBandChain22D cert22DGlobal 1748424 1750764 band8Part5 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part6_ok :
    checkBandChain22D cert22DGlobal 1750764 1752504 band8Part6 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part7_ok :
    checkBandChain22D cert22DGlobal 1752504 1754224 band8Part7 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part8_ok :
    checkBandChain22D cert22DGlobal 1754224 1755694 band8Part8 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part9_ok :
    checkBandChain22D cert22DGlobal 1755694 1757434 band8Part9 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

private theorem band8_part10_ok :
    checkBandChain22D cert22DGlobal 1757434 1759150 band8Part10 = true :=
  checkBandChain22D_of_fast (by decide +kernel)

theorem band8_ok :
    checkBandChain22D cert22DGlobal band8Start band8End band8Widths = true :=
  (checkBandChain22D_append cert22DGlobal 1725174 1757434 1759150 (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6 ++ band8Part7 ++ band8Part8 ++ band8Part9) band8Part10 (checkBandChain22D_append cert22DGlobal 1725174 1755694 1757434 (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6 ++ band8Part7 ++ band8Part8) band8Part9 (checkBandChain22D_append cert22DGlobal 1725174 1754224 1755694 (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6 ++ band8Part7) band8Part8 (checkBandChain22D_append cert22DGlobal 1725174 1752504 1754224 (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5 ++ band8Part6) band8Part7 (checkBandChain22D_append cert22DGlobal 1725174 1750764 1752504 (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4 ++ band8Part5) band8Part6 (checkBandChain22D_append cert22DGlobal 1725174 1748424 1750764 (band8Part1 ++ band8Part2 ++ band8Part3 ++ band8Part4) band8Part5 (checkBandChain22D_append cert22DGlobal 1725174 1745124 1748424 (band8Part1 ++ band8Part2 ++ band8Part3) band8Part4 (checkBandChain22D_append cert22DGlobal 1725174 1740588 1745124 (band8Part1 ++ band8Part2) band8Part3 (checkBandChain22D_append cert22DGlobal 1725174 1734114 1740588 (band8Part1) band8Part2 band8_part1_ok band8_part2_ok) band8_part3_ok) band8_part4_ok) band8_part5_ok) band8_part6_ok) band8_part7_ok) band8_part8_ok) band8_part9_ok) band8_part10_ok)

end TruthMines.UnitDistanceDensity22D
