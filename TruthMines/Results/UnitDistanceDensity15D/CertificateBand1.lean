module

public import TruthMines.Results.UnitDistanceDensity15D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 1 for `ℝ¹⁵` (`[65536, 1248390] / 65536`) -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity15D

def band1Start : Nat := 65536
def band1End : Nat := 1248390

def band1Part1 : List Nat := [83564, 56083, 38965, 28208, 21193, 16394, 13190, 10679, 9139, 7615, 6437, 5508, 5189, 4474, 3893, 3414, 3015, 2677, 2391, 2145, 1932, 1747, 1837, 1646, 1481, 1336, 1209, 1096, 997, 908, 829, 758, 694, 636, 584, 537, 494, 455, 420, 388, 358, 331, 306, 283, 262, 243, 225, 209, 194, 180, 167, 155, 144, 134, 124, 116, 108, 100, 93]
def band1Part2 : List Nat := [87, 81, 75, 70, 65, 61, 57, 53, 50, 46, 43, 40, 38, 35, 33, 31, 29, 28, 26, 24, 23, 22, 21, 20, 19, 18, 17, 16, 16, 15, 15, 14, 14, 14, 14, 14, 13, 13, 14, 14, 14, 14, 14, 15, 15, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31]
def band1Part3 : List Nat := [33, 35, 37, 40, 42, 45, 48, 52, 55, 59, 63, 67, 72, 77, 82, 88, 94, 100, 107, 115, 122, 131, 140, 149, 159, 170, 181, 193, 206, 220, 234, 249, 265, 282, 300, 319, 339, 360, 381, 404, 428, 453, 479, 507, 535, 564, 595, 626, 658, 868, 922, 976, 1032, 1089, 1146, 1204, 1261, 1318, 1374]
def band1Part4 : List Nat := [1428, 1481, 1532, 1580, 1624, 1666, 1703, 1737, 1766, 1791, 1812, 1828, 1839, 2500, 2494, 2477, 2450, 2415, 2374, 2327, 2274, 2218, 2159, 2097, 2033, 1969, 1904, 1839, 2294, 2187, 2081, 1979, 1880, 1785, 1694, 1607, 1524, 1445, 1370, 1299, 1231, 1167, 1107, 1049, 995, 943, 895, 849, 805, 764, 725, 689, 819, 767, 719, 674, 633, 594, 557]
def band1Part5 : List Nat := [523, 491, 461, 433, 407, 383, 360, 339, 319, 300, 282, 266, 250, 236, 222, 209, 197, 186, 175, 165, 156, 147, 139, 132, 124, 118, 111, 106, 100, 95, 90, 85, 81, 77, 74, 70, 67, 64, 61, 59, 57, 54, 53, 51, 49, 48, 47, 46, 45, 44, 43, 43, 43, 43, 43, 43, 43, 43, 44]
def band1Part6 : List Nat := [44, 45, 46, 47, 48, 50, 51, 53, 55, 57, 60, 62, 65, 68, 71, 74, 78, 82, 86, 90, 95, 100, 105, 111, 117, 123, 130, 137, 145, 153, 162, 171, 180, 190, 201, 212, 224, 236, 250, 264, 278, 294, 310, 327, 345, 364, 383, 404, 426, 448, 472, 497, 523, 550, 578, 607, 637, 669, 702]
def band1Part7 : List Nat := [735, 770, 806, 843, 881, 920, 960, 1238, 1301, 1364, 1429, 1493, 1557, 1621, 1684, 1745, 1803, 1859, 1912, 1960, 2005, 2044, 2077, 2105, 2127, 2142, 2606, 2596, 2574, 2541, 2498, 2446, 2387, 2320, 2247, 2170, 2090, 2007, 1922, 1837, 2065, 1946, 1830, 1716, 1607, 1502, 1401, 1305, 1215, 1129, 1048, 972, 901, 835, 773, 715, 661, 611, 565]
def band1Part8 : List Nat := [522, 482, 445, 411, 379, 350, 323, 298, 275, 254, 235, 217, 201, 186, 172, 160, 149, 138, 129, 120, 112, 105, 99, 94, 89, 85, 81, 78, 75, 73, 72, 71, 71, 71, 71, 72, 73, 75, 77, 80, 84, 88, 93, 98, 104, 111, 119, 127, 137, 147, 159, 172, 186, 201, 255, 280, 308, 339, 374]

def band1Widths : List Nat :=
  band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7 ++ band1Part8

private theorem band1_part1_ok :
    checkBandChain15D cert15D 65536 761314 band1Part1 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band1_part2_ok :
    checkBandChain15D cert15D 761314 764672 band1Part2 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band1_part3_ok :
    checkBandChain15D cert15D 764672 808972 band1Part3 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band1_part4_ok :
    checkBandChain15D cert15D 808972 993860 band1Part4 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band1_part5_ok :
    checkBandChain15D cert15D 993860 1011944 band1Part5 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band1_part6_ok :
    checkBandChain15D cert15D 1011944 1038648 band1Part6 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band1_part7_ok :
    checkBandChain15D cert15D 1038648 1227486 band1Part7 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

private theorem band1_part8_ok :
    checkBandChain15D cert15D 1227486 1248390 band1Part8 = true :=
  checkBandChain15D_of_fast (by decide +kernel)

theorem band1_ok :
    checkBandChain15D cert15D band1Start band1End band1Widths = true :=
  (checkBandChain15D_append cert15D 65536 1227486 1248390 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7) band1Part8 (checkBandChain15D_append cert15D 65536 1038648 1227486 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6) band1Part7 (checkBandChain15D_append cert15D 65536 1011944 1038648 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5) band1Part6 (checkBandChain15D_append cert15D 65536 993860 1011944 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4) band1Part5 (checkBandChain15D_append cert15D 65536 808972 993860 (band1Part1 ++ band1Part2 ++ band1Part3) band1Part4 (checkBandChain15D_append cert15D 65536 764672 808972 (band1Part1 ++ band1Part2) band1Part3 (checkBandChain15D_append cert15D 65536 761314 764672 (band1Part1) band1Part2 band1_part1_ok band1_part2_ok) band1_part3_ok) band1_part4_ok) band1_part5_ok) band1_part6_ok) band1_part7_ok) band1_part8_ok)

end TruthMines.Results.UnitDistanceDensity15D
