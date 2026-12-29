module

public import TruthMines.Results.UnitDistanceDensity19D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 2 for `ℝ¹⁹` (`[1156692, 1417600] / 65536`) -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

def band2Start : Nat := 1156692
def band2End : Nat := 1417600

def band2Part1 : List Nat := [128, 125, 122, 120, 117, 115, 112, 110, 107, 105, 103, 101, 99, 97, 95, 93, 91, 89, 87, 85, 83, 82, 80, 78, 77, 75, 74, 72, 71, 69, 68, 67, 65, 64, 63, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 44, 43, 42, 41, 41, 40, 39, 38, 38, 37, 37, 36, 35, 35, 34, 34, 33, 33, 32, 32]
def band2Part2 : List Nat := [31, 31, 30, 30, 29, 29, 28, 28, 28, 27, 27, 27, 26, 26, 26, 25, 25, 25, 25, 24, 24, 24, 24, 23, 23, 23, 23, 23, 22, 22, 22, 22, 22, 22, 22, 22, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 24]
def band2Part3 : List Nat := [24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 30, 30, 30, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 38, 38, 39, 40, 40, 41, 42, 42, 43, 44, 45, 45, 46, 47, 48, 49, 50, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73]
def band2Part4 : List Nat := [75, 76, 78, 79, 80, 82, 83, 85, 86, 88, 90, 91, 93, 95, 96, 98, 100, 102, 104, 106, 107, 141, 144, 148, 151, 155, 158, 162, 166, 169, 173, 177, 181, 185, 189, 194, 198, 202, 207, 211, 216, 221, 226, 231, 236, 241, 246, 251, 256, 262, 267, 273, 278, 284, 290, 296, 302, 308, 314, 320, 326, 332, 339, 345, 351, 358, 365, 371, 378, 385, 391, 398, 405, 412]
def band2Part5 : List Nat := [419, 426, 433, 440, 447, 454, 461, 468, 475, 482, 489, 496, 503, 509, 516, 523, 530, 536, 543, 549, 556, 562, 568, 574, 580, 586, 592, 598, 603, 609, 614, 619, 624, 629, 633, 638, 809, 816, 822, 827, 833, 837, 842, 846, 850, 853, 855, 858, 860, 861, 862, 863, 862, 862, 860, 859, 857, 854, 852, 849, 845, 841, 837, 832, 828, 822, 817, 811, 805, 799, 793, 786, 779, 772]
def band2Part6 : List Nat := [764, 933, 922, 910, 897, 885, 872, 859, 846, 833, 820, 807, 794, 780, 767, 754, 740, 727, 714, 701, 688, 675, 662, 649, 636, 624, 612, 599, 587, 575, 564, 552, 541, 529, 518, 507, 497, 486, 476, 466, 456, 446, 436, 427, 417, 408, 399, 390, 382, 373, 365, 357, 349, 341, 333, 394, 383, 373, 363, 353, 343, 334, 325, 316, 307, 299, 291, 283, 275, 268, 260, 253, 246]
def band2Part7 : List Nat := [240, 233, 227, 220, 214, 209, 203, 197, 192, 187, 182, 177, 172, 168, 163, 159, 154, 150, 146, 142, 139, 135, 132, 128, 125, 122, 119, 116, 113, 110, 107, 105, 102, 100, 97, 95, 92, 90, 88, 86, 84, 82, 81, 79, 77, 76, 74, 73, 71, 70, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 57, 56, 56, 55, 54, 54, 54, 53, 53, 52, 52, 52]
def band2Part8 : List Nat := [52, 52, 52, 52, 51, 52, 52, 52, 52, 52, 52, 53, 53, 53, 54, 54, 55, 55, 56, 56, 57, 58, 59, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 78, 80, 81, 83, 85, 87, 89, 91, 93, 95, 98, 100, 103, 105, 108, 111, 114, 117, 120, 123, 126, 129, 133, 136, 140, 144, 147, 151, 155, 160, 164, 169, 173, 178, 183, 188]

def band2Widths : List Nat :=
  band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7 ++ band2Part8

private theorem band2_part1_ok :
    checkBandChain19D cert19D 1156692 1166448 band2Part1 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band2_part2_ok :
    checkBandChain19D cert19D 1166448 1169904 band2Part2 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band2_part3_ok :
    checkBandChain19D cert19D 1169904 1176068 band2Part3 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band2_part4_ok :
    checkBandChain19D cert19D 1176068 1207426 band2Part4 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band2_part5_ok :
    checkBandChain19D cert19D 1207426 1309426 band2Part5 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band2_part6_ok :
    checkBandChain19D cert19D 1309426 1388052 band2Part6 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band2_part7_ok :
    checkBandChain19D cert19D 1388052 1404254 band2Part7 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band2_part8_ok :
    checkBandChain19D cert19D 1404254 1417600 band2Part8 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

theorem band2_ok :
    checkBandChain19D cert19D band2Start band2End band2Widths = true :=
  (checkBandChain19D_append cert19D 1156692 1404254 1417600 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6 ++ band2Part7) band2Part8 (checkBandChain19D_append cert19D 1156692 1388052 1404254 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5 ++ band2Part6) band2Part7 (checkBandChain19D_append cert19D 1156692 1309426 1388052 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4 ++ band2Part5) band2Part6 (checkBandChain19D_append cert19D 1156692 1207426 1309426 (band2Part1 ++ band2Part2 ++ band2Part3 ++ band2Part4) band2Part5 (checkBandChain19D_append cert19D 1156692 1176068 1207426 (band2Part1 ++ band2Part2 ++ band2Part3) band2Part4 (checkBandChain19D_append cert19D 1156692 1169904 1176068 (band2Part1 ++ band2Part2) band2Part3 (checkBandChain19D_append cert19D 1156692 1166448 1169904 (band2Part1) band2Part2 band2_part1_ok band2_part2_ok) band2_part3_ok) band2_part4_ok) band2_part5_ok) band2_part6_ok) band2_part7_ok) band2_part8_ok)

end TruthMines.Results.UnitDistanceDensity19D
