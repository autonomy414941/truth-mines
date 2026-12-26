module

public import TruthMines.Results.UnitDistanceDensity19D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 1 for `ℝ¹⁹` (`[65536, 1156692] / 65536`) -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

def band1Start : Nat := 65536
def band1End : Nat := 1156692

def band1Part1 : List Nat := [70535, 54243, 41287, 31877, 25120, 20206, 16603, 13847, 11823, 10133, 9031, 7885, 6950, 6177, 5530, 5283, 4761, 4316, 3932, 3599, 3308, 3053, 2826, 2905, 2686, 2491, 2317, 2161, 2020, 1893, 1777, 1672, 1576, 1488, 1407, 1332, 1263, 1200, 1140, 1085, 1034, 1189, 1125, 1065, 1010, 958, 910, 866, 824, 785, 749, 715, 683, 652, 624, 597, 572, 548, 526, 504, 484, 465, 446, 429, 413, 397, 382, 368, 354, 341, 329, 317, 306]
def band1Part2 : List Nat := [295, 284, 274, 265, 256, 247, 239, 231, 223, 216, 208, 202, 195, 189, 183, 177, 171, 166, 160, 155, 150, 146, 141, 137, 132, 128, 124, 121, 117, 113, 110, 107, 103, 100, 97, 94, 92, 89, 86, 84, 81, 79, 77, 74, 72, 70, 68, 66, 64, 62, 61, 59, 57, 56, 54, 52, 51, 49, 48, 47, 45, 44, 43, 42, 41, 39, 38, 37, 36, 35, 34, 33, 32, 32]
def band1Part3 : List Nat := [31, 30, 29, 28, 27, 27, 26, 25, 25, 24, 23, 23, 22, 22, 21, 20, 20, 19, 19, 18, 18, 17, 17, 17, 16, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6]
def band1Part4 : List Nat := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16]
def band1Part5 : List Nat := [16, 17, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 24, 24, 25, 26, 26, 27, 28, 28, 29, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 53, 54, 55, 57, 58, 60, 61, 63, 64, 66, 68, 70, 71, 73, 99, 102, 106, 109, 113, 117, 120, 124, 128, 133, 137, 141, 146]
def band1Part6 : List Nat := [150, 155, 160, 165, 170, 175, 181, 186, 192, 198, 203, 210, 216, 222, 228, 235, 242, 249, 256, 263, 270, 277, 285, 292, 300, 308, 316, 324, 332, 340, 348, 357, 365, 374, 382, 391, 400, 409, 417, 426, 435, 444, 453, 462, 471, 480, 488, 497, 506, 514, 523, 531, 540, 548, 556, 564, 572, 580, 587, 595, 602, 609, 616, 623, 629, 635, 641, 647, 652, 658, 663, 668, 672, 676]
def band1Part7 : List Nat := [680, 684, 944, 950, 955, 960, 963, 966, 969, 971, 972, 972, 971, 970, 968, 965, 962, 959, 955, 950, 945, 940, 934, 927, 921, 914, 907, 899, 892, 884, 875, 867, 858, 850, 841, 832, 823, 1103, 1086, 1068, 1051, 1033, 1015, 998, 980, 963, 945, 928, 911, 894, 877, 860, 844, 827, 811, 796, 780, 765, 750, 735, 720, 706, 692, 678, 665, 651, 638, 626, 613, 601, 589, 577, 565]
def band1Part8 : List Nat := [554, 543, 532, 522, 511, 501, 491, 633, 616, 600, 585, 570, 555, 541, 527, 514, 501, 488, 476, 464, 452, 441, 430, 419, 409, 399, 389, 380, 370, 361, 352, 344, 336, 328, 320, 312, 305, 297, 290, 283, 277, 270, 264, 258, 252, 246, 240, 235, 229, 224, 219, 214, 209, 204, 200, 195, 191, 186, 182, 178, 174, 170, 167, 163, 159, 156, 152, 149, 146, 143, 139, 136, 133, 131]

def band1Widths : List Nat :=
  band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7 ++ band1Part8

private theorem band1_part1_ok :
    checkBandChain19D cert19D 65536 892946 band1Part1 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band1_part2_ok :
    checkBandChain19D cert19D 892946 909716 band1Part2 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band1_part3_ok :
    checkBandChain19D cert19D 909716 911784 band1Part3 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band1_part4_ok :
    checkBandChain19D cert19D 911784 913044 band1Part4 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band1_part5_ok :
    checkBandChain19D cert19D 913044 920744 band1Part5 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band1_part6_ok :
    checkBandChain19D cert19D 920744 981356 band1Part6 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band1_part7_ok :
    checkBandChain19D cert19D 981356 1107628 band1Part7 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

private theorem band1_part8_ok :
    checkBandChain19D cert19D 1107628 1156692 band1Part8 = true :=
  checkBandChain19D_of_fast (by decide +kernel)

theorem band1_ok :
    checkBandChain19D cert19D band1Start band1End band1Widths = true :=
  (checkBandChain19D_append cert19D 65536 1107628 1156692 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6 ++ band1Part7) band1Part8 (checkBandChain19D_append cert19D 65536 981356 1107628 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5 ++ band1Part6) band1Part7 (checkBandChain19D_append cert19D 65536 920744 981356 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4 ++ band1Part5) band1Part6 (checkBandChain19D_append cert19D 65536 913044 920744 (band1Part1 ++ band1Part2 ++ band1Part3 ++ band1Part4) band1Part5 (checkBandChain19D_append cert19D 65536 911784 913044 (band1Part1 ++ band1Part2 ++ band1Part3) band1Part4 (checkBandChain19D_append cert19D 65536 909716 911784 (band1Part1 ++ band1Part2) band1Part3 (checkBandChain19D_append cert19D 65536 892946 909716 (band1Part1) band1Part2 band1_part1_ok band1_part2_ok) band1_part3_ok) band1_part4_ok) band1_part5_ok) band1_part6_ok) band1_part7_ok) band1_part8_ok)

end TruthMines.Results.UnitDistanceDensity19D
