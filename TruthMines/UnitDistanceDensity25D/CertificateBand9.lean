import TruthMines.UnitDistanceDensity25D.CertificateData

/-! # Pure-Kernel Interval Certificate Band 9 of 10 for `ℝ²⁵` (`[1881664, 3055874] / 65536`) -/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

def band9Start : Nat := 1881664
def band9End : Nat := 3055874

private def band9Part1 : List Nat := [34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 36, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 46, 46, 46, 47, 47, 47, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 52, 52, 52, 53, 53, 54, 54, 55, 55, 55, 56, 56]
private def band9Part2 : List Nat := [57, 57, 58, 58, 60, 60, 60, 61, 61, 62, 62, 63, 63, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 76, 76, 78, 78, 79, 80, 80, 81, 82, 82, 83, 83, 85, 86, 86, 87, 88, 88, 89, 90, 92, 92, 93, 94, 94, 95, 96, 97, 97, 99, 100, 101, 102, 102, 103, 105, 106]
private def band9Part3 : List Nat := [107, 107, 108, 109, 111, 112, 113, 114, 114, 138, 139, 142, 143, 145, 146, 148, 149, 151, 153, 155, 156, 158, 159, 162, 163, 165, 166, 169, 171, 172, 175, 176, 179, 181, 182, 185, 186, 189, 191, 194, 195, 198, 199, 202, 204, 207, 210, 211, 214, 217, 218, 221, 224, 225, 228, 231, 234, 237, 238, 241, 244, 247, 250, 253, 255, 258, 261, 264, 267, 270, 272]
private def band9Part4 : List Nat := [275, 278, 282, 285, 288, 291, 295, 298, 301, 305, 308, 311, 315, 317, 322, 324, 329, 331, 336, 340, 342, 346, 351, 353, 357, 361, 366, 370, 372, 376, 380, 384, 388, 392, 396, 400, 405, 409, 413, 417, 421, 426, 430, 434, 439, 443, 448, 452, 457, 460, 465, 470, 474, 479, 484, 575, 582, 588, 595, 602, 607, 614, 621, 627, 634, 640, 647, 653, 660, 666]
private def band9Part5 : List Nat := [672, 678, 686, 692, 697, 705, 710, 717, 724, 729, 736, 742, 748, 754, 760, 766, 772, 778, 784, 789, 796, 801, 807, 812, 818, 823, 828, 833, 838, 843, 848, 997, 1003, 1010, 1015, 1021, 1027, 1032, 1037, 1042, 1047, 1051, 1055, 1060, 1064, 1067, 1071, 1074, 1077, 1080, 1083, 1085, 1087, 1090, 1091, 1093, 1094, 1096, 1097, 1098, 1098, 1099, 1275, 1276, 1276, 1275, 1275, 1274, 1273, 1272, 1270]
private def band9Part6 : List Nat := [1269, 1267, 1266, 1264, 1262, 1260, 1258, 1256, 1254, 1252, 1250, 1248, 1246, 1244, 1242, 1240, 1238, 1423, 1420, 1418, 1417, 1415, 1413, 1412, 1411, 1410, 1409, 1409, 1409, 1409, 1409, 1409, 1409, 1410, 1411, 1413, 1414, 1416, 1418, 1421, 1627, 1630, 1635, 1639, 1644, 1649, 1654, 1660, 1665, 1671, 1677, 1683, 1690, 1696, 1702, 1708, 1715, 1720, 1726, 1732, 1972, 1978, 1983, 1989, 1993, 1997, 2000, 2002, 2003, 2002]
private def band9Part7 : List Nat := [2000, 1997, 1992, 1986, 1980, 1971, 2212, 2197, 2181, 2163, 2143, 2122, 2098, 2074, 2046, 2018, 1990, 1958, 1927, 1893, 1859, 1823, 2002, 1958, 1909, 1862, 1816, 1769, 1720, 1670, 1622, 1577, 1527, 1480, 1437, 1392, 1347, 1301, 1258, 1215, 1176, 1136, 1096, 1056, 964, 930, 900, 869, 838, 811, 780, 753, 726, 703, 676, 654, 631, 608, 585, 566, 544, 525, 506, 488, 470, 451, 437, 419, 404, 391]
private def band9Part8 : List Nat := [376, 362, 349, 394, 321, 311, 298, 289, 279, 271, 261, 292, 238, 271, 261, 250, 240, 195, 191, 215, 210, 170, 165, 158, 153, 149, 146, 141, 138, 155, 150, 146, 143, 118, 114, 112, 109, 107, 123, 104, 102, 118, 97, 114, 112, 94, 111, 109, 109, 108, 108, 108, 108, 108, 109, 110, 111, 112, 114, 114, 116, 118, 121, 124, 127, 130, 133, 137, 140, 144, 148]
private def band9Part9 : List Nat := [156, 161, 165, 169, 179, 183, 188, 198, 203, 212, 223, 228, 238, 249, 259, 270, 280, 323, 341, 359, 371, 389, 408, 426, 451, 470, 495, 520, 545, 571, 602, 628, 659, 691, 729, 761, 799, 843, 881, 926, 970, 1020, 1071, 1121, 1178, 1234, 1296, 1358, 1426, 1493, 1560, 1639, 1710, 1793, 1875, 2156, 2262, 2373, 2487, 2599, 2714, 2830, 2953, 3072, 3190, 3306, 3416, 3873, 3997, 4116]
private def band9Part10 : List Nat := [4221, 4314, 4391, 4454, 4497, 4954, 4938, 4890, 4818, 4723, 4608, 4476, 4717, 3852, 3704, 3561, 3410, 3257, 3109, 2956, 2811, 2895, 2737, 2577, 2430, 2289, 2154, 2027, 1915, 1803, 1700, 1598, 1512, 1427, 1351, 1278, 1213, 1251, 1187, 1133, 1083, 1037, 1178, 1136, 1102, 1078, 1060, 1052, 1052, 1052, 1061, 1077, 1099, 1133, 1173, 1220, 1279, 1344, 1414, 1496, 1589, 1687, 1795, 1915, 2204, 2375, 2547, 2739, 2939, 3157, 3389]

def band9Widths : List Nat :=
  band9Part1 ++ band9Part2 ++ band9Part3 ++ band9Part4 ++ band9Part5 ++ band9Part6 ++ band9Part7 ++ band9Part8 ++ band9Part9 ++ band9Part10

private theorem band9_part1_ok :
    checkBandChain25D cert25D 1881664 1887796 band9Part1 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part2_ok :
    checkBandChain25D cert25D 1887796 1898780 band9Part2 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part3_ok :
    checkBandChain25D cert25D 1898780 1925336 band9Part3 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part4_ok :
    checkBandChain25D cert25D 1925336 1984940 band9Part4 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part5_ok :
    checkBandChain25D cert25D 1984940 2121126 band9Part5 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part6_ok :
    checkBandChain25D cert25D 2121126 2335652 band9Part6 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part7_ok :
    checkBandChain25D cert25D 2335652 2524822 band9Part7 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part8_ok :
    checkBandChain25D cert25D 2524822 2549000 band9Part8 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part9_ok :
    checkBandChain25D cert25D 2549000 2714674 band9Part9 = true :=
  checkBandChain25D_of_fast (by decide +kernel)
private theorem band9_part10_ok :
    checkBandChain25D cert25D 2714674 3055874 band9Part10 = true :=
  checkBandChain25D_of_fast (by decide +kernel)

theorem band9_ok :
    checkBandChain25D cert25D band9Start band9End band9Widths = true :=
  checkBandChain25D_append cert25D 1881664 2714674 3055874
    (band9Part1 ++ band9Part2 ++ band9Part3 ++ band9Part4 ++ band9Part5 ++ band9Part6 ++ band9Part7 ++ band9Part8 ++ band9Part9) band9Part10
    (checkBandChain25D_append cert25D 1881664 2549000 2714674
    (band9Part1 ++ band9Part2 ++ band9Part3 ++ band9Part4 ++ band9Part5 ++ band9Part6 ++ band9Part7 ++ band9Part8) band9Part9
    (checkBandChain25D_append cert25D 1881664 2524822 2549000
    (band9Part1 ++ band9Part2 ++ band9Part3 ++ band9Part4 ++ band9Part5 ++ band9Part6 ++ band9Part7) band9Part8
    (checkBandChain25D_append cert25D 1881664 2335652 2524822
    (band9Part1 ++ band9Part2 ++ band9Part3 ++ band9Part4 ++ band9Part5 ++ band9Part6) band9Part7
    (checkBandChain25D_append cert25D 1881664 2121126 2335652
    (band9Part1 ++ band9Part2 ++ band9Part3 ++ band9Part4 ++ band9Part5) band9Part6
    (checkBandChain25D_append cert25D 1881664 1984940 2121126
    (band9Part1 ++ band9Part2 ++ band9Part3 ++ band9Part4) band9Part5
    (checkBandChain25D_append cert25D 1881664 1925336 1984940
    (band9Part1 ++ band9Part2 ++ band9Part3) band9Part4
    (checkBandChain25D_append cert25D 1881664 1898780 1925336
    (band9Part1 ++ band9Part2) band9Part3
    (checkBandChain25D_append cert25D 1881664 1887796 1898780
    (band9Part1) band9Part2
    (band9_part1_ok) band9_part2_ok) band9_part3_ok) band9_part4_ok) band9_part5_ok) band9_part6_ok) band9_part7_ok) band9_part8_ok) band9_part9_ok) band9_part10_ok

end TruthMines.UnitDistanceDensity25D
