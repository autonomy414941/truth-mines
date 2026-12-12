import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateTertiaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
tertiary spectral trough `[581946 / 16384, 1737606 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certTertiaryTroughBandStart : Nat := 581946

def certTertiaryTroughBandEnd : Nat := 1737606

private def certTertiaryTroughBandEntrySteps : List Nat := [
  394, 384, 374, 366, 359, 353, 348, 345, 342, 341, 341, 342, 343, 346, 349, 355,
  361, 369, 378, 389, 401, 415, 430, 446, 465, 484, 506, 529, 554, 581, 609, 639,
  670, 704, 738, 774, 811, 850, 888, 927, 966, 1005, 1042, 1078, 1111, 1141, 1168, 1190,
  1207, 1219, 1219, 1212, 1200, 1181, 1157, 1128, 1095, 1058, 1019, 977, 934, 890, 846, 801,
  758, 715, 674, 634, 595, 558, 523, 490, 459, 429, 402, 376, 352, 329, 308, 289,
  271
]

private def certTertiaryTroughBandInitialSteps : List Nat := [
  254, 239, 225, 212, 201, 190, 181, 173, 166, 159, 154, 149, 146, 143, 141, 140,
  140, 140, 141, 143, 145, 149, 153, 159, 165, 172, 181, 190, 201, 213, 226, 240,
  256, 273, 292, 313, 336, 360, 387, 415, 446, 480, 516, 554, 595, 639, 685, 735,
  786, 841, 897, 955, 1014, 1074, 1133, 1191, 1247, 1299, 1346, 1386, 1418, 1441, 1450, 1441,
  1421, 1391, 1353, 1307, 1255, 1199, 1139, 1077, 1014, 952, 890, 830, 772, 717, 664, 614,
  567, 523
]

private def certTertiaryTroughBandLowerSteps : List Nat := [
  482, 444, 409, 376, 346, 318, 292, 268, 246, 226, 208, 191, 176, 162, 149, 137,
  127, 117, 109, 101, 94, 87, 82, 77, 72, 68, 65, 62, 60, 58, 57, 56,
  56, 56, 56, 57, 58, 60, 61, 64, 68, 71, 75, 80, 85, 92, 99, 107,
  115, 125, 135, 146, 159, 173, 189, 206, 224, 244, 267, 291, 318, 347, 378, 413,
  450, 491, 535, 583, 635, 690, 750, 813, 880, 951, 1024, 1100, 1177, 1255, 1331, 1403,
  1471, 1530
]

private def certTertiaryTroughBandLowerMidSteps : List Nat := [
  1580, 1617, 1641, 1634, 1610, 1573, 1523, 1462, 1394, 1320, 1243, 1164, 1086, 1008, 934, 862,
  795, 731, 672, 617, 567, 520, 478, 440, 405, 374, 346, 321, 299, 279, 263, 249,
  237, 228, 221, 216, 214, 214, 214, 216, 220, 227, 236, 247, 261, 278, 296, 318,
  343, 372, 404, 439, 479, 523, 572, 625, 683, 747, 816, 890, 969, 1053, 1141, 1232,
  1325, 1417, 1506, 1590, 1665, 1727, 1774, 1803, 1792, 1760, 1710, 1645, 1568, 1483, 1393, 1300,
  1207, 1117
]

private def certTertiaryTroughBandCentralSteps : List Nat := [
  1029, 947, 869, 797, 731, 671, 617, 568, 525, 487, 454, 426, 402, 383, 368, 357,
  351, 349, 349, 352, 358, 369, 385, 404, 429, 458, 493, 532, 577, 629, 686, 750,
  821, 899, 983, 1074, 1171, 1272, 1377, 1483, 1587, 1685, 1774, 1850, 1907, 1942, 1929, 1889,
  1828, 1749, 1658, 1558, 1453, 1348, 1244, 1144, 1050, 962, 881, 807, 741, 682, 631, 587,
  549, 518, 493, 475, 463, 457, 458, 458, 465, 478, 498, 524, 557, 596, 643, 698,
  760
]

private def certTertiaryTroughBandUpperMidSteps : List Nat := [
  830, 909, 996, 1091, 1194, 1304, 1418, 1536, 1652, 1764, 1866, 1953, 2019, 2059, 2044, 1997,
  1926, 1835, 1730, 1617, 1500, 1384, 1271, 1164, 1064, 973, 890, 816, 752, 696, 649, 610,
  579, 557, 542, 536, 536, 538, 548, 566, 592, 627, 670, 722, 783, 854, 934, 1024,
  1124, 1233, 1351, 1474, 1601, 1728, 1850, 1961, 2054, 2124, 2161, 2133, 2073, 1987, 1881, 1762,
  1637, 1509, 1385, 1266, 1155, 1053, 961, 879, 808, 748, 696, 655, 624, 602, 589, 586,
  587, 594
]

private def certTertiaryTroughBandUpperSteps : List Nat := [
  610, 636, 672, 718, 774, 841, 918, 1007, 1107, 1217, 1338, 1467, 1601, 1738, 1872, 1997,
  2104, 2188, 2239, 2223, 2164, 2075, 1962, 1835, 1700, 1563, 1430, 1302, 1184, 1077, 980, 895,
  822, 760, 709, 669, 639, 620, 612, 612, 615, 628, 652, 687, 733, 789, 858, 939,
  1031, 1136, 1253, 1381, 1518, 1661, 1806, 1948, 2078, 2188, 2270, 2312, 2275, 2200, 2095, 1968,
  1829, 1683, 1539, 1400, 1270, 1150, 1042, 947, 864, 794, 735, 688, 653, 629, 616, 614,
  615, 625
]

private def certTertiaryTroughBandFinalSteps : List Nat := [
  646, 679, 723, 779, 848, 929, 1023, 1131, 1251, 1383, 1526, 1676, 1829, 1979, 2117, 2235,
  2323, 2369, 2328, 2247, 2134, 1998, 1850, 1696, 1544, 1399, 1264, 1140, 1029, 932, 847, 776,
  716, 669, 634, 610, 598, 597, 597, 608, 631, 665, 711, 770, 841, 926, 1024, 1136,
  1261, 1399, 1549, 1706, 1866, 2023, 2167, 2289, 2377, 2414, 2364, 2272, 2148, 2002, 1844, 1683,
  1525, 1375, 1236, 1110, 998, 900, 815, 743, 684, 637, 601, 577, 565, 564, 564, 575,
  597, 631
]
def certTertiaryTroughBandSteps : List Nat :=
  certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps ++ certTertiaryTroughBandFinalSteps

private theorem certTertiaryTroughBand_entry_valid :
    checkBandChain16D cert16DGlobal 581946 689158 certTertiaryTroughBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_initial_valid :
    checkBandChain16D cert16DGlobal 689158 788192 certTertiaryTroughBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lower_valid :
    checkBandChain16D cert16DGlobal 788192 843524 certTertiaryTroughBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 843524 987364 certTertiaryTroughBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_central_valid :
    checkBandChain16D cert16DGlobal 987364 1123680 certTertiaryTroughBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 1123680 1321576 certTertiaryTroughBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_upper_valid :
    checkBandChain16D cert16DGlobal 1321576 1528758 certTertiaryTroughBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_final_valid :
    checkBandChain16D cert16DGlobal 1528758 1737606 certTertiaryTroughBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certTertiaryTroughBand_valid :
    checkBandChain16D cert16DGlobal certTertiaryTroughBandStart certTertiaryTroughBandEnd certTertiaryTroughBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 581946 1528758 1737606
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps) certTertiaryTroughBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 581946 1321576 1528758
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps) certTertiaryTroughBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 581946 1123680 1321576
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps) certTertiaryTroughBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 581946 987364 1123680
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps) certTertiaryTroughBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 581946 843524 987364
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps) certTertiaryTroughBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 581946 788192 843524
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps) certTertiaryTroughBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 581946 689158 788192
    (certTertiaryTroughBandEntrySteps) certTertiaryTroughBandInitialSteps
    certTertiaryTroughBand_entry_valid certTertiaryTroughBand_initial_valid) certTertiaryTroughBand_lower_valid) certTertiaryTroughBand_lowermid_valid) certTertiaryTroughBand_central_valid) certTertiaryTroughBand_uppermid_valid) certTertiaryTroughBand_upper_valid) certTertiaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity16D
