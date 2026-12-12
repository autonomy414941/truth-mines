import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateTertiaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
tertiary spectral trough `[1726700 / 65536, 2663632 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certTertiaryTroughBandStart : Nat := 1726700

def certTertiaryTroughBandEnd : Nat := 2663632

private def certTertiaryTroughBandEntrySteps : List Nat := [
  978, 983, 988, 993, 997, 1002, 1007, 1012, 1017, 1022, 1026, 1031, 1036, 1041, 1045, 1050,
  1055, 1059, 1064, 1068, 1073, 1077, 1081, 1085, 1089, 1093, 1096, 1100, 1103, 1107, 1110, 1113,
  1115, 1118, 1120, 1122, 1124, 1126, 1128, 1129, 1130, 1130, 1131, 1131, 1131, 1131, 1130, 1129,
  1128, 1127, 1125, 1123, 1121, 1118, 1115, 1112, 1109, 1106, 1102, 1098, 1093, 1089, 1084, 1078,
  1073, 1067, 1062, 1055, 1049, 1042, 1036, 1029, 1021, 1014, 1006, 999, 991, 982, 974, 966,
  957, 948, 939, 930, 921, 912, 903, 893, 884, 874, 865, 855, 845, 835, 825, 816
]

private def certTertiaryTroughBandInitialSteps : List Nat := [
  806, 796, 786, 776, 766, 756, 746, 736, 726, 716, 706, 697, 687, 677, 667, 658,
  648, 639, 629, 620, 610, 601, 592, 583, 574, 565, 556, 547, 539, 530, 522, 513,
  505, 497, 488, 480, 473, 465, 457, 449, 442, 434, 427, 420, 413, 405, 399, 392,
  385, 378, 372, 365, 359, 353, 346, 340, 334, 328, 323, 317, 311, 306, 300, 295,
  290, 284, 279, 274, 269, 265, 260, 255, 251, 246, 242, 237, 233, 229, 224, 220,
  216, 212, 209, 205, 201, 197, 194, 190, 187, 183, 180, 177, 174, 170, 167, 164,
  161
]

private def certTertiaryTroughBandLowerSteps : List Nat := [
  158, 156, 153, 150, 147, 145, 142, 139, 137, 134, 132, 130, 127, 125, 123, 121,
  118, 116, 114, 112, 110, 108, 106, 105, 103, 101, 99, 98, 96, 94, 93, 91,
  89, 88, 87, 85, 84, 82, 81, 80, 78, 77, 76, 75, 73, 72, 71, 70,
  69, 68, 67, 66, 65, 64, 63, 62, 61, 61, 60, 59, 58, 57, 57, 56,
  55, 55, 54, 53, 53, 52, 52, 51, 50, 50, 50, 49, 49, 48, 48, 47,
  47, 47, 46, 46, 46, 45, 45, 45, 44, 44, 44, 44, 44, 44, 43, 43,
  43
]

private def certTertiaryTroughBandLowerMidSteps : List Nat := [
  43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44,
  44, 44, 44, 44, 45, 45, 45, 45, 46, 46, 46, 47, 47, 47, 48, 48,
  49, 49, 50, 50, 51, 51, 52, 52, 53, 54, 54, 55, 56, 56, 57, 58,
  59, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73,
  74, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 90, 91, 93, 94, 96,
  98, 100, 101, 103, 105, 107, 109, 111, 113, 115, 117, 120, 122, 124, 126, 129,
  131
]

private def certTertiaryTroughBandCentralSteps : List Nat := [
  134, 136, 139, 142, 144, 147, 150, 153, 156, 159, 162, 165, 168, 172, 175, 178,
  182, 186, 189, 193, 197, 201, 205, 209, 213, 217, 221, 226, 230, 235, 239, 244,
  249, 254, 259, 264, 270, 275, 280, 286, 292, 298, 304, 310, 316, 322, 329, 335,
  342, 349, 356, 363, 370, 378, 385, 393, 401, 409, 417, 426, 434, 443, 452, 461,
  470, 479, 489, 498, 508, 518, 529, 539, 550, 561, 572, 583, 594, 606, 618, 630,
  642, 654, 667, 680, 693, 706, 719, 733, 747, 761, 775, 789, 804, 819, 833, 849
]

private def certTertiaryTroughBandUpperMidSteps : List Nat := [
  864, 879, 895, 911, 927, 943, 959, 975, 991, 1008, 1024, 1041, 1058, 1075, 1091, 1108,
  1125, 1142, 1159, 1175, 1192, 1209, 1225, 1241, 1257, 1273, 1289, 1305, 1320, 1335, 1349, 1364,
  1378, 1391, 1404, 1417, 1429, 1441, 1452, 1463, 1473, 1482, 1491, 1499, 1506, 1513, 1519, 1525,
  1529, 1533, 1536, 1538, 1539, 1538, 1538, 1536, 1534, 1530, 1526, 1522, 1516, 1510, 1503, 1495,
  1487, 1478, 1469, 1458, 1448, 1436, 1424, 1412, 1399, 1386, 1372, 1358, 1343, 1328, 1313, 1298,
  1282, 1266, 1250, 1233, 1217, 1200, 1183, 1166, 1149, 1132, 1115, 1098, 1082, 1065, 1048, 1031,
  1014
]

private def certTertiaryTroughBandUpperSteps : List Nat := [
  998, 981, 965, 949, 933, 917, 901, 886, 870, 855, 840, 826, 811, 797, 783, 769,
  756, 742, 729, 716, 704, 691, 679, 668, 656, 645, 634, 623, 612, 602, 592, 582,
  573, 563, 554, 545, 537, 529, 521, 513, 505, 498, 491, 484, 477, 471, 465, 459,
  453, 448, 442, 437, 432, 428, 424, 419, 415, 412, 408, 405, 402, 399, 396, 394,
  392, 390, 388, 386, 385, 384, 383, 382, 382, 381, 381, 381, 381, 382, 382, 383,
  384, 385, 386, 388, 389, 391, 394, 396, 399, 401, 405, 408, 411, 415, 419, 423,
  427
]

private def certTertiaryTroughBandFinalSteps : List Nat := [
  432, 437, 442, 447, 453, 458, 464, 471, 477, 484, 491, 498, 506, 513, 521, 530,
  538, 547, 556, 565, 575, 585, 595, 605, 616, 627, 638, 650, 661, 673, 686, 699,
  711, 725, 738, 752, 766, 780, 795, 810, 825, 841, 856, 872, 889, 905, 922, 939,
  956, 974, 991, 1009, 1027, 1046, 1064, 1083, 1102, 1120, 1139, 1158, 1177, 1197, 1216, 1235,
  1254, 1273, 1292, 1311, 1330, 1349, 1367, 1386, 1404, 1421, 1439, 1456, 1473, 1489, 1505, 1520,
  1535, 1549, 1563, 1576, 1589, 1601, 1612, 1622, 1632, 1641, 1649, 1656, 1663, 1668, 1673, 1677,
  1680
]
def certTertiaryTroughBandSteps : List Nat :=
  certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps ++ certTertiaryTroughBandFinalSteps

private theorem certTertiaryTroughBand_entry_valid :
    checkBandChain18D cert18DGlobal 1726700 1926544 certTertiaryTroughBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_initial_valid :
    checkBandChain18D cert18DGlobal 1926544 2008090 certTertiaryTroughBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lower_valid :
    checkBandChain18D cert18DGlobal 2008090 2023530 certTertiaryTroughBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 2023530 2036734 certTertiaryTroughBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_central_valid :
    checkBandChain18D cert18DGlobal 2036734 2111742 certTertiaryTroughBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 2111742 2362652 certTertiaryTroughBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_upper_valid :
    checkBandChain18D cert18DGlobal 2362652 2467802 certTertiaryTroughBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_final_valid :
    checkBandChain18D cert18DGlobal 2467802 2663632 certTertiaryTroughBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certTertiaryTroughBand_valid :
    checkBandChain18D cert18DGlobal certTertiaryTroughBandStart certTertiaryTroughBandEnd certTertiaryTroughBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 1726700 2467802 2663632
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps) certTertiaryTroughBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 1726700 2362652 2467802
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps) certTertiaryTroughBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 1726700 2111742 2362652
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps) certTertiaryTroughBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 1726700 2036734 2111742
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps) certTertiaryTroughBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 1726700 2023530 2036734
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps) certTertiaryTroughBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 1726700 2008090 2023530
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps) certTertiaryTroughBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 1726700 1926544 2008090
    (certTertiaryTroughBandEntrySteps) certTertiaryTroughBandInitialSteps
    certTertiaryTroughBand_entry_valid certTertiaryTroughBand_initial_valid) certTertiaryTroughBand_lower_valid) certTertiaryTroughBand_lowermid_valid) certTertiaryTroughBand_central_valid) certTertiaryTroughBand_uppermid_valid) certTertiaryTroughBand_upper_valid) certTertiaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity18D
