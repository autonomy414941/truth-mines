import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateUpperTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper Hankel asymptotic transition region `[9248580 / 16384, 11928034 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certUpperTransitionBandStart : Nat := 9248580

def certUpperTransitionBandEnd : Nat := 11928034

private def certUpperTransitionBandEntrySteps : List Nat := [
  688, 675, 675, 696, 751, 841, 967, 1134, 1345, 1604, 1915, 2274, 2673, 3086, 3468, 3757,
  3805, 3553, 3188, 2778, 2374, 2003, 1680, 1408, 1185, 1009, 874, 775, 714, 686, 686, 694,
  738, 815, 931, 1085, 1282, 1528, 1824, 2171, 2562, 2977, 3376, 3701, 3857, 3647, 3303, 2898,
  2486, 2103, 1766, 1479, 1244, 1056, 910, 803, 734, 699, 699, 702, 740, 815, 925, 1075,
  1270, 1512, 1805, 2151, 2541, 2957, 3362, 3696, 3878, 3676, 3335, 2929, 2514, 2127, 1786, 1496,
  1258
]

private def certUpperTransitionBandInitialSteps : List Nat := [
  1068, 921, 815, 745, 713, 713, 717, 757, 836, 952, 1109, 1309, 1560, 1863, 2218, 2616,
  3036, 3435, 3753, 3869, 3636, 3278, 2864, 2449, 2068, 1735, 1454, 1225, 1043, 905, 807, 747,
  724, 724, 739, 792, 882, 1013, 1186, 1406, 1677, 2001, 2376, 2789, 3209, 3587, 3852, 3808,
  3514, 3123, 2702, 2295, 1931, 1618, 1359, 1150, 988, 869, 788, 745, 742, 742, 779, 854,
  967, 1124, 1326, 1579, 1885, 2243, 2647, 3071, 3473, 3789, 3886, 3641, 3273, 2854, 2437, 2055,
  1724, 1446
]

private def certUpperTransitionBandLowerSteps : List Nat := [
  1221, 1044, 912, 820, 769, 757, 757, 786, 853, 962, 1112, 1309, 1557, 1858, 2213, 2614,
  3040, 3450, 3778, 3912, 3680, 3317, 2897, 2476, 2090, 1753, 1471, 1242, 1063, 929, 837, 786,
  775, 775, 807, 879, 992, 1150, 1354, 1611, 1922, 2288, 2697, 3126, 3528, 3836, 3896, 3632,
  3251, 2826, 2407, 2028, 1701, 1429, 1210, 1041, 918, 836, 798, 798, 801, 847, 934, 1066,
  1243, 1470, 1751, 2089, 2477, 2902, 3328, 3699, 3939, 3805, 3475, 3062, 2633, 2229, 1872, 1571,
  1325, 1132
]

private def certUpperTransitionBandLowerMidSteps : List Nat := [
  986, 886, 828, 814, 814, 844, 918, 1034, 1198, 1410, 1677, 2000, 2377, 2797, 3229, 3623,
  3906, 3881, 3583, 3183, 2751, 2335, 1964, 1649, 1390, 1184, 1029, 919, 856, 836, 836, 862,
  932, 1048, 1210, 1424, 1692, 2017, 2397, 2820, 3255, 3649, 3929, 3887, 3581, 3175, 2740, 2324,
  1955, 1642, 1385, 1184, 1032, 929, 871, 859, 859, 894, 976, 1103, 1281, 1510, 1796, 2140,
  2537, 2970, 3401, 3769, 3996, 3814, 3463, 3038, 2604, 2201, 1849, 1555, 1319, 1137, 1004, 920,
  882, 883
]

private def certUpperTransitionBandCentralSteps : List Nat := [
  894, 954, 1060, 1216, 1423, 1687, 2009, 2388, 2812, 3252, 3655, 3947, 3925, 3621, 3212, 2774,
  2354, 1981, 1665, 1408, 1207, 1060, 961, 910, 910, 910, 960, 1059, 1207, 1408, 1666, 1983,
  2358, 2780, 3222, 3634, 3941, 3958, 3665, 3260, 2820, 2395, 2017, 1696, 1435, 1231, 1081, 983,
  934, 934, 937, 991, 1095, 1251, 1461, 1729, 2058, 2444, 2875, 3318, 3718, 3997, 3926, 3602,
  3182, 2739, 2321, 1953, 1645, 1397, 1207, 1071, 986, 955, 955, 976, 1049, 1175, 1354, 1590,
  1887
]

private def certUpperTransitionBandUpperMidSteps : List Nat := [
  2244, 2656, 3100, 3533, 3888, 4043, 3798, 3414, 2973, 2536, 2140, 1801, 1524, 1306, 1145, 1039,
  985, 986, 987, 1044, 1154, 1318, 1539, 1821, 2165, 2566, 3008, 3451, 3833, 4069, 3881, 3518,
  3080, 2637, 2229, 1876, 1587, 1358, 1188, 1075, 1015, 1012, 1012, 1066, 1174, 1340, 1563, 1848,
  2196, 2601, 3046, 3490, 3867, 4093, 3874, 3501, 3059, 2616, 2210, 1862, 1577, 1354, 1192, 1085,
  1037, 1037, 1047, 1113, 1238, 1419, 1662, 1968, 2338, 2761, 3214, 3647, 3984, 4058, 3773, 3364,
  2913, 2477
]

private def certUpperTransitionBandUpperSteps : List Nat := [
  2090, 1764, 1502, 1303, 1164, 1083, 1061, 1061, 1100, 1198, 1353, 1570, 1851, 2197, 2602, 3050,
  3500, 3886, 4122, 3914, 3538, 3092, 2644, 2235, 1885, 1601, 1382, 1223, 1126, 1089, 1089, 1114,
  1201, 1347, 1555, 1828, 2166, 2567, 3013, 3468, 3867, 4124, 3959, 3593, 3148, 2696, 2281, 1925,
  1635, 1412, 1251, 1152, 1117, 1117, 1145, 1235, 1389, 1605, 1887, 2236, 2646, 3099, 3552, 3936,
  4155, 3921, 3533, 3080, 2630, 2224, 1880, 1602, 1392, 1247, 1164, 1147, 1147, 1196, 1309, 1485,
  1728, 2039
]

private def certUpperTransitionBandFinalSteps : List Nat := [
  2415, 2849, 3310, 3746, 4075, 4095, 3781, 3353, 2893, 2457, 2076, 1761, 1516, 1336, 1224, 1176,
  1176, 1197, 1285, 1437, 1657, 1945, 2302, 2721, 3180, 3634, 4008, 4169, 3906, 3500, 3039, 2591,
  2191, 1857, 1592, 1397, 1269, 1209, 1209, 1219, 1298, 1443, 1657, 1941, 2295, 2712, 3172, 3630,
  4011, 4192, 3934, 3529, 3067, 2615, 2213, 1878, 1613, 1418, 1292, 1237, 1237, 1254, 1340, 1497,
  1723, 2021, 2389, 2818, 3284, 3735, 4090, 4171, 3871, 3444, 2978, 2533, 2144, 1825, 1578, 1402,
  1297, 1264
]
def certUpperTransitionBandSteps : List Nat :=
  certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps ++ certUpperTransitionBandFinalSteps

private theorem certUpperTransitionBand_entry_valid :
    checkBandChain16D cert16DGlobal 9248580 9550950 certUpperTransitionBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_initial_valid :
    checkBandChain16D cert16DGlobal 9550950 9858150 certUpperTransitionBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lower_valid :
    checkBandChain16D cert16DGlobal 9858150 10171002 certUpperTransitionBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 10171002 10487876 certUpperTransitionBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_central_valid :
    checkBandChain16D cert16DGlobal 10487876 10813208 certUpperTransitionBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 10813208 11187604 certUpperTransitionBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_upper_valid :
    checkBandChain16D cert16DGlobal 11187604 11534444 certUpperTransitionBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_final_valid :
    checkBandChain16D cert16DGlobal 11534444 11928034 certUpperTransitionBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certUpperTransitionBand_valid :
    checkBandChain16D cert16DGlobal certUpperTransitionBandStart certUpperTransitionBandEnd certUpperTransitionBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 9248580 11534444 11928034
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps) certUpperTransitionBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 9248580 11187604 11534444
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps) certUpperTransitionBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 9248580 10813208 11187604
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps) certUpperTransitionBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 9248580 10487876 10813208
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps) certUpperTransitionBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 9248580 10171002 10487876
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps) certUpperTransitionBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 9248580 9858150 10171002
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps) certUpperTransitionBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 9248580 9550950 9858150
    (certUpperTransitionBandEntrySteps) certUpperTransitionBandInitialSteps
    certUpperTransitionBand_entry_valid certUpperTransitionBand_initial_valid) certUpperTransitionBand_lower_valid) certUpperTransitionBand_lowermid_valid) certUpperTransitionBand_central_valid) certUpperTransitionBand_uppermid_valid) certUpperTransitionBand_upper_valid) certUpperTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity16D
