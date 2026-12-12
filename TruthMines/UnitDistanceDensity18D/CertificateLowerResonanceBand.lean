import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateLowerResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower hypermetric resonance region `[5430566 / 65536, 8490838 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certLowerResonanceBandStart : Nat := 5430566

def certLowerResonanceBandEnd : Nat := 8490838

private def certLowerResonanceBandEntrySteps : List Nat := [
  3226, 3153, 3075, 2994, 2910, 2824, 2737, 2649, 2560, 2472, 2385, 2299, 2215, 2132, 2052, 1974,
  1899, 1827, 1758, 1692, 1629, 1570, 1513, 1460, 1410, 1363, 1320, 1279, 1242, 1208, 1178, 1150,
  1125, 1104, 1085, 1070, 1058, 1048, 1042, 1039, 1039, 1039, 1042, 1048, 1057, 1070, 1085, 1104,
  1125, 1151, 1179, 1211, 1246, 1284, 1326, 1372, 1421, 1474, 1530, 1591, 1655, 1723, 1795, 1870,
  1950, 2033, 2119, 2209, 2303, 2399, 2498, 2599, 2703, 2807, 2912, 3017, 3121, 3223, 3322, 3417,
  3508, 3592, 3669, 3738, 3797, 3846, 3883, 3908, 3915, 3902, 3875, 3837, 3787, 3726, 3655, 3576
]

private def certLowerResonanceBandInitialSteps : List Nat := [
  3489, 3395, 3296, 3192, 3086, 2977, 2868, 2758, 2649, 2540, 2434, 2330, 2229, 2131, 2036, 1945,
  1857, 1774, 1694, 1619, 1548, 1480, 1417, 1357, 1302, 1250, 1202, 1157, 1117, 1080, 1046, 1016,
  989, 966, 946, 929, 916, 906, 899, 895, 895, 895, 898, 904, 913, 926, 942, 961,
  984, 1010, 1040, 1074, 1111, 1152, 1196, 1245, 1298, 1355, 1416, 1482, 1552, 1627, 1707, 1791,
  1880, 1974, 2072, 2175, 2283, 2394, 2510, 2629, 2752, 2876, 3003, 3130, 3257, 3383, 3506, 3625,
  3738, 3845, 3942, 4029, 4105, 4166, 4213, 4244, 4250, 4230, 4194, 4142, 4075, 3995, 3903, 3800,
  3689
]

private def certLowerResonanceBandLowerSteps : List Nat := [
  3570, 3446, 3318, 3187, 3055, 2923, 2792, 2663, 2537, 2414, 2295, 2179, 2069, 1963, 1862, 1766,
  1674, 1588, 1507, 1430, 1358, 1291, 1228, 1170, 1116, 1066, 1021, 979, 940, 906, 875, 848,
  824, 804, 787, 773, 762, 755, 751, 750, 750, 753, 759, 768, 780, 796, 815, 837,
  863, 893, 926, 963, 1005, 1050, 1099, 1153, 1211, 1274, 1342, 1414, 1492, 1576, 1664, 1759,
  1859, 1965, 2077, 2194, 2317, 2446, 2579, 2718, 2860, 3006, 3155, 3305, 3455, 3604, 3749, 3890,
  4024, 4149, 4262, 4362, 4445, 4511, 4557, 4581, 4563, 4524, 4465, 4388, 4293, 4183, 4060, 3927,
  3786
]

private def certLowerResonanceBandLowerMidSteps : List Nat := [
  3638, 3486, 3331, 3177, 3023, 2871, 2722, 2577, 2437, 2302, 2172, 2049, 1931, 1819, 1714, 1614,
  1520, 1432, 1350, 1272, 1201, 1134, 1072, 1014, 961, 912, 868, 827, 790, 757, 728, 701,
  679, 659, 643, 630, 619, 612, 608, 607, 608, 610, 615, 624, 635, 650, 668, 689,
  713, 741, 773, 808, 847, 891, 938, 990, 1046, 1107, 1173, 1245, 1322, 1404, 1493, 1588,
  1689, 1797, 1912, 2033, 2162, 2298, 2440, 2589, 2745, 2906, 3072, 3242, 3414, 3588, 3761, 3932,
  4097, 4255, 4402, 4535, 4652, 4750, 4826, 4878, 4897, 4869, 4816, 4739, 4639, 4520, 4384, 4233,
  4072
]

private def certLowerResonanceBandCentralSteps : List Nat := [
  3903, 3729, 3551, 3373, 3196, 3022, 2851, 2686, 2527, 2374, 2228, 2089, 1958, 1833, 1716, 1606,
  1502, 1406, 1315, 1231, 1152, 1080, 1012, 950, 892, 839, 790, 746, 705, 668, 635, 605,
  578, 554, 534, 516, 501, 489, 480, 474, 470, 469, 469, 471, 475, 483, 492, 505,
  521, 539, 561, 586, 614, 645, 680, 718, 761, 807, 858, 913, 973, 1039, 1110, 1186,
  1269, 1357, 1453, 1556, 1665, 1783, 1908, 2042, 2184, 2334, 2492, 2659, 2833, 3014, 3201, 3394,
  3590, 3788, 3985, 4179, 4367, 4545, 4710, 4858, 4985, 5087, 5162, 5206, 5191, 5140, 5058, 4950
]

private def certLowerResonanceBandUpperMidSteps : List Nat := [
  4816, 4663, 4492, 4309, 4116, 3917, 3715, 3513, 3313, 3118, 2927, 2744, 2567, 2399, 2239, 2088,
  1945, 1811, 1686, 1568, 1458, 1355, 1260, 1172, 1089, 1013, 943, 878, 818, 762, 712, 665,
  622, 584, 548, 516, 487, 461, 438, 417, 399, 384, 371, 360, 351, 345, 341, 340,
  340, 340, 343, 348, 355, 365, 377, 391, 408, 427, 449, 473, 501, 532, 566, 603,
  644, 689, 738, 792, 850, 914, 983, 1058, 1139, 1226, 1320, 1422, 1532, 1650, 1777, 1912,
  2057, 2212, 2376, 2550, 2734, 2927, 3129, 3338, 3554, 3774, 3996, 4218, 4436, 4646, 4844, 5025,
  5185
]

private def certLowerResonanceBandUpperSteps : List Nat := [
  5319, 5422, 5490, 5507, 5462, 5381, 5266, 5121, 4951, 4761, 4556, 4340, 4116, 3890, 3664, 3441,
  3223, 3013, 2810, 2617, 2434, 2260, 2097, 1943, 1800, 1666, 1541, 1425, 1318, 1218, 1126, 1040,
  961, 889, 822, 760, 703, 651, 603, 559, 519, 483, 449, 419, 391, 367, 344, 324,
  306, 291, 277, 265, 255, 247, 241, 236, 233, 232, 232, 232, 234, 238, 244, 251,
  260, 271, 284, 299, 316, 335, 356, 380, 406, 436, 468, 503, 542, 584, 631, 681,
  737, 797, 863, 934, 1011, 1095, 1187, 1285, 1392, 1508, 1633, 1767, 1912, 2067, 2234, 2411,
  2600
]

private def certLowerResonanceBandFinalSteps : List Nat := [
  2801, 3012, 3234, 3465, 3704, 3948, 4196, 4443, 4685, 4918, 5137, 5335, 5506, 5646, 5748, 5808,
  5786, 5713, 5599, 5449, 5267, 5061, 4835, 4595, 4347, 4096, 3845, 3598, 3358, 3126, 2904, 2692,
  2493, 2305, 2128, 1964, 1810, 1668, 1536, 1414, 1301, 1196, 1100, 1012, 931, 856, 787, 724,
  666, 613, 565, 521, 480, 444, 410, 380, 352, 327, 304, 284, 266, 250, 236, 223,
  212, 203, 196, 190, 185, 182, 181, 180, 181, 182, 185, 189, 195, 202, 211, 222,
  234, 248, 264, 282, 302, 324, 349, 377, 407, 440, 477, 517, 561, 610, 662, 720,
  783
]
def certLowerResonanceBandSteps : List Nat :=
  certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps ++ certLowerResonanceBandFinalSteps

private theorem certLowerResonanceBand_entry_valid :
    checkBandChain18D cert18DGlobal 5430566 5846584 certLowerResonanceBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_initial_valid :
    checkBandChain18D cert18DGlobal 5846584 6272784 certLowerResonanceBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lower_valid :
    checkBandChain18D cert18DGlobal 6272784 6695670 certLowerResonanceBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 6695670 7107232 certLowerResonanceBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_central_valid :
    checkBandChain18D cert18DGlobal 7107232 7484404 certLowerResonanceBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 7484404 7819404 certLowerResonanceBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_upper_valid :
    checkBandChain18D cert18DGlobal 7819404 8126726 certLowerResonanceBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_final_valid :
    checkBandChain18D cert18DGlobal 8126726 8490838 certLowerResonanceBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certLowerResonanceBand_valid :
    checkBandChain18D cert18DGlobal certLowerResonanceBandStart certLowerResonanceBandEnd certLowerResonanceBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 5430566 8126726 8490838
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps) certLowerResonanceBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 5430566 7819404 8126726
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps) certLowerResonanceBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 5430566 7484404 7819404
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps) certLowerResonanceBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 5430566 7107232 7484404
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps) certLowerResonanceBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 5430566 6695670 7107232
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps) certLowerResonanceBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 5430566 6272784 6695670
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps) certLowerResonanceBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 5430566 5846584 6272784
    (certLowerResonanceBandEntrySteps) certLowerResonanceBandInitialSteps
    certLowerResonanceBand_entry_valid certLowerResonanceBand_initial_valid) certLowerResonanceBand_lower_valid) certLowerResonanceBand_lowermid_valid) certLowerResonanceBand_central_valid) certLowerResonanceBand_uppermid_valid) certLowerResonanceBand_upper_valid) certLowerResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity18D
