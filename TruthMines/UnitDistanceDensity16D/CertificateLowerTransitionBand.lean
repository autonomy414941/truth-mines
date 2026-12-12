import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateLowerTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower Hankel asymptotic transition region `[6958454 / 16384, 9248580 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certLowerTransitionBandStart : Nat := 6958454

def certLowerTransitionBandEnd : Nat := 9248580

private def certLowerTransitionBandEntrySteps : List Nat := [
  2365, 2028, 1726, 1464, 1244, 1064, 920, 809, 730, 680, 659, 659, 668, 705, 773, 870,
  1000, 1165, 1369, 1614, 1901, 2227, 2581, 2939, 3265, 3510, 3565, 3364, 3061, 2710, 2352, 2015,
  1713, 1452, 1234, 1055, 914, 805, 728, 680, 662, 663, 675, 717, 789, 891, 1027, 1199,
  1410, 1663, 1959, 2293, 2652, 3010, 3329, 3555, 3551, 3325, 3007, 2649, 2290, 1957, 1661, 1408,
  1197, 1026, 890, 788, 717, 677, 666, 666, 686, 735, 815, 927, 1072, 1256, 1480, 1747,
  2056
]

private def certLowerTransitionBandInitialSteps : List Nat := [
  2400, 2765, 3120, 3420, 3610, 3509, 3247, 2908, 2544, 2189, 1864, 1580, 1339, 1140, 980, 855,
  764, 703, 671, 672, 672, 702, 764, 856, 980, 1141, 1340, 1583, 1868, 2195, 2553, 2920,
  3261, 3525, 3618, 3425, 3123, 2766, 2399, 2053, 1743, 1475, 1251, 1068, 923, 812, 734, 686,
  668, 669, 682, 726, 801, 908, 1049, 1228, 1448, 1711, 2018, 2362, 2731, 3094, 3408, 3619,
  3556, 3302, 2965, 2596, 2234, 1901, 1610, 1362, 1158, 993, 864, 770, 706, 673, 670, 671,
  700, 760
]

private def certLowerTransitionBandLowerSteps : List Nat := [
  851, 975, 1136, 1336, 1579, 1867, 2196, 2558, 2930, 3277, 3546, 3642, 3446, 3138, 2776, 2405,
  2054, 1742, 1473, 1247, 1063, 918, 808, 730, 683, 667, 667, 682, 728, 804, 914, 1058,
  1241, 1465, 1734, 2047, 2398, 2772, 3138, 3451, 3653, 3559, 3291, 2944, 2569, 2205, 1873, 1583,
  1338, 1136, 974, 849, 757, 697, 668, 668, 669, 703, 766, 862, 992, 1158, 1365, 1616,
  1912, 2250, 2620, 2996, 3340, 3598, 3644, 3424, 3099, 2728, 2354, 2005, 1696, 1432, 1212, 1034,
  894, 788
]

private def certLowerTransitionBandLowerMidSteps : List Nat := [
  715, 673, 662, 662, 682, 734, 817, 933, 1084, 1275, 1508, 1788, 2111, 2471, 2851, 3217,
  3519, 3697, 3536, 3244, 2882, 2502, 2138, 1812, 1529, 1291, 1096, 941, 822, 737, 683, 660,
  660, 668, 707, 778, 881, 1018, 1194, 1411, 1673, 1982, 2332, 2710, 3089, 3424, 3659, 3630,
  3377, 3032, 2652, 2277, 1933, 1631, 1375, 1164, 993, 861, 763, 696, 662, 658, 658, 686,
  746, 836, 961, 1122, 1324, 1570, 1863, 2200, 2572, 2957, 3317, 3598, 3698, 3492, 3172, 2796,
  2413, 2053
]

private def certLowerTransitionBandCentralSteps : List Nat := [
  1734, 1461, 1233, 1048, 902, 792, 714, 667, 653, 653, 669, 716, 796, 908, 1055, 1243,
  1473, 1749, 2072, 2434, 2820, 3198, 3517, 3718, 3593, 3305, 2940, 2553, 2181, 1845, 1553, 1309,
  1108, 948, 825, 735, 678, 651, 652, 657, 693, 762, 862, 997, 1170, 1385, 1646, 1954,
  2305, 2688, 3076, 3425, 3676, 3675, 3426, 3079, 2692, 2309, 1957, 1649, 1387, 1171, 997, 861,
  761, 692, 655, 649, 649, 675, 733, 822, 945, 1105, 1306, 1552, 1846, 2184, 2560, 2953,
  3323
]

private def certLowerTransitionBandUpperMidSteps : List Nat := [
  3617, 3736, 3531, 3207, 2825, 2435, 2069, 1744, 1467, 1235, 1047, 900, 788, 709, 662, 646,
  646, 662, 710, 789, 901, 1050, 1238, 1471, 1750, 2077, 2445, 2838, 3223, 3548, 3752, 3619,
  3321, 2948, 2554, 2177, 1837, 1544, 1298, 1098, 938, 815, 727, 672, 646, 646, 653, 693,
  762, 866, 1005, 1182, 1403, 1670, 1986, 2346, 2736, 3130, 3480, 3724, 3687, 3419, 3057, 2662,
  2276, 1923, 1616, 1358, 1145, 975, 843, 747, 682, 650, 649, 649, 681, 744, 840, 971,
  1140, 1351
]

private def certLowerTransitionBandUpperSteps : List Nat := [
  1609, 1916, 2268, 2656, 3055, 3422, 3696, 3737, 3494, 3144, 2749, 2356, 1993, 1676, 1407, 1184,
  1006, 866, 763, 692, 655, 648, 648, 675, 734, 824, 950, 1114, 1320, 1572, 1873, 2222,
  2608, 3010, 3386, 3678, 3768, 3542, 3200, 2804, 2407, 2038, 1713, 1438, 1209, 1025, 881, 774,
  700, 660, 650, 650, 674, 731, 819, 943, 1105, 1309, 1560, 1860, 2208, 2595, 2999, 3380,
  3679, 3784, 3563, 3221, 2825, 2425, 2053, 1725, 1447, 1216, 1031, 886, 778, 705, 663, 654,
  654, 679
]

private def certLowerTransitionBandFinalSteps : List Nat := [
  737, 827, 953, 1117, 1325, 1579, 1883, 2235, 2626, 3032, 3412, 3706, 3785, 3551, 3202, 2801,
  2400, 2029, 1705, 1429, 1202, 1020, 878, 773, 703, 665, 661, 661, 691, 754, 850, 984,
  1156, 1372, 1637, 1952, 2314, 2713, 3120, 3490, 3759, 3761, 3496, 3129, 2722, 2324, 1960, 1645,
  1379, 1162, 988, 855, 759, 697, 667, 667, 673, 713, 786, 894, 1039, 1227, 1460, 1743,
  2076, 2454, 2862, 3265, 3610, 3829, 3694, 3382, 2991, 2581, 2191, 1843, 1545, 1296, 1096, 938,
  820, 736
]
def certLowerTransitionBandSteps : List Nat :=
  certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps ++ certLowerTransitionBandFinalSteps

private theorem certLowerTransitionBand_entry_valid :
    checkBandChain16D cert16DGlobal 6958454 7215106 certLowerTransitionBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_initial_valid :
    checkBandChain16D cert16DGlobal 7215106 7505764 certLowerTransitionBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lower_valid :
    checkBandChain16D cert16DGlobal 7505764 7805890 certLowerTransitionBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 7805890 8100282 certLowerTransitionBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_central_valid :
    checkBandChain16D cert16DGlobal 8100282 8366302 certLowerTransitionBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 8366302 8646820 certLowerTransitionBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_upper_valid :
    checkBandChain16D cert16DGlobal 8646820 8945292 certLowerTransitionBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_final_valid :
    checkBandChain16D cert16DGlobal 8945292 9248580 certLowerTransitionBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certLowerTransitionBand_valid :
    checkBandChain16D cert16DGlobal certLowerTransitionBandStart certLowerTransitionBandEnd certLowerTransitionBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 6958454 8945292 9248580
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps) certLowerTransitionBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 6958454 8646820 8945292
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps) certLowerTransitionBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 6958454 8366302 8646820
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps) certLowerTransitionBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 6958454 8100282 8366302
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps) certLowerTransitionBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 6958454 7805890 8100282
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps) certLowerTransitionBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 6958454 7505764 7805890
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps) certLowerTransitionBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 6958454 7215106 7505764
    (certLowerTransitionBandEntrySteps) certLowerTransitionBandInitialSteps
    certLowerTransitionBand_entry_valid certLowerTransitionBand_initial_valid) certLowerTransitionBand_lower_valid) certLowerTransitionBand_lowermid_valid) certLowerTransitionBand_central_valid) certLowerTransitionBand_uppermid_valid) certLowerTransitionBand_upper_valid) certLowerTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity16D
