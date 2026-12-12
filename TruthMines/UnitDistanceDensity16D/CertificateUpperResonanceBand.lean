import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateUpperResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper hypermetric resonance region `[4930542 / 16384, 6958454 / 16384]` (`655` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certUpperResonanceBandStart : Nat := 4930542

def certUpperResonanceBandEnd : Nat := 6958454

private def certUpperResonanceBandEntrySteps : List Nat := [
  510, 585, 680, 796, 934, 1100, 1293, 1518, 1773, 2054, 2353, 2653, 2928, 3143, 3255, 3131,
  2913, 2638, 2338, 2040, 1760, 1506, 1283, 1091, 927, 790, 675, 582, 508, 450, 405, 375,
  360, 358, 358, 370, 394, 433, 487, 556, 642, 749, 878, 1033, 1216, 1430, 1675, 1949,
  2246, 2551, 2842, 3087, 3248, 3207, 3019, 2757, 2460, 2155, 1864, 1599, 1363, 1158, 985, 838,
  715, 616, 536, 473, 425, 393, 375, 371, 371, 382, 406, 446, 500, 571, 659, 768,
  902
]

private def certUpperResonanceBandInitialSteps : List Nat := [
  1061, 1250, 1469, 1721, 2001, 2303, 2611, 2901, 3137, 3283, 3199, 2992, 2719, 2415, 2108, 1819,
  1557, 1326, 1126, 957, 815, 698, 604, 528, 468, 427, 400, 388, 388, 391, 410, 443,
  492, 557, 641, 744, 871, 1025, 1206, 1420, 1665, 1942, 2243, 2554, 2854, 3108, 3279, 3249,
  3059, 2793, 2489, 2180, 1883, 1613, 1374, 1167, 992, 845, 723, 626, 548, 486, 444, 417,
  407, 407, 412, 434, 470, 524, 596, 687, 799, 937, 1102, 1298, 1527, 1788, 2078, 2389,
  2703, 2990
]

private def certUpperResonanceBandLowerSteps : List Nat := [
  3215, 3327, 3193, 2960, 2669, 2356, 2047, 1759, 1502, 1277, 1085, 923, 789, 680, 593, 525,
  475, 444, 429, 429, 431, 449, 485, 538, 609, 701, 815, 955, 1123, 1323, 1556, 1822,
  2117, 2432, 2747, 3033, 3252, 3337, 3187, 2943, 2645, 2328, 2018, 1732, 1477, 1255, 1067, 909,
  778, 674, 590, 527, 483, 457, 448, 449, 459, 486, 532, 596, 681, 788, 920, 1080,
  1272, 1497, 1756, 2047, 2361, 2681, 2981, 3223, 3366, 3251, 3023, 2730, 2412, 2096, 1801, 1537,
  1307, 1111
]

private def certUpperResonanceBandLowerMidSteps : List Nat := [
  946, 811, 702, 614, 550, 504, 477, 470, 471, 482, 512, 562, 631, 722, 837, 978,
  1149, 1353, 1591, 1864, 2166, 2488, 2808, 3095, 3307, 3361, 3192, 2933, 2623, 2300, 1988, 1703,
  1450, 1232, 1048, 896, 772, 672, 596, 541, 506, 492, 492, 498, 523, 568, 634, 722,
  834, 973, 1142, 1345, 1582, 1854, 2157, 2481, 2804, 3097, 3317, 3383, 3218, 2958, 2647, 2320,
  2005, 1717, 1462, 1243, 1058, 905, 780, 681, 607, 554, 523, 512, 512, 523, 554, 607,
  681, 779
]

private def certUpperResonanceBandCentralSteps : List Nat := [
  903, 1055, 1240, 1460, 1716, 2005, 2323, 2653, 2969, 3234, 3403, 3332, 3111, 2818, 2491, 2166,
  1861, 1587, 1350, 1148, 980, 842, 732, 649, 588, 550, 533, 533, 538, 566, 615, 688,
  784, 907, 1059, 1244, 1465, 1721, 2013, 2333, 2666, 2985, 3252, 3423, 3347, 3122, 2824, 2494,
  2166, 1860, 1586, 1348, 1147, 980, 844, 736, 655, 597, 563, 551, 551, 562, 596, 654,
  735, 842, 977, 1143, 1344, 1582, 1857, 2165, 2497, 2830, 3133, 3364, 3439, 3268, 3000, 2679,
  2344, 2022
]

private def certUpperResonanceBandUpperMidSteps : List Nat := [
  1729, 1471, 1251, 1066, 914, 794, 701, 633, 590, 570, 570, 574, 602, 654, 731, 833,
  964, 1127, 1324, 1558, 1830, 2137, 2469, 2806, 3118, 3361, 3465, 3305, 3042, 2721, 2383, 2057,
  1759, 1496, 1272, 1084, 931, 808, 714, 647, 603, 585, 586, 592, 623, 679, 761, 870,
  1008, 1180, 1386, 1632, 1915, 2232, 2570, 2907, 3208, 3425, 3450, 3255, 2968, 2635, 2296, 1974,
  1684, 1432, 1218, 1040, 896, 783, 699, 641, 608, 600, 600, 618, 663, 732, 829, 955,
  1113, 1306
]

private def certUpperResonanceBandUpperSteps : List Nat := [
  1537, 1807, 2114, 2449, 2792, 3114, 3371, 3506, 3354, 3092, 2769, 2425, 2093, 1789, 1522, 1293,
  1102, 947, 824, 732, 666, 626, 612, 613, 627, 666, 732, 825, 948, 1104, 1295, 1523,
  1792, 2098, 2434, 2780, 3108, 3373, 3526, 3381, 3121, 2796, 2450, 2114, 1808, 1537, 1305, 1113,
  957, 833, 741, 675, 636, 625, 625, 641, 684, 754, 853, 982, 1145, 1344, 1583, 1861,
  2176, 2519, 2867, 3188, 3435, 3523, 3345, 3063, 2727, 2378, 2045, 1744, 1481, 1259, 1075, 927,
  812, 727
]

private def certUpperResonanceBandFinalSteps : List Nat := [
  669, 640, 639, 639, 665, 719, 801, 913, 1057, 1237, 1455, 1714, 2012, 2344, 2696, 3039,
  3333, 3528, 3466, 3229, 2912, 2563, 2216, 1896, 1612, 1368, 1165, 1000, 869, 770, 700, 658,
  644, 645, 660, 704, 775, 877, 1010, 1178, 1385, 1632, 1920, 2244, 2594, 2947, 3263, 3496,
  3529, 3324, 3023, 2676, 2323, 1991, 1694, 1438, 1223, 1046, 906, 798, 721, 672, 652, 653,
  662, 700, 767, 865, 994, 1157, 1359, 1602, 1886, 2209, 2559, 2915, 3241, 3489, 3558, 3364,
  3068, 2721
]
def certUpperResonanceBandSteps : List Nat :=
  certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps ++ certUpperResonanceBandFinalSteps

private theorem certUpperResonanceBand_entry_valid :
    checkBandChain16D cert16DGlobal 4930542 5142868 certUpperResonanceBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_initial_valid :
    checkBandChain16D cert16DGlobal 5142868 5380772 certUpperResonanceBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lower_valid :
    checkBandChain16D cert16DGlobal 5380772 5637498 certUpperResonanceBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 5637498 5860792 certUpperResonanceBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_central_valid :
    checkBandChain16D cert16DGlobal 5860792 6142582 certUpperResonanceBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 6142582 6382218 certUpperResonanceBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_upper_valid :
    checkBandChain16D cert16DGlobal 6382218 6673888 certUpperResonanceBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_final_valid :
    checkBandChain16D cert16DGlobal 6673888 6958454 certUpperResonanceBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certUpperResonanceBand_valid :
    checkBandChain16D cert16DGlobal certUpperResonanceBandStart certUpperResonanceBandEnd certUpperResonanceBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 4930542 6673888 6958454
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps) certUpperResonanceBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 4930542 6382218 6673888
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps) certUpperResonanceBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 4930542 6142582 6382218
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps) certUpperResonanceBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 4930542 5860792 6142582
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps) certUpperResonanceBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 4930542 5637498 5860792
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps) certUpperResonanceBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 4930542 5380772 5637498
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps) certUpperResonanceBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 4930542 5142868 5380772
    (certUpperResonanceBandEntrySteps) certUpperResonanceBandInitialSteps
    certUpperResonanceBand_entry_valid certUpperResonanceBand_initial_valid) certUpperResonanceBand_lower_valid) certUpperResonanceBand_lowermid_valid) certUpperResonanceBand_central_valid) certUpperResonanceBand_uppermid_valid) certUpperResonanceBand_upper_valid) certUpperResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity16D
