import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateUpperResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper hypermetric resonance region `[47279206 / 65536, 55192862 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certUpperResonanceBandStart : Nat := 47279206

def certUpperResonanceBandEnd : Nat := 55192862

private def certUpperResonanceBandEntrySteps : List Nat := [
  693, 676, 661, 648, 636, 626, 618, 611, 606, 602, 601, 601, 601, 603, 606, 611,
  618, 626, 636, 648, 661, 676, 694, 712, 733, 756, 780, 807, 835, 866, 899, 934,
  971, 1011, 1053, 1097, 1144, 1194, 1246, 1301, 1358, 1418, 1481, 1547, 1615, 1686, 1760, 1836,
  1915, 1996, 2079, 2164, 2251, 2339, 2428, 2518, 2607, 2697, 2785, 2871, 2955, 3036, 3113, 3185,
  3252, 3313, 3367, 3413, 3451, 3480, 3500, 3510, 3501, 3482, 3454, 3417, 3371, 3318, 3258, 3192,
  3120, 3044, 2963, 2879, 2793, 2705, 2616, 2526, 2436, 2347, 2259, 2172, 2086, 2003, 1922, 1842,
  1766, 1691, 1620, 1551, 1485, 1422, 1361, 1303, 1248, 1195, 1145, 1098, 1053, 1011, 971, 933,
  897, 864, 833, 804, 777, 752, 729, 708, 688, 671, 655, 641, 629, 619, 610, 603,
  597, 593, 590, 590, 590, 591, 594, 598, 604, 612, 621, 632, 644, 659, 675, 693,
  713, 734, 758, 783, 810, 840, 872, 905, 941, 980, 1020, 1063, 1109, 1157, 1207, 1261,
  1316, 1375, 1436, 1500, 1567, 1637, 1709, 1784, 1861, 1941, 2023, 2107, 2193, 2281, 2370, 2459,
  2549, 2639, 2729, 2817, 2903, 2986, 3066, 3142, 3213, 3278, 3337, 3389, 3432, 3467, 3494, 3510,
  3514, 3501, 3479, 3447, 3407, 3359, 3303
]

private def certUpperResonanceBandEntryMidSteps : List Nat := [
  3241, 3172, 3098, 3019, 2937, 2852, 2765, 2676, 2586, 2496, 2406, 2316, 2228, 2141, 2056, 1973,
  1892, 1814, 1738, 1664, 1593, 1525, 1460, 1397, 1337, 1280, 1226, 1174, 1125, 1078, 1034, 992,
  952, 915, 880, 848, 817, 789, 762, 738, 715, 694, 675, 658, 643, 629, 617, 607,
  599, 592, 586, 582, 580, 580, 580, 581, 584, 588, 594, 602, 611, 622, 635, 649,
  665, 683, 703, 724, 747, 773, 800, 829, 861, 894, 930, 968, 1009, 1051, 1096, 1144,
  1195, 1248, 1303, 1361, 1422, 1486, 1553, 1622, 1694, 1769, 1846, 1926, 2008, 2092, 2178, 2266,
  2355, 2445, 2535, 2625, 2715, 2804, 2891, 2975, 3056, 3133, 3206, 3272, 3333, 3386, 3431, 3468,
  3496, 3514, 3521, 3510, 3489, 3459, 3420, 3373, 3318, 3256, 3188, 3114, 3036, 2954, 2869, 2781,
  2692, 2602, 2512, 2421, 2331, 2243, 2155, 2069, 1986, 1904, 1825, 1748, 1674, 1602, 1534, 1468,
  1404, 1344, 1286, 1231, 1179, 1129, 1081, 1037, 994, 954, 917, 881, 848, 817, 788, 761,
  736, 713, 691, 672, 654, 639, 624, 612, 601, 592, 584, 578, 574, 571, 570, 570,
  571, 573, 576, 582, 588, 597, 607, 619, 632, 648, 664, 683, 704, 726, 750, 776,
  804, 834, 867, 901, 938, 977, 1018
]

private def certUpperResonanceBandInitialSteps : List Nat := [
  1062, 1108, 1157, 1208, 1262, 1319, 1378, 1441, 1506, 1573, 1644, 1717, 1793, 1871, 1952, 2035,
  2120, 2207, 2296, 2385, 2476, 2567, 2657, 2747, 2836, 2922, 3006, 3086, 3162, 3233, 3298, 3356,
  3407, 3450, 3484, 3509, 3524, 3524, 3510, 3486, 3452, 3410, 3360, 3302, 3238, 3167, 3092, 3012,
  2928, 2842, 2753, 2663, 2573, 2482, 2391, 2301, 2213, 2125, 2040, 1957, 1875, 1797, 1721, 1647,
  1576, 1508, 1443, 1381, 1321, 1264, 1209, 1158, 1109, 1062, 1018, 976, 937, 900, 865, 833,
  802, 774, 747, 722, 700, 679, 660, 643, 627, 613, 601, 591, 582, 575, 569, 564,
  562, 561, 561, 562, 564, 568, 573, 580, 589, 599, 611, 624, 639, 656, 675, 695,
  718, 742, 768, 796, 826, 858, 893, 929, 968, 1009, 1053, 1099, 1148, 1199, 1253, 1309,
  1369, 1431, 1495, 1563, 1633, 1707, 1782, 1861, 1941, 2024, 2110, 2197, 2285, 2375, 2466, 2557,
  2649, 2739, 2828, 2915, 3000, 3081, 3158, 3230, 3296, 3355, 3407, 3451, 3486, 3512, 3529, 3531,
  3518, 3495, 3462, 3421, 3371, 3314, 3250, 3180, 3104, 3024, 2941, 2854, 2765, 2675, 2584, 2493,
  2402, 2311, 2222, 2134, 2048, 1965, 1883, 1804, 1727, 1653, 1582, 1513, 1447, 1384, 1324, 1267,
  1212, 1160, 1110, 1063, 1019, 977, 937, 900
]

private def certUpperResonanceBandInitialMidSteps : List Nat := [
  865, 831, 801, 772, 745, 720, 697, 676, 656, 639, 623, 609, 596, 585, 576, 568,
  562, 557, 554, 553, 553, 553, 555, 558, 563, 569, 577, 587, 598, 611, 625, 641,
  659, 679, 700, 724, 749, 776, 805, 836, 870, 905, 943, 983, 1026, 1071, 1118, 1168,
  1221, 1276, 1334, 1395, 1458, 1524, 1593, 1665, 1740, 1817, 1897, 1979, 2063, 2150, 2238, 2328,
  2418, 2510, 2602, 2693, 2783, 2872, 2958, 3042, 3122, 3197, 3266, 3329, 3386, 3434, 3474, 3506,
  3527, 3539, 3532, 3514, 3486, 3449, 3404, 3350, 3289, 3222, 3149, 3071, 2988, 2903, 2815, 2725,
  2634, 2542, 2451, 2359, 2269, 2180, 2093, 2008, 1925, 1844, 1766, 1690, 1617, 1547, 1479, 1415,
  1353, 1294, 1238, 1184, 1133, 1084, 1038, 995, 954, 915, 879, 844, 812, 782, 754, 728,
  704, 682, 661, 642, 626, 610, 597, 585, 574, 566, 558, 552, 548, 546, 545, 545,
  545, 547, 551, 556, 563, 571, 581, 593, 606, 621, 637, 655, 675, 697, 721, 746,
  774, 803, 834, 868, 904, 942, 982, 1025, 1070, 1118, 1168, 1221, 1277, 1335, 1396, 1460,
  1527, 1596, 1669, 1744, 1821, 1901, 1984, 2069, 2156, 2244, 2334, 2426, 2517, 2609, 2701, 2792,
  2881, 2968, 3051, 3131, 3206, 3276, 3339
]

private def certUpperResonanceBandLowerSteps : List Nat := [
  3395, 3443, 3483, 3513, 3535, 3546, 3537, 3518, 3490, 3452, 3406, 3351, 3289, 3221, 3147, 3068,
  2986, 2899, 2811, 2720, 2629, 2537, 2445, 2353, 2263, 2174, 2086, 2001, 1918, 1837, 1759, 1683,
  1610, 1540, 1472, 1408, 1346, 1287, 1231, 1177, 1126, 1077, 1032, 988, 947, 909, 872, 838,
  806, 776, 748, 722, 698, 675, 655, 636, 619, 604, 590, 578, 568, 559, 551, 546,
  541, 539, 538, 538, 538, 540, 543, 548, 555, 563, 573, 584, 597, 611, 628, 645,
  665, 687, 710, 735, 762, 791, 822, 855, 890, 928, 968, 1010, 1055, 1102, 1152, 1204,
  1259, 1317, 1377, 1441, 1507, 1576, 1647, 1722, 1799, 1879, 1961, 2046, 2132, 2221, 2311, 2402,
  2494, 2587, 2679, 2770, 2860, 2948, 3033, 3114, 3191, 3262, 3328, 3386, 3437, 3479, 3512, 3536,
  3550, 3547, 3530, 3504, 3469, 3424, 3371, 3311, 3244, 3171, 3093, 3011, 2925, 2837, 2746, 2655,
  2562, 2470, 2378, 2287, 2197, 2109, 2023, 1939, 1857, 1777, 1701, 1627, 1556, 1488, 1422, 1359,
  1300, 1242, 1188, 1136, 1087, 1040, 996, 955, 915, 878, 843, 810, 780, 751, 724, 700,
  677, 656, 636, 619, 603, 589, 576, 565, 555, 548, 541, 536, 533, 531, 531, 531,
  532, 535, 540, 545, 553, 562, 572, 584
]

private def certUpperResonanceBandLowerMidSteps : List Nat := [
  598, 613, 630, 649, 670, 692, 716, 742, 770, 800, 832, 866, 902, 941, 982, 1025,
  1071, 1120, 1170, 1224, 1280, 1339, 1401, 1466, 1533, 1604, 1677, 1753, 1831, 1912, 1996, 2081,
  2169, 2259, 2350, 2442, 2534, 2627, 2719, 2811, 2900, 2988, 3071, 3151, 3226, 3296, 3358, 3414,
  3461, 3500, 3530, 3550, 3558, 3548, 3527, 3496, 3457, 3408, 3352, 3289, 3219, 3143, 3063, 2979,
  2891, 2801, 2710, 2617, 2524, 2432, 2340, 2249, 2159, 2072, 1986, 1903, 1822, 1743, 1668, 1595,
  1525, 1457, 1393, 1331, 1273, 1216, 1163, 1112, 1064, 1018, 975, 934, 896, 860, 825, 793,
  764, 736, 710, 686, 664, 643, 625, 608, 592, 579, 567, 556, 547, 540, 534, 529,
  527, 525, 525, 526, 527, 531, 535, 542, 549, 559, 570, 582, 596, 612, 629, 649,
  669, 692, 717, 743, 772, 802, 834, 869, 906, 945, 986, 1030, 1077, 1126, 1177, 1231,
  1288, 1348, 1410, 1476, 1544, 1615, 1688, 1765, 1844, 1926, 2010, 2097, 2185, 2275, 2367, 2459,
  2552, 2645, 2738, 2829, 2919, 3006, 3090, 3169, 3244, 3312, 3374, 3429, 3475, 3512, 3540, 3558,
  3563, 3551, 3528, 3496, 3454, 3404, 3347, 3281, 3210, 3133, 3052, 2966, 2878, 2788, 2695, 2602,
  2509, 2416, 2324, 2233, 2144, 2056, 1970
]

private def certUpperResonanceBandCentralSteps : List Nat := [
  1887, 1807, 1729, 1653, 1581, 1511, 1444, 1380, 1318, 1260, 1204, 1151, 1101, 1053, 1008, 965,
  924, 886, 850, 816, 785, 755, 728, 702, 678, 656, 636, 618, 601, 586, 572, 560,
  550, 541, 534, 528, 524, 521, 520, 520, 520, 522, 526, 530, 537, 545, 554, 565,
  577, 592, 607, 625, 644, 665, 688, 712, 739, 767, 797, 830, 864, 901, 940, 982,
  1026, 1072, 1121, 1172, 1226, 1283, 1343, 1406, 1471, 1539, 1610, 1684, 1761, 1840, 1922, 2006,
  2093, 2181, 2272, 2364, 2457, 2550, 2644, 2737, 2829, 2919, 3006, 3090, 3170, 3246, 3315, 3377,
  3432, 3479, 3517, 3546, 3564, 3570, 3558, 3536, 3504, 3462, 3412, 3354, 3289, 3218, 3141, 3059,
  2973, 2885, 2794, 2701, 2608, 2514, 2421, 2328, 2237, 2147, 2059, 1973, 1890, 1808, 1730, 1654,
  1582, 1512, 1444, 1380, 1318, 1260, 1204, 1151, 1100, 1052, 1007, 964, 923, 885, 848, 815,
  783, 753, 725, 700, 676, 654, 633, 615, 598, 583, 569, 557, 546, 538, 530, 524,
  520, 517, 516, 516, 516, 518, 521, 525, 531, 539, 548, 559, 571, 585, 601, 618,
  637, 657, 680, 704, 730, 758, 788, 820, 854, 891, 930, 971, 1014, 1060, 1109, 1160,
  1213, 1270, 1329, 1391, 1456, 1524, 1595
]

private def certUpperResonanceBandCentralMidSteps : List Nat := [
  1668, 1744, 1823, 1905, 1989, 2075, 2164, 2254, 2346, 2439, 2533, 2627, 2721, 2813, 2904, 2993,
  3078, 3159, 3236, 3307, 3371, 3428, 3477, 3517, 3547, 3568, 3578, 3568, 3547, 3517, 3477, 3428,
  3372, 3307, 3237, 3160, 3079, 2994, 2905, 2814, 2722, 2628, 2534, 2440, 2347, 2255, 2164, 2076,
  1989, 1905, 1823, 1744, 1668, 1594, 1523, 1455, 1390, 1328, 1269, 1212, 1159, 1107, 1059, 1013,
  969, 928, 889, 853, 818, 786, 756, 728, 702, 677, 655, 634, 615, 598, 583, 569,
  556, 545, 536, 528, 522, 517, 514, 512, 512, 512, 513, 516, 520, 526, 533, 542,
  552, 564, 577, 593, 609, 628, 648, 670, 693, 719, 746, 776, 807, 841, 877, 915,
  955, 998, 1043, 1091, 1141, 1194, 1250, 1308, 1369, 1434, 1501, 1571, 1643, 1719, 1797, 1878,
  1962, 2048, 2136, 2226, 2318, 2411, 2505, 2599, 2693, 2787, 2879, 2969, 3055, 3139, 3217, 3290,
  3357, 3417, 3468, 3511, 3545, 3569, 3583, 3579, 3561, 3534, 3496, 3450, 3396, 3333, 3264, 3189,
  3109, 3024, 2936, 2846, 2753, 2659, 2565, 2471, 2377, 2284, 2193, 2103, 2016, 1931, 1848, 1768,
  1690, 1616, 1544, 1475, 1409, 1346, 1285, 1228, 1173, 1121, 1072, 1025, 980, 938, 899, 861,
  826, 793, 763, 734, 707, 682, 659, 638
]

private def certUpperResonanceBandUpperMidSteps : List Nat := [
  618, 601, 585, 570, 557, 546, 536, 527, 521, 516, 512, 510, 509, 509, 510, 512,
  516, 521, 527, 536, 546, 557, 570, 584, 600, 618, 638, 659, 682, 707, 734, 762,
  793, 826, 861, 898, 938, 980, 1024, 1071, 1120, 1172, 1227, 1285, 1345, 1408, 1474, 1543,
  1615, 1690, 1767, 1848, 1931, 2016, 2104, 2193, 2285, 2378, 2472, 2567, 2661, 2755, 2848, 2939,
  3028, 3113, 3194, 3269, 3339, 3401, 3456, 3503, 3540, 3568, 3586, 3589, 3575, 3551, 3517, 3474,
  3422, 3362, 3295, 3222, 3143, 3060, 2972, 2882, 2790, 2696, 2601, 2507, 2412, 2319, 2226, 2136,
  2047, 1961, 1877, 1796, 1717, 1641, 1568, 1498, 1431, 1367, 1305, 1247, 1191, 1138, 1087, 1039,
  994, 951, 911, 873, 837, 803, 771, 742, 714, 689, 665, 643, 623, 605, 588, 572,
  559, 547, 537, 528, 521, 515, 511, 508, 506, 507, 507, 508, 512, 516, 522, 530,
  539, 550, 562, 576, 591, 609, 627, 648, 670, 694, 721, 749, 779, 811, 845, 881,
  920, 961, 1004, 1050, 1099, 1150, 1204, 1260, 1320, 1382, 1447, 1515, 1586, 1660, 1736, 1816,
  1898, 1983, 2070, 2159, 2250, 2343, 2437, 2532, 2627, 2722, 2815, 2908, 2998, 3085, 3168, 3246,
  3318, 3384, 3442, 3492, 3533, 3565, 3587
]

private def certUpperResonanceBandUpperSteps : List Nat := [
  3598, 3589, 3568, 3538, 3498, 3449, 3392, 3327, 3256, 3178, 3096, 3010, 2920, 2828, 2734, 2640,
  2544, 2450, 2355, 2262, 2171, 2081, 1994, 1909, 1826, 1746, 1669, 1595, 1523, 1455, 1389, 1327,
  1267, 1210, 1156, 1104, 1056, 1009, 965, 924, 885, 848, 814, 781, 751, 723, 696, 672,
  649, 629, 609, 592, 576, 562, 549, 539, 529, 521, 515, 510, 507, 505, 505, 505,
  506, 508, 513, 518, 525, 534, 544, 556, 569, 584, 600, 619, 639, 660, 684, 709,
  736, 766, 797, 831, 866, 904, 944, 987, 1032, 1079, 1130, 1183, 1238, 1297, 1358, 1422,
  1489, 1559, 1632, 1708, 1787, 1868, 1952, 2039, 2127, 2218, 2311, 2405, 2500, 2595, 2690, 2785,
  2878, 2970, 3058, 3143, 3223, 3298, 3367, 3428, 3481, 3526, 3561, 3587, 3602, 3600, 3583, 3556,
  3519, 3473, 3419, 3356, 3287, 3211, 3130, 3045, 2956, 2864, 2770, 2676, 2580, 2485, 2390, 2296,
  2204, 2113, 2024, 1938, 1855, 1773, 1695, 1620, 1547, 1478, 1411, 1347, 1286, 1228, 1173, 1121,
  1071, 1023, 979, 936, 897, 859, 824, 791, 760, 731, 704, 679, 655, 634, 614, 596,
  580, 565, 552, 541, 531, 523, 516, 511, 507, 504, 504, 504, 504, 506, 510, 515,
  522, 530, 540, 551, 564, 578, 594, 612
]

private def certUpperResonanceBandOuterSteps : List Nat := [
  631, 652, 675, 700, 727, 756, 787, 819, 854, 892, 931, 973, 1017, 1064, 1114, 1166,
  1221, 1279, 1339, 1403, 1469, 1539, 1611, 1686, 1764, 1845, 1929, 2015, 2103, 2194, 2286, 2380,
  2475, 2571, 2666, 2762, 2856, 2948, 3038, 3124, 3206, 3283, 3354, 3418, 3474, 3521, 3559, 3588,
  3606, 3610, 3596, 3571, 3537, 3493, 3440, 3380, 3312, 3237, 3157, 3072, 2984, 2892, 2799, 2704,
  2608, 2512, 2417, 2322, 2229, 2138, 2049, 1961, 1877, 1795, 1716, 1639, 1566, 1495, 1428, 1363,
  1301, 1242, 1186, 1133, 1082, 1034, 989, 946, 906, 867, 832, 798, 766, 737, 709, 684,
  660, 638, 618, 600, 583, 568, 555, 543, 532, 524, 517, 511, 507, 504, 503, 503,
  503, 505, 509, 513, 520, 528, 537, 548, 560, 575, 590, 608, 627, 648, 670, 695,
  721, 750, 780, 813, 847, 884, 923, 965, 1009, 1055, 1105, 1157, 1211, 1269, 1329, 1392,
  1458, 1527, 1599, 1674, 1752, 1832, 1916, 2002, 2090, 2180, 2273, 2367, 2462, 2558, 2654, 2750,
  2845, 2938, 3029, 3116, 3199, 3277, 3349, 3414, 3472, 3521, 3561, 3591, 3611, 3618, 3605, 3582,
  3549, 3506, 3455, 3395, 3327, 3254, 3174, 3089, 3001, 2910, 2816, 2721, 2624, 2528, 2433, 2338,
  2244, 2152, 2062, 1974, 1889, 1806, 1727
]

private def certUpperResonanceBandFinalSteps : List Nat := [
  1650, 1576, 1505, 1436, 1371, 1309, 1250, 1193, 1139, 1088, 1040, 994, 951, 910, 871, 835,
  801, 769, 740, 712, 686, 662, 640, 620, 601, 584, 569, 556, 544, 533, 525, 517,
  511, 507, 504, 503, 503, 503, 505, 508, 513, 519, 527, 536, 547, 560, 574, 589,
  607, 626, 647, 669, 694, 720, 749, 779, 812, 846, 883, 922, 964, 1008, 1054, 1104,
  1156, 1210, 1268, 1328, 1391, 1458, 1527, 1599, 1674, 1752, 1833, 1916, 2002, 2091, 2182, 2275,
  2369, 2465, 2561, 2658, 2754, 2849, 2942, 3033, 3121, 3205, 3283, 3355, 3421, 3478, 3528, 3568,
  3598, 3618, 3624, 3612, 3589, 3555, 3512, 3460, 3400, 3332, 3258, 3178, 3093, 3004, 2912, 2818,
  2722, 2626, 2529, 2433, 2337, 2244, 2151, 2061, 1973, 1888, 1805, 1725, 1648, 1574, 1503, 1435,
  1370, 1307, 1248, 1191, 1137, 1086, 1038, 992, 949, 908, 870, 834, 800, 768, 738, 711,
  685, 661, 639, 619, 600, 584, 568, 555, 543, 533, 524, 517, 512, 507, 505, 504,
  504, 504, 506, 510, 514, 521, 529, 538, 549, 562, 576, 592, 610, 629, 651, 674,
  698, 725, 754, 785, 818, 853, 890, 930, 972, 1017, 1064, 1114, 1166, 1221, 1280, 1341,
  1405, 1472, 1542, 1614, 1690, 1769, 1851, 1935
]
def certUpperResonanceBandSteps : List Nat :=
  certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandCentralMidSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps ++ certUpperResonanceBandOuterSteps ++ certUpperResonanceBandFinalSteps

private theorem certUpperResonanceBand_entry_valid :
    checkBandChain20D cert20DGlobal 47279206 47958044 certUpperResonanceBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 47958044 48563248 certUpperResonanceBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_initial_valid :
    checkBandChain20D cert20DGlobal 48563248 49325786 certUpperResonanceBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 49325786 49931288 certUpperResonanceBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lower_valid :
    checkBandChain20D cert20DGlobal 49931288 50598190 certUpperResonanceBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 50598190 51336904 certUpperResonanceBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_central_valid :
    checkBandChain20D cert20DGlobal 51336904 51884180 certUpperResonanceBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 51884180 52632534 certUpperResonanceBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 52632534 53260388 certUpperResonanceBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_upper_valid :
    checkBandChain20D cert20DGlobal 53260388 53896050 certUpperResonanceBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_outer_valid :
    checkBandChain20D cert20DGlobal 53896050 54642828 certUpperResonanceBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_final_valid :
    checkBandChain20D cert20DGlobal 54642828 55192862 certUpperResonanceBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certUpperResonanceBand_valid :
    checkBandChain20D cert20DGlobal certUpperResonanceBandStart certUpperResonanceBandEnd certUpperResonanceBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 47279206 54642828 55192862
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandCentralMidSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps ++ certUpperResonanceBandOuterSteps) certUpperResonanceBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 47279206 53896050 54642828
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandCentralMidSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps) certUpperResonanceBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 47279206 53260388 53896050
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandCentralMidSteps ++ certUpperResonanceBandUpperMidSteps) certUpperResonanceBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 47279206 52632534 53260388
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandCentralMidSteps) certUpperResonanceBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 47279206 51884180 52632534
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps) certUpperResonanceBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 47279206 51336904 51884180
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps) certUpperResonanceBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 47279206 50598190 51336904
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps ++ certUpperResonanceBandLowerSteps) certUpperResonanceBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 47279206 49931288 50598190
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandInitialMidSteps) certUpperResonanceBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 47279206 49325786 49931288
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps ++ certUpperResonanceBandInitialSteps) certUpperResonanceBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 47279206 48563248 49325786
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandEntryMidSteps) certUpperResonanceBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 47279206 47958044 48563248
    (certUpperResonanceBandEntrySteps) certUpperResonanceBandEntryMidSteps
    certUpperResonanceBand_entry_valid certUpperResonanceBand_entrymid_valid) certUpperResonanceBand_initial_valid) certUpperResonanceBand_initialmid_valid) certUpperResonanceBand_lower_valid) certUpperResonanceBand_lowermid_valid) certUpperResonanceBand_central_valid) certUpperResonanceBand_centralmid_valid) certUpperResonanceBand_uppermid_valid) certUpperResonanceBand_upper_valid) certUpperResonanceBand_outer_valid) certUpperResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity20D
