import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateLowerTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower Hankel asymptotic transition region `[55192862 / 65536, 63411758 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certLowerTransitionBandStart : Nat := 55192862

def certLowerTransitionBandEnd : Nat := 63411758

private def certLowerTransitionBandEntrySteps : List Nat := [
  2022, 2111, 2203, 2296, 2391, 2488, 2584, 2681, 2778, 2873, 2966, 3057, 3144, 3227, 3305, 3376,
  3440, 3496, 3544, 3582, 3610, 3628, 3630, 3615, 3589, 3553, 3508, 3454, 3391, 3321, 3245, 3164,
  3077, 2987, 2895, 2800, 2703, 2606, 2510, 2413, 2318, 2224, 2132, 2042, 1954, 1869, 1787, 1708,
  1631, 1557, 1487, 1419, 1354, 1293, 1234, 1178, 1125, 1074, 1026, 981, 939, 898, 861, 825,
  792, 760, 731, 704, 679, 655, 634, 614, 596, 580, 565, 552, 541, 531, 523, 516,
  511, 508, 505, 505, 505, 506, 508, 512, 518, 525, 533, 544, 555, 569, 583, 600,
  619, 639, 661, 684, 710, 738, 767, 799, 833, 869, 908, 949, 992, 1037, 1086, 1137,
  1191, 1248, 1307, 1370, 1435, 1504, 1575, 1649, 1727, 1807, 1890, 1976, 2064, 2155, 2248, 2342,
  2438, 2535, 2632, 2730, 2826, 2921, 3014, 3103, 3189, 3270, 3345, 3413, 3474, 3526, 3570, 3603,
  3627, 3639, 3631, 3610, 3580, 3539, 3489, 3431, 3364, 3291, 3212, 3128, 3039, 2947, 2853, 2757,
  2660, 2562, 2465, 2369, 2274, 2181, 2089, 2000, 1914, 1830, 1749, 1670, 1595, 1523, 1453, 1387,
  1324, 1263, 1206, 1151, 1099, 1050, 1004, 960, 918, 879, 842, 808, 776, 745, 717, 691,
  667, 644, 624, 605, 588, 573, 559
]

private def certLowerTransitionBandEntryMidSteps : List Nat := [
  547, 537, 528, 520, 515, 510, 508, 506, 507, 507, 509, 512, 517, 524, 532, 541,
  552, 565, 580, 596, 614, 633, 654, 678, 703, 730, 759, 790, 823, 859, 897, 937,
  980, 1025, 1072, 1123, 1176, 1232, 1291, 1353, 1418, 1485, 1556, 1630, 1707, 1786, 1869, 1954,
  2042, 2133, 2225, 2320, 2416, 2513, 2610, 2708, 2805, 2901, 2994, 3085, 3172, 3255, 3332, 3402,
  3465, 3520, 3566, 3603, 3629, 3644, 3641, 3623, 3595, 3557, 3509, 3452, 3387, 3315, 3237, 3154,
  3066, 2974, 2880, 2784, 2686, 2589, 2491, 2394, 2299, 2205, 2113, 2023, 1935, 1850, 1768, 1689,
  1613, 1540, 1470, 1403, 1338, 1277, 1219, 1164, 1111, 1061, 1014, 970, 927, 888, 851, 816,
  783, 752, 724, 697, 672, 649, 629, 610, 592, 577, 563, 550, 540, 531, 523, 517,
  513, 510, 509, 509, 509, 511, 514, 519, 525, 533, 543, 554, 567, 581, 597, 615,
  634, 656, 679, 704, 731, 760, 792, 825, 861, 899, 939, 982, 1027, 1075, 1125, 1179,
  1235, 1294, 1356, 1421, 1489, 1560, 1634, 1712, 1792, 1875, 1960, 2049, 2140, 2233, 2327, 2424,
  2521, 2619, 2717, 2814, 2910, 3004, 3095, 3183, 3265, 3342, 3413, 3475, 3530, 3576, 3611, 3637,
  3652, 3647, 3629, 3600, 3560, 3512, 3454
]

private def certLowerTransitionBandInitialSteps : List Nat := [
  3388, 3315, 3236, 3152, 3064, 2971, 2877, 2780, 2682, 2584, 2486, 2389, 2293, 2199, 2107, 2017,
  1930, 1845, 1763, 1684, 1607, 1534, 1464, 1397, 1333, 1272, 1214, 1159, 1107, 1057, 1010, 966,
  924, 885, 848, 813, 780, 750, 721, 695, 670, 648, 627, 609, 592, 576, 563, 551,
  540, 531, 524, 519, 514, 512, 511, 511, 512, 514, 517, 523, 529, 538, 548, 559,
  573, 587, 604, 622, 643, 665, 688, 714, 742, 772, 804, 838, 875, 913, 955, 998,
  1045, 1093, 1145, 1200, 1257, 1317, 1381, 1447, 1516, 1589, 1664, 1743, 1824, 1908, 1995, 2085,
  2177, 2271, 2366, 2464, 2562, 2660, 2758, 2856, 2951, 3045, 3135, 3221, 3301, 3376, 3444, 3504,
  3556, 3598, 3630, 3651, 3660, 3648, 3625, 3592, 3549, 3496, 3435, 3366, 3290, 3208, 3122, 3031,
  2938, 2842, 2744, 2646, 2548, 2450, 2353, 2257, 2163, 2072, 1982, 1896, 1812, 1731, 1653, 1578,
  1506, 1437, 1371, 1308, 1248, 1191, 1137, 1086, 1037, 992, 948, 907, 869, 833, 799, 768,
  738, 710, 685, 662, 640, 620, 602, 586, 572, 559, 548, 538, 530, 524, 519, 516,
  514, 514, 514, 515, 519, 523, 529, 537, 547, 558, 570, 585, 601, 618, 638, 659,
  683, 708, 735, 764, 796, 829, 865, 903
]

private def certLowerTransitionBandInitialMidSteps : List Nat := [
  944, 987, 1033, 1081, 1132, 1186, 1242, 1302, 1365, 1430, 1499, 1571, 1646, 1723, 1804, 1888,
  1975, 2064, 2155, 2249, 2345, 2442, 2540, 2639, 2738, 2836, 2932, 3027, 3118, 3205, 3288, 3365,
  3435, 3497, 3551, 3595, 3630, 3654, 3667, 3659, 3639, 3608, 3566, 3515, 3456, 3388, 3314, 3233,
  3147, 3057, 2964, 2868, 2770, 2672, 2573, 2474, 2377, 2281, 2186, 2094, 2004, 1916, 1831, 1750,
  1671, 1595, 1522, 1452, 1386, 1322, 1261, 1204, 1149, 1097, 1048, 1002, 958, 916, 877, 841,
  807, 775, 745, 717, 691, 667, 645, 625, 607, 591, 576, 563, 551, 542, 534, 527,
  522, 519, 517, 517, 517, 519, 522, 526, 532, 540, 550, 561, 573, 588, 604, 622,
  641, 663, 686, 712, 739, 769, 800, 834, 870, 909, 950, 993, 1039, 1088, 1139, 1193,
  1250, 1310, 1373, 1440, 1509, 1581, 1656, 1735, 1816, 1901, 1988, 2078, 2170, 2264, 2360, 2458,
  2557, 2656, 2755, 2853, 2950, 3044, 3135, 3222, 3305, 3381, 3450, 3511, 3564, 3608, 3641, 3664,
  3675, 3664, 3642, 3609, 3566, 3513, 3452, 3383, 3308, 3226, 3139, 3048, 2953, 2857, 2759, 2660,
  2560, 2462, 2364, 2268, 2173, 2081, 1991, 1904, 1819, 1738, 1659, 1583, 1511, 1442, 1376, 1312,
  1252, 1195, 1141, 1089, 1041, 994, 951
]

private def certLowerTransitionBandLowerSteps : List Nat := [
  910, 872, 836, 802, 770, 740, 713, 688, 664, 643, 623, 605, 589, 575, 563, 552,
  542, 535, 529, 524, 522, 520, 521, 521, 523, 527, 532, 538, 547, 557, 569, 582,
  597, 614, 633, 653, 676, 700, 726, 755, 785, 818, 853, 890, 930, 972, 1017, 1064,
  1115, 1167, 1223, 1282, 1344, 1408, 1476, 1547, 1621, 1698, 1779, 1862, 1948, 2037, 2128, 2222,
  2317, 2415, 2513, 2613, 2712, 2811, 2909, 3005, 3098, 3188, 3273, 3352, 3425, 3490, 3548, 3596,
  3634, 3662, 3678, 3677, 3660, 3632, 3593, 3545, 3488, 3422, 3348, 3269, 3184, 3094, 3001, 2905,
  2807, 2708, 2608, 2509, 2410, 2313, 2217, 2124, 2032, 1944, 1858, 1775, 1694, 1617, 1543, 1473,
  1405, 1340, 1279, 1220, 1165, 1112, 1062, 1015, 970, 928, 889, 852, 817, 784, 754, 725,
  699, 675, 653, 633, 614, 598, 583, 570, 558, 549, 541, 534, 529, 526, 524, 524,
  524, 526, 529, 534, 541, 549, 558, 570, 583, 598, 614, 633, 653, 675, 699, 726,
  754, 784, 817, 851, 889, 928, 970, 1015, 1062, 1112, 1165, 1220, 1279, 1340, 1405, 1473,
  1544, 1618, 1695, 1775, 1859, 1945, 2034, 2125, 2219, 2315, 2412, 2511, 2611, 2711, 2810, 2908,
  3005, 3099, 3189, 3274, 3354, 3428, 3494, 3552
]

private def certLowerTransitionBandLowerMidSteps : List Nat := [
  3600, 3639, 3668, 3685, 3685, 3668, 3640, 3602, 3553, 3496, 3430, 3357, 3277, 3192, 3102, 3008,
  2912, 2814, 2714, 2614, 2515, 2416, 2318, 2222, 2128, 2037, 1948, 1861, 1778, 1697, 1620, 1546,
  1475, 1407, 1342, 1281, 1222, 1166, 1114, 1064, 1016, 972, 930, 890, 853, 818, 785, 755,
  727, 701, 677, 655, 635, 616, 600, 585, 572, 561, 551, 543, 537, 533, 530, 528,
  528, 529, 530, 534, 539, 546, 554, 565, 576, 590, 605, 623, 642, 662, 685, 710,
  737, 766, 797, 830, 865, 903, 944, 987, 1032, 1081, 1132, 1186, 1242, 1302, 1365, 1431,
  1500, 1572, 1647, 1726, 1807, 1892, 1979, 2070, 2162, 2257, 2354, 2452, 2552, 2652, 2752, 2852,
  2950, 3046, 3138, 3227, 3311, 3389, 3460, 3524, 3578, 3624, 3659, 3683, 3696, 3687, 3665, 3633,
  3591, 3538, 3477, 3408, 3332, 3249, 3162, 3070, 2975, 2877, 2778, 2678, 2578, 2478, 2379, 2282,
  2186, 2093, 2002, 1914, 1828, 1746, 1667, 1591, 1518, 1448, 1381, 1318, 1257, 1200, 1145, 1093,
  1044, 998, 955, 914, 875, 839, 805, 774, 744, 717, 692, 669, 648, 629, 611, 596,
  582, 570, 559, 551, 544, 538, 535, 533, 532, 532, 534, 537, 541, 548, 555, 565,
  576, 589, 604, 621, 639, 660, 682
]

private def certLowerTransitionBandCentralSteps : List Nat := [
  706, 733, 761, 792, 824, 859, 897, 937, 979, 1024, 1072, 1123, 1176, 1232, 1291, 1354,
  1419, 1488, 1560, 1635, 1713, 1794, 1878, 1965, 2055, 2148, 2243, 2339, 2438, 2537, 2638, 2738,
  2838, 2937, 3034, 3128, 3218, 3303, 3382, 3455, 3520, 3576, 3624, 3660, 3686, 3701, 3696, 3677,
  3646, 3605, 3554, 3494, 3426, 3350, 3268, 3181, 3089, 2994, 2897, 2797, 2697, 2596, 2496, 2397,
  2299, 2203, 2109, 2017, 1929, 1843, 1760, 1680, 1603, 1529, 1459, 1392, 1327, 1266, 1208, 1153,
  1101, 1052, 1005, 962, 920, 881, 845, 811, 779, 750, 722, 697, 674, 652, 633, 615,
  600, 586, 574, 564, 555, 548, 543, 539, 537, 537, 537, 538, 541, 546, 553, 561,
  571, 582, 595, 611, 627, 646, 667, 690, 714, 741, 770, 801, 834, 870, 908, 949,
  992, 1037, 1086, 1137, 1191, 1249, 1309, 1372, 1438, 1508, 1581, 1657, 1736, 1818, 1903, 1991,
  2082, 2176, 2271, 2369, 2468, 2568, 2669, 2770, 2870, 2969, 3065, 3158, 3247, 3331, 3409, 3480,
  3543, 3597, 3642, 3676, 3699, 3710, 3699, 3676, 3642, 3598, 3544, 3481, 3410, 3332, 3248, 3159,
  3066, 2970, 2871, 2771, 2670, 2570, 2469, 2370, 2272, 2177, 2083, 1992, 1904, 1819, 1736, 1657,
  1581, 1509, 1439, 1373, 1309, 1249, 1192
]

private def certLowerTransitionBandCentralMidSteps : List Nat := [
  1138, 1087, 1038, 992, 949, 909, 871, 835, 802, 771, 742, 716, 691, 668, 648, 629,
  613, 598, 585, 573, 564, 556, 549, 545, 542, 541, 541, 542, 544, 548, 554, 561,
  570, 581, 594, 608, 624, 642, 662, 684, 708, 734, 762, 793, 825, 860, 897, 937,
  980, 1025, 1072, 1123, 1176, 1233, 1292, 1354, 1420, 1488, 1560, 1635, 1714, 1795, 1880, 1967,
  2058, 2151, 2246, 2344, 2443, 2543, 2644, 2745, 2846, 2946, 3043, 3138, 3228, 3314, 3394, 3468,
  3533, 3590, 3637, 3675, 3701, 3716, 3710, 3690, 3659, 3617, 3566, 3505, 3436, 3359, 3277, 3188,
  3096, 3000, 2901, 2801, 2700, 2599, 2498, 2398, 2300, 2203, 2109, 2017, 1928, 1842, 1758, 1678,
  1601, 1528, 1457, 1390, 1326, 1265, 1207, 1152, 1100, 1051, 1004, 961, 920, 881, 845, 811,
  779, 750, 723, 698, 676, 655, 636, 619, 603, 590, 579, 569, 561, 554, 550, 547,
  546, 546, 546, 549, 552, 558, 566, 575, 586, 598, 613, 629, 647, 668, 690, 714,
  740, 769, 799, 832, 867, 905, 945, 988, 1033, 1081, 1132, 1186, 1243, 1303, 1366, 1432,
  1502, 1574, 1650, 1729, 1811, 1897, 1985, 2076, 2170, 2266, 2364, 2463, 2564, 2666, 2767, 2868,
  2968, 3065, 3160, 3250, 3335, 3414, 3487, 3551
]

private def certLowerTransitionBandUpperMidSteps : List Nat := [
  3606, 3652, 3687, 3711, 3724, 3714, 3692, 3658, 3615, 3561, 3498, 3427, 3349, 3265, 3176, 3082,
  2985, 2886, 2785, 2683, 2582, 2481, 2381, 2282, 2186, 2092, 2000, 1912, 1826, 1743, 1663, 1587,
  1514, 1444, 1377, 1314, 1253, 1196, 1142, 1090, 1042, 996, 953, 912, 874, 838, 805, 774,
  746, 719, 695, 673, 652, 634, 618, 603, 590, 579, 570, 563, 557, 553, 551, 550,
  550, 552, 555, 559, 566, 574, 584, 596, 610, 625, 642, 662, 683, 706, 731, 759,
  789, 820, 855, 891, 931, 972, 1017, 1064, 1114, 1167, 1222, 1281, 1343, 1408, 1476, 1548,
  1623, 1701, 1782, 1866, 1954, 2044, 2137, 2232, 2330, 2429, 2530, 2632, 2734, 2836, 2936, 3035,
  3131, 3223, 3310, 3392, 3467, 3535, 3594, 3643, 3683, 3711, 3728, 3726, 3708, 3678, 3638, 3587,
  3527, 3459, 3383, 3300, 3212, 3120, 3023, 2924, 2824, 2722, 2620, 2518, 2418, 2318, 2221, 2126,
  2033, 1943, 1856, 1772, 1691, 1614, 1539, 1468, 1400, 1336, 1274, 1216, 1160, 1108, 1059, 1012,
  967, 926, 887, 851, 817, 786, 757, 729, 705, 682, 661, 642, 625, 610, 597, 586,
  576, 568, 562, 558, 556, 555, 555, 556, 559, 564, 570, 578, 588, 600, 613, 629,
  646, 665, 686, 709, 735, 762, 792
]

private def certLowerTransitionBandUpperSteps : List Nat := [
  824, 858, 895, 934, 976, 1021, 1068, 1118, 1171, 1227, 1286, 1349, 1414, 1483, 1554, 1630,
  1708, 1790, 1874, 1962, 2053, 2146, 2242, 2340, 2440, 2541, 2644, 2746, 2848, 2949, 3047, 3143,
  3236, 3323, 3405, 3480, 3547, 3605, 3654, 3693, 3720, 3736, 3732, 3713, 3682, 3640, 3588, 3527,
  3458, 3381, 3297, 3208, 3115, 3018, 2919, 2817, 2715, 2613, 2511, 2410, 2311, 2213, 2118, 2025,
  1935, 1849, 1765, 1684, 1607, 1532, 1462, 1394, 1330, 1268, 1210, 1155, 1103, 1054, 1007, 964,
  923, 884, 848, 815, 784, 755, 728, 703, 681, 661, 642, 626, 611, 598, 588, 579,
  571, 566, 562, 560, 560, 560, 562, 565, 570, 577, 586, 597, 609, 623, 640, 658,
  678, 700, 724, 751, 779, 810, 843, 879, 917, 957, 1001, 1047, 1095, 1147, 1202, 1260,
  1320, 1384, 1451, 1522, 1596, 1673, 1753, 1837, 1923, 2013, 2105, 2200, 2298, 2397, 2498, 2600,
  2703, 2805, 2907, 3007, 3105, 3200, 3290, 3374, 3453, 3524, 3587, 3640, 3683, 3716, 3737, 3744,
  3729, 3704, 3667, 3619, 3562, 3495, 3421, 3340, 3253, 3161, 3065, 2967, 2866, 2763, 2661, 2558,
  2456, 2356, 2257, 2161, 2067, 1976, 1887, 1802, 1720, 1641, 1565, 1493, 1423, 1358, 1295, 1235,
  1179, 1126, 1075, 1027, 983, 941, 901, 864
]

private def certLowerTransitionBandOuterSteps : List Nat := [
  830, 798, 768, 741, 715, 692, 671, 652, 635, 620, 606, 595, 585, 578, 572, 568,
  565, 565, 565, 566, 569, 574, 581, 589, 599, 612, 626, 642, 660, 680, 701, 725,
  752, 780, 811, 844, 879, 917, 958, 1001, 1047, 1096, 1147, 1202, 1260, 1321, 1385, 1452,
  1522, 1596, 1673, 1754, 1837, 1924, 2014, 2107, 2202, 2300, 2399, 2501, 2603, 2706, 2809, 2911,
  3012, 3110, 3205, 3295, 3380, 3459, 3530, 3593, 3647, 3690, 3723, 3744, 3751, 3736, 3710, 3673,
  3625, 3567, 3501, 3426, 3345, 3257, 3165, 3068, 2969, 2868, 2765, 2662, 2559, 2457, 2357, 2258,
  2161, 2067, 1975, 1887, 1801, 1719, 1640, 1564, 1492, 1423, 1357, 1294, 1235, 1179, 1125, 1075,
  1027, 982, 940, 901, 864, 830, 798, 769, 741, 716, 693, 673, 654, 637, 622, 609,
  598, 588, 581, 575, 572, 570, 570, 570, 571, 575, 580, 587, 596, 607, 620, 635,
  651, 670, 690, 713, 738, 765, 794, 826, 860, 896, 935, 977, 1021, 1068, 1118, 1171,
  1227, 1286, 1348, 1414, 1483, 1555, 1630, 1709, 1791, 1876, 1964, 2056, 2150, 2246, 2345, 2446,
  2548, 2651, 2755, 2858, 2960, 3059, 3157, 3250, 3339, 3421, 3497, 3565, 3625, 3674, 3713, 3741,
  3757, 3753, 3733, 3701, 3659, 3606, 3544
]

private def certLowerTransitionBandFinalSteps : List Nat := [
  3474, 3396, 3311, 3221, 3126, 3028, 2927, 2825, 2722, 2618, 2516, 2414, 2314, 2215, 2120, 2026,
  1936, 1849, 1764, 1683, 1606, 1531, 1460, 1393, 1328, 1267, 1209, 1154, 1102, 1053, 1007, 964,
  923, 885, 849, 816, 786, 757, 731, 707, 685, 666, 648, 632, 618, 606, 596, 588,
  582, 578, 575, 574, 574, 575, 578, 583, 590, 598, 609, 621, 635, 651, 669, 689,
  712, 736, 763, 791, 823, 856, 892, 931, 972, 1016, 1063, 1112, 1165, 1220, 1279, 1341,
  1406, 1475, 1546, 1621, 1700, 1781, 1866, 1954, 2046, 2140, 2236, 2335, 2436, 2538, 2641, 2745,
  2849, 2951, 3052, 3150, 3244, 3334, 3417, 3494, 3564, 3624, 3675, 3716, 3745, 3763, 3761, 3743,
  3712, 3671, 3619, 3558, 3488, 3410, 3326, 3236, 3141, 3043, 2942, 2840, 2736, 2633, 2529, 2427,
  2326, 2228, 2131, 2038, 1947, 1859, 1774, 1693, 1614, 1540, 1468, 1400, 1335, 1274, 1215, 1160,
  1108, 1059, 1012, 969, 928, 889, 854, 821, 790, 761, 735, 711, 689, 669, 652, 636,
  622, 610, 601, 593, 586, 582, 580, 579, 579, 580, 584, 589, 596, 604, 615, 628,
  642, 659, 677, 698, 721, 745, 773, 802, 834, 868, 905, 944, 986, 1031, 1078, 1129,
  1182, 1239, 1299, 1362, 1428, 1497, 1570, 1646
]
def certLowerTransitionBandSteps : List Nat :=
  certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandCentralMidSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps ++ certLowerTransitionBandOuterSteps ++ certLowerTransitionBandFinalSteps

private theorem certLowerTransitionBand_entry_valid :
    checkBandChain20D cert20DGlobal 55192862 55932252 certLowerTransitionBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 55932252 56602688 certLowerTransitionBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_initial_valid :
    checkBandChain20D cert20DGlobal 56602688 57205010 certLowerTransitionBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 57205010 57970780 certLowerTransitionBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lower_valid :
    checkBandChain20D cert20DGlobal 57970780 58588086 certLowerTransitionBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 58588086 59251632 certLowerTransitionBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_central_valid :
    checkBandChain20D cert20DGlobal 59251632 60020018 certLowerTransitionBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 60020018 60642516 certLowerTransitionBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 60642516 61315478 certLowerTransitionBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_upper_valid :
    checkBandChain20D cert20DGlobal 61315478 62093990 certLowerTransitionBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_outer_valid :
    checkBandChain20D cert20DGlobal 62093990 62780174 certLowerTransitionBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_final_valid :
    checkBandChain20D cert20DGlobal 62780174 63411758 certLowerTransitionBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certLowerTransitionBand_valid :
    checkBandChain20D cert20DGlobal certLowerTransitionBandStart certLowerTransitionBandEnd certLowerTransitionBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 55192862 62780174 63411758
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandCentralMidSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps ++ certLowerTransitionBandOuterSteps) certLowerTransitionBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 55192862 62093990 62780174
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandCentralMidSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps) certLowerTransitionBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 55192862 61315478 62093990
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandCentralMidSteps ++ certLowerTransitionBandUpperMidSteps) certLowerTransitionBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 55192862 60642516 61315478
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandCentralMidSteps) certLowerTransitionBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 55192862 60020018 60642516
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps) certLowerTransitionBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 55192862 59251632 60020018
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps) certLowerTransitionBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 55192862 58588086 59251632
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps ++ certLowerTransitionBandLowerSteps) certLowerTransitionBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 55192862 57970780 58588086
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandInitialMidSteps) certLowerTransitionBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 55192862 57205010 57970780
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps ++ certLowerTransitionBandInitialSteps) certLowerTransitionBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 55192862 56602688 57205010
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandEntryMidSteps) certLowerTransitionBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 55192862 55932252 56602688
    (certLowerTransitionBandEntrySteps) certLowerTransitionBandEntryMidSteps
    certLowerTransitionBand_entry_valid certLowerTransitionBand_entrymid_valid) certLowerTransitionBand_initial_valid) certLowerTransitionBand_initialmid_valid) certLowerTransitionBand_lower_valid) certLowerTransitionBand_lowermid_valid) certLowerTransitionBand_central_valid) certLowerTransitionBand_centralmid_valid) certLowerTransitionBand_uppermid_valid) certLowerTransitionBand_upper_valid) certLowerTransitionBand_outer_valid) certLowerTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity20D
