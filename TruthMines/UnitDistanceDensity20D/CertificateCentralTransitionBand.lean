import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateCentralTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
central Hankel asymptotic transition region `[63411758 / 65536, 72352918 / 65536]` (`2392` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certCentralTransitionBandStart : Nat := 63411758

def certCentralTransitionBandEnd : Nat := 72352918

private def certCentralTransitionBandEntrySteps : List Nat := [
  1726, 1809, 1895, 1984, 2077, 2172, 2269, 2369, 2471, 2574, 2678, 2782, 2885, 2988, 3088, 3185,
  3278, 3367, 3449, 3524, 3591, 3648, 3696, 3733, 3759, 3773, 3763, 3741, 3707, 3661, 3606, 3542,
  3469, 3388, 3302, 3210, 3113, 3014, 2912, 2809, 2705, 2601, 2497, 2395, 2295, 2197, 2101, 2008,
  1918, 1831, 1747, 1667, 1589, 1516, 1445, 1378, 1315, 1254, 1197, 1142, 1091, 1043, 998, 955,
  915, 878, 843, 811, 781, 754, 728, 705, 684, 665, 648, 634, 621, 610, 601, 594,
  589, 585, 584, 584, 584, 587, 591, 597, 605, 615, 627, 641, 656, 674, 694, 716,
  740, 767, 795, 826, 860, 896, 934, 976, 1020, 1066, 1116, 1169, 1225, 1283, 1346, 1411,
  1480, 1552, 1627, 1706, 1788, 1874, 1962, 2054, 2149, 2246, 2346, 2447, 2550, 2654, 2758, 2863,
  2966, 3067, 3165, 3260, 3350, 3434, 3511, 3581, 3641, 3692, 3732, 3760, 3777, 3774, 3754, 3723,
  3680, 3627, 3564, 3493, 3414, 3328, 3237, 3142, 3042, 2941, 2837, 2733, 2628, 2525, 2422, 2321,
  2222, 2125, 2031, 1940, 1852, 1768, 1686, 1608, 1534, 1462, 1395, 1330, 1269, 1210, 1155, 1104,
  1055, 1009, 966, 925, 887, 852, 819, 789, 761, 736, 712, 691, 672, 654, 639, 626,
  615, 606, 599, 593, 590, 589, 589
]

private def certCentralTransitionBandEntryMidSteps : List Nat := [
  589, 591, 595, 602, 610, 620, 632, 645, 661, 679, 699, 721, 746, 772, 801, 833,
  866, 903, 942, 983, 1028, 1075, 1125, 1178, 1234, 1294, 1356, 1422, 1492, 1565, 1641, 1720,
  1803, 1889, 1979, 2071, 2166, 2264, 2364, 2466, 2570, 2674, 2779, 2883, 2987, 3088, 3186, 3280,
  3370, 3453, 3529, 3598, 3657, 3706, 3744, 3771, 3786, 3778, 3756, 3722, 3678, 3623, 3558, 3485,
  3405, 3318, 3225, 3128, 3028, 2926, 2822, 2717, 2612, 2509, 2406, 2305, 2206, 2109, 2016, 1925,
  1838, 1754, 1673, 1595, 1521, 1450, 1383, 1319, 1258, 1201, 1146, 1095, 1047, 1001, 959, 919,
  881, 847, 815, 785, 758, 732, 710, 689, 670, 654, 639, 627, 616, 608, 601, 597,
  594, 593, 593, 594, 597, 602, 609, 618, 629, 642, 657, 673, 692, 713, 737, 762,
  790, 820, 853, 888, 925, 966, 1009, 1055, 1104, 1156, 1211, 1269, 1330, 1395, 1463, 1534,
  1609, 1687, 1769, 1854, 1942, 2033, 2127, 2224, 2324, 2426, 2529, 2633, 2738, 2843, 2947, 3050,
  3150, 3246, 3338, 3425, 3504, 3576, 3640, 3693, 3736, 3768, 3788, 3790, 3773, 3744, 3704, 3653,
  3592, 3522, 3444, 3359, 3268, 3173, 3073, 2972, 2868, 2763, 2658, 2553, 2449, 2347, 2247, 2150,
  2055, 1963, 1874, 1788, 1705, 1626, 1551
]

private def certCentralTransitionBandInitialSteps : List Nat := [
  1479, 1410, 1345, 1282, 1224, 1168, 1116, 1066, 1020, 976, 935, 897, 861, 828, 798, 770,
  744, 720, 699, 679, 662, 647, 634, 623, 614, 607, 602, 599, 598, 598, 598, 601,
  606, 612, 621, 631, 644, 658, 675, 694, 715, 738, 763, 791, 821, 853, 888, 925,
  966, 1009, 1055, 1103, 1155, 1210, 1268, 1329, 1394, 1462, 1533, 1608, 1686, 1768, 1853, 1941,
  2033, 2127, 2224, 2324, 2426, 2530, 2634, 2740, 2845, 2950, 3053, 3153, 3250, 3342, 3429, 3509,
  3582, 3645, 3699, 3742, 3774, 3794, 3797, 3780, 3751, 3711, 3659, 3598, 3528, 3450, 3364, 3273,
  3178, 3078, 2976, 2871, 2766, 2661, 2556, 2452, 2349, 2249, 2151, 2056, 1964, 1875, 1789, 1706,
  1627, 1552, 1479, 1411, 1345, 1283, 1224, 1168, 1116, 1067, 1020, 976, 936, 898, 862, 829,
  799, 771, 745, 722, 700, 681, 665, 650, 637, 626, 617, 611, 606, 603, 602, 602,
  603, 606, 611, 618, 627, 638, 651, 667, 684, 703, 724, 748, 774, 803, 833, 867,
  902, 941, 982, 1026, 1073, 1123, 1176, 1232, 1291, 1354, 1419, 1489, 1562, 1638, 1717, 1801,
  1887, 1977, 2069, 2165, 2264, 2365, 2467, 2572, 2677, 2783, 2888, 2993, 3095, 3195, 3290, 3381,
  3466, 3543, 3613, 3673, 3723, 3762, 3790, 3805
]

private def certCentralTransitionBandInitialMidSteps : List Nat := [
  3799, 3777, 3743, 3698, 3643, 3578, 3504, 3422, 3334, 3241, 3143, 3042, 2939, 2834, 2728, 2622,
  2517, 2414, 2312, 2212, 2115, 2021, 1929, 1841, 1757, 1675, 1597, 1523, 1452, 1385, 1320, 1260,
  1202, 1148, 1097, 1048, 1003, 961, 921, 884, 850, 818, 789, 762, 737, 715, 694, 676,
  661, 647, 635, 625, 618, 612, 608, 607, 607, 607, 609, 614, 620, 628, 638, 651,
  665, 682, 700, 721, 744, 769, 797, 827, 860, 895, 932, 973, 1016, 1062, 1111, 1164,
  1219, 1277, 1339, 1404, 1473, 1545, 1620, 1699, 1782, 1868, 1957, 2049, 2144, 2242, 2343, 2446,
  2550, 2656, 2762, 2868, 2973, 3076, 3177, 3274, 3366, 3453, 3532, 3604, 3667, 3719, 3761, 3791,
  3810, 3808, 3789, 3758, 3715, 3662, 3598, 3526, 3446, 3359, 3267, 3169, 3068, 2965, 2860, 2754,
  2648, 2542, 2438, 2335, 2235, 2137, 2042, 1950, 1861, 1775, 1693, 1614, 1539, 1467, 1399, 1334,
  1273, 1214, 1160, 1108, 1059, 1013, 970, 930, 892, 858, 825, 796, 768, 744, 721, 700,
  682, 666, 652, 640, 630, 622, 617, 613, 611, 611, 611, 614, 618, 624, 632, 643,
  655, 669, 686, 705, 726, 749, 774, 802, 833, 865, 901, 939, 980, 1023, 1070, 1119,
  1172, 1228, 1287, 1349, 1415, 1484, 1556
]

private def certCentralTransitionBandLowerSteps : List Nat := [
  1633, 1712, 1795, 1882, 1971, 2064, 2160, 2259, 2360, 2463, 2568, 2674, 2781, 2887, 2992, 3095,
  3196, 3293, 3385, 3470, 3549, 3620, 3681, 3733, 3773, 3802, 3818, 3813, 3792, 3758, 3714, 3658,
  3593, 3519, 3438, 3350, 3256, 3157, 3056, 2951, 2846, 2739, 2633, 2527, 2423, 2321, 2220, 2123,
  2028, 1936, 1848, 1762, 1681, 1602, 1527, 1456, 1388, 1324, 1263, 1206, 1151, 1100, 1052, 1006,
  964, 924, 887, 853, 821, 792, 766, 741, 719, 699, 681, 666, 652, 641, 632, 625,
  620, 616, 615, 615, 616, 619, 624, 631, 640, 651, 664, 680, 697, 717, 739, 763,
  790, 819, 850, 884, 921, 960, 1002, 1047, 1095, 1146, 1201, 1258, 1319, 1383, 1450, 1521,
  1596, 1674, 1755, 1840, 1929, 2020, 2115, 2213, 2313, 2416, 2520, 2626, 2732, 2839, 2945, 3050,
  3152, 3251, 3346, 3435, 3518, 3593, 3659, 3716, 3762, 3796, 3818, 3825, 3810, 3782, 3743, 3692,
  3631, 3561, 3482, 3397, 3305, 3208, 3108, 3004, 2899, 2792, 2686, 2579, 2474, 2370, 2269, 2169,
  2073, 1980, 1889, 1802, 1719, 1639, 1562, 1489, 1420, 1354, 1292, 1232, 1176, 1124, 1074, 1027,
  984, 943, 905, 870, 837, 807, 779, 753, 730, 710, 691, 675, 661, 649, 639, 631,
  625, 621, 620, 620, 620, 622, 627
]

private def certCentralTransitionBandLowerMidSteps : List Nat := [
  633, 642, 652, 665, 680, 697, 716, 738, 762, 788, 816, 847, 881, 917, 956, 998,
  1043, 1090, 1141, 1195, 1252, 1312, 1376, 1443, 1514, 1588, 1666, 1747, 1832, 1920, 2011, 2106,
  2204, 2304, 2406, 2511, 2617, 2724, 2831, 2938, 3043, 3146, 3246, 3341, 3431, 3515, 3591, 3659,
  3717, 3764, 3800, 3823, 3833, 3818, 3792, 3753, 3703, 3643, 3574, 3496, 3410, 3319, 3222, 3122,
  3018, 2912, 2805, 2698, 2592, 2486, 2382, 2280, 2180, 2083, 1989, 1898, 1811, 1727, 1647, 1570,
  1496, 1427, 1360, 1297, 1238, 1182, 1129, 1079, 1032, 988, 947, 909, 873, 841, 810, 782,
  757, 734, 713, 695, 678, 664, 652, 642, 635, 629, 625, 624, 624, 624, 627, 631,
  638, 647, 658, 671, 686, 703, 723, 745, 769, 796, 825, 856, 890, 927, 967, 1009,
  1055, 1103, 1154, 1209, 1267, 1328, 1393, 1461, 1532, 1608, 1686, 1769, 1854, 1943, 2036, 2132,
  2230, 2331, 2434, 2540, 2646, 2754, 2861, 2968, 3073, 3176, 3275, 3369, 3459, 3541, 3615, 3680,
  3736, 3780, 3813, 3834, 3837, 3819, 3789, 3748, 3695, 3632, 3560, 3479, 3392, 3299, 3200, 3099,
  2994, 2887, 2780, 2673, 2566, 2460, 2356, 2255, 2155, 2059, 1966, 1876, 1789, 1706, 1626, 1550,
  1478, 1409, 1344, 1282, 1223, 1168, 1115, 1066
]

private def certCentralTransitionBandCentralSteps : List Nat := [
  1020, 978, 937, 900, 865, 833, 804, 777, 752, 730, 710, 692, 677, 663, 652, 643,
  636, 631, 628, 628, 628, 629, 633, 638, 646, 656, 668, 682, 698, 717, 737, 761,
  786, 814, 844, 877, 913, 951, 993, 1037, 1084, 1134, 1187, 1244, 1304, 1367, 1434, 1504,
  1578, 1655, 1736, 1821, 1909, 2000, 2095, 2192, 2293, 2395, 2500, 2607, 2714, 2822, 2929, 3036,
  3140, 3241, 3338, 3429, 3515, 3593, 3662, 3722, 3771, 3808, 3834, 3847, 3834, 3809, 3771, 3722,
  3663, 3594, 3516, 3431, 3340, 3243, 3142, 3038, 2932, 2824, 2716, 2609, 2502, 2397, 2295, 2194,
  2097, 2002, 1910, 1822, 1738, 1657, 1579, 1505, 1435, 1368, 1305, 1245, 1188, 1135, 1085, 1038,
  994, 953, 914, 879, 846, 816, 788, 762, 739, 719, 700, 684, 670, 659, 649, 641,
  636, 633, 632, 632, 633, 636, 641, 648, 658, 669, 683, 699, 717, 738, 761, 786,
  814, 844, 877, 912, 950, 991, 1035, 1082, 1132, 1185, 1241, 1301, 1364, 1431, 1501, 1575,
  1652, 1733, 1817, 1905, 1997, 2091, 2189, 2290, 2392, 2497, 2604, 2712, 2820, 2928, 3034, 3139,
  3241, 3338, 3430, 3516, 3595, 3665, 3725, 3775, 3813, 3839, 3853, 3841, 3816, 3779, 3730, 3671,
  3602, 3525, 3439, 3348, 3251, 3150, 3045
]

private def certCentralTransitionBandCentralMidSteps : List Nat := [
  2939, 2831, 2723, 2615, 2508, 2403, 2300, 2199, 2101, 2006, 1914, 1826, 1741, 1660, 1582, 1508,
  1438, 1371, 1307, 1247, 1191, 1137, 1087, 1040, 996, 955, 916, 881, 848, 817, 790, 764,
  742, 721, 703, 687, 673, 661, 652, 645, 640, 637, 636, 636, 637, 640, 646, 654,
  663, 676, 690, 706, 725, 746, 769, 795, 823, 854, 887, 923, 962, 1004, 1049, 1097,
  1147, 1201, 1259, 1320, 1384, 1451, 1523, 1598, 1676, 1758, 1844, 1933, 2025, 2121, 2220, 2321,
  2425, 2531, 2638, 2746, 2855, 2963, 3069, 3174, 3274, 3371, 3462, 3546, 3622, 3690, 3747, 3794,
  3829, 3851, 3857, 3841, 3812, 3772, 3720, 3657, 3585, 3505, 3417, 3323, 3224, 3122, 3016, 2909,
  2801, 2692, 2584, 2478, 2373, 2270, 2170, 2073, 1978, 1887, 1800, 1716, 1636, 1559, 1486, 1417,
  1351, 1289, 1230, 1174, 1122, 1072, 1026, 983, 943, 906, 871, 839, 810, 783, 758, 736,
  717, 700, 684, 672, 661, 652, 646, 642, 640, 640, 640, 642, 647, 653, 662, 673,
  686, 702, 719, 739, 761, 786, 813, 843, 875, 910, 948, 989, 1032, 1079, 1128, 1181,
  1237, 1297, 1360, 1426, 1496, 1570, 1647, 1728, 1812, 1900, 1991, 2086, 2184, 2285, 2388, 2494,
  2601, 2709, 2818, 2926, 3034, 3139, 3242
]

private def certCentralTransitionBandUpperMidSteps : List Nat := [
  3340, 3434, 3521, 3601, 3672, 3733, 3784, 3824, 3851, 3865, 3855, 3831, 3794, 3746, 3686, 3617,
  3540, 3454, 3362, 3265, 3163, 3058, 2951, 2843, 2734, 2625, 2518, 2412, 2308, 2207, 2108, 2013,
  1920, 1832, 1746, 1665, 1587, 1512, 1442, 1374, 1311, 1251, 1194, 1140, 1090, 1043, 999, 957,
  919, 884, 851, 821, 793, 768, 746, 725, 707, 692, 678, 667, 658, 651, 647, 644,
  644, 644, 646, 650, 656, 664, 675, 688, 703, 720, 740, 762, 786, 813, 843, 875,
  910, 947, 988, 1031, 1077, 1127, 1179, 1235, 1295, 1357, 1424, 1494, 1567, 1644, 1725, 1810,
  1898, 1989, 2084, 2182, 2283, 2386, 2492, 2599, 2708, 2817, 2926, 3034, 3140, 3243, 3342, 3436,
  3523, 3604, 3675, 3737, 3789, 3829, 3856, 3871, 3862, 3838, 3801, 3753, 3694, 3625, 3547, 3461,
  3369, 3271, 3170, 3064, 2957, 2848, 2739, 2630, 2522, 2416, 2312, 2210, 2112, 2016, 1923, 1834,
  1749, 1667, 1589, 1514, 1444, 1376, 1312, 1252, 1195, 1142, 1091, 1044, 1000, 959, 921, 885,
  853, 823, 795, 770, 747, 727, 710, 694, 681, 670, 661, 654, 650, 648, 648, 648,
  650, 654, 661, 670, 681, 694, 709, 727, 747, 770, 795, 822, 852, 885, 921, 959,
  1000, 1044, 1091, 1142, 1195, 1252, 1312, 1376
]

private def certCentralTransitionBandUpperSteps : List Nat := [
  1444, 1515, 1589, 1667, 1749, 1835, 1924, 2017, 2113, 2212, 2314, 2418, 2524, 2632, 2742, 2851,
  2960, 3068, 3173, 3276, 3374, 3466, 3552, 3631, 3700, 3759, 3808, 3844, 3868, 3877, 3862, 3834,
  3794, 3743, 3680, 3608, 3528, 3440, 3345, 3246, 3143, 3036, 2928, 2819, 2709, 2600, 2493, 2387,
  2283, 2182, 2084, 1989, 1897, 1809, 1725, 1644, 1567, 1493, 1423, 1357, 1294, 1235, 1179, 1127,
  1077, 1031, 988, 948, 911, 876, 844, 815, 789, 764, 743, 723, 707, 692, 680, 670,
  662, 656, 653, 651, 651, 652, 656, 661, 669, 678, 691, 705, 722, 741, 762, 786,
  812, 841, 873, 907, 944, 984, 1027, 1073, 1122, 1174, 1230, 1289, 1351, 1417, 1487, 1560,
  1637, 1717, 1802, 1890, 1981, 2076, 2174, 2275, 2379, 2485, 2592, 2702, 2811, 2921, 3030, 3137,
  3241, 3341, 3436, 3525, 3607, 3680, 3743, 3796, 3838, 3867, 3883, 3876, 3853, 3817, 3770, 3711,
  3642, 3564, 3479, 3386, 3288, 3186, 3080, 2972, 2863, 2753, 2644, 2535, 2428, 2324, 2221, 2122,
  2025, 1932, 1843, 1757, 1674, 1596, 1521, 1449, 1382, 1318, 1257, 1200, 1146, 1096, 1049, 1004,
  963, 925, 890, 857, 827, 799, 774, 752, 732, 715, 699, 686, 676, 667, 661, 657,
  655, 655, 656, 659, 663, 671, 680
]

private def certCentralTransitionBandOuterSteps : List Nat := [
  692, 706, 722, 741, 762, 785, 811, 840, 871, 905, 942, 981, 1024, 1070, 1118, 1170,
  1226, 1284, 1347, 1412, 1482, 1555, 1631, 1712, 1796, 1884, 1975, 2070, 2168, 2269, 2373, 2479,
  2587, 2696, 2806, 2916, 3025, 3133, 3237, 3338, 3434, 3524, 3607, 3681, 3745, 3799, 3841, 3872,
  3889, 3883, 3861, 3826, 3779, 3721, 3652, 3575, 3489, 3397, 3299, 3197, 3091, 2982, 2873, 2763,
  2653, 2544, 2437, 2331, 2229, 2129, 2032, 1939, 1849, 1762, 1680, 1601, 1525, 1454, 1386, 1322,
  1261, 1204, 1150, 1099, 1052, 1007, 966, 928, 892, 860, 829, 802, 777, 755, 735, 717,
  702, 689, 679, 670, 664, 661, 659, 659, 660, 663, 668, 675, 685, 697, 712, 728,
  747, 769, 793, 819, 848, 880, 915, 952, 992, 1035, 1082, 1131, 1184, 1240, 1300, 1363,
  1429, 1500, 1574, 1651, 1733, 1818, 1907, 1999, 2095, 2194, 2296, 2400, 2507, 2616, 2726, 2836,
  2946, 3056, 3163, 3267, 3367, 3462, 3550, 3631, 3703, 3765, 3817, 3856, 3883, 3897, 3885, 3859,
  3821, 3771, 3710, 3639, 3559, 3471, 3377, 3277, 3174, 3067, 2958, 2847, 2737, 2627, 2518, 2411,
  2306, 2204, 2105, 2009, 1916, 1827, 1741, 1659, 1581, 1507, 1436, 1369, 1306, 1246, 1190, 1137,
  1087, 1040, 997, 957, 919, 884, 852
]

private def certCentralTransitionBandFinalSteps : List Nat := [
  823, 797, 773, 751, 732, 715, 701, 689, 679, 672, 667, 664, 663, 663, 665, 669,
  675, 683, 694, 707, 723, 740, 761, 783, 809, 836, 867, 900, 936, 975, 1017, 1062,
  1110, 1161, 1216, 1274, 1335, 1400, 1469, 1541, 1618, 1698, 1781, 1869, 1960, 2054, 2152, 2253,
  2357, 2463, 2571, 2681, 2791, 2902, 3012, 3121, 3227, 3329, 3427, 3518, 3603, 3679, 3746, 3802,
  3847, 3880, 3899, 3898, 3878, 3845, 3800, 3743, 3676, 3599, 3514, 3422, 3324, 3222, 3115, 3007,
  2897, 2786, 2675, 2566, 2458, 2352, 2248, 2147, 2049, 1955, 1864, 1777, 1694, 1614, 1538, 1466,
  1397, 1332, 1271, 1213, 1159, 1108, 1060, 1015, 974, 935, 899, 866, 836, 809, 784, 761,
  741, 724, 709, 696, 686, 677, 672, 668, 667, 667, 668, 671, 677, 685, 695, 708,
  723, 740, 760, 782, 807, 834, 864, 897, 932, 971, 1012, 1057, 1104, 1155, 1209, 1267,
  1328, 1393, 1461, 1533, 1609, 1688, 1772, 1859, 1950, 2044, 2141, 2242, 2346, 2452, 2560, 2670,
  2781, 2892, 3003, 3112, 3218, 3322, 3420, 3513, 3599, 3676, 3744, 3802, 3849, 3883, 3904, 3906,
  3887, 3855, 3811, 3755, 3689, 3613, 3529, 3437, 3339, 3237, 3131, 3022, 2912, 2801, 2690, 2579,
  2471, 2364, 2260, 2159, 2061, 1966, 1874, 1787
]
def certCentralTransitionBandSteps : List Nat :=
  certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps ++ certCentralTransitionBandCentralMidSteps ++ certCentralTransitionBandUpperMidSteps ++ certCentralTransitionBandUpperSteps ++ certCentralTransitionBandOuterSteps ++ certCentralTransitionBandFinalSteps

private theorem certCentralTransitionBand_entry_valid :
    checkBandChain20D cert20DGlobal 63411758 64176888 certCentralTransitionBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 64176888 64948216 certCentralTransitionBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_initial_valid :
    checkBandChain20D cert20DGlobal 64948216 65619264 certCentralTransitionBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 65619264 66289044 certCentralTransitionBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_lower_valid :
    checkBandChain20D cert20DGlobal 66289044 67062914 certCentralTransitionBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 67062914 67851772 certCentralTransitionBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_central_valid :
    checkBandChain20D cert20DGlobal 67851772 68587416 certCentralTransitionBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 68587416 69252802 certCentralTransitionBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 69252802 69985788 certCentralTransitionBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_upper_valid :
    checkBandChain20D cert20DGlobal 69985788 70771744 certCentralTransitionBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_outer_valid :
    checkBandChain20D cert20DGlobal 70771744 71569296 certCentralTransitionBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_final_valid :
    checkBandChain20D cert20DGlobal 71569296 72352918 certCentralTransitionBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certCentralTransitionBand_valid :
    checkBandChain20D cert20DGlobal certCentralTransitionBandStart certCentralTransitionBandEnd certCentralTransitionBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 63411758 71569296 72352918
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps ++ certCentralTransitionBandCentralMidSteps ++ certCentralTransitionBandUpperMidSteps ++ certCentralTransitionBandUpperSteps ++ certCentralTransitionBandOuterSteps) certCentralTransitionBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 63411758 70771744 71569296
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps ++ certCentralTransitionBandCentralMidSteps ++ certCentralTransitionBandUpperMidSteps ++ certCentralTransitionBandUpperSteps) certCentralTransitionBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 63411758 69985788 70771744
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps ++ certCentralTransitionBandCentralMidSteps ++ certCentralTransitionBandUpperMidSteps) certCentralTransitionBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 63411758 69252802 69985788
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps ++ certCentralTransitionBandCentralMidSteps) certCentralTransitionBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 63411758 68587416 69252802
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps) certCentralTransitionBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 63411758 67851772 68587416
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps) certCentralTransitionBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 63411758 67062914 67851772
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps ++ certCentralTransitionBandLowerSteps) certCentralTransitionBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 63411758 66289044 67062914
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandInitialMidSteps) certCentralTransitionBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 63411758 65619264 66289044
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps ++ certCentralTransitionBandInitialSteps) certCentralTransitionBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 63411758 64948216 65619264
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandEntryMidSteps) certCentralTransitionBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 63411758 64176888 64948216
    (certCentralTransitionBandEntrySteps) certCentralTransitionBandEntryMidSteps
    certCentralTransitionBand_entry_valid certCentralTransitionBand_entrymid_valid) certCentralTransitionBand_initial_valid) certCentralTransitionBand_initialmid_valid) certCentralTransitionBand_lower_valid) certCentralTransitionBand_lowermid_valid) certCentralTransitionBand_central_valid) certCentralTransitionBand_centralmid_valid) certCentralTransitionBand_uppermid_valid) certCentralTransitionBand_upper_valid) certCentralTransitionBand_outer_valid) certCentralTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity20D
