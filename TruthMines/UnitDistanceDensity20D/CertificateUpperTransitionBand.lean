import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateUpperTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper Hankel asymptotic transition region `[72352918 / 65536, 81828260 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certUpperTransitionBandStart : Nat := 72352918

def certUpperTransitionBandEnd : Nat := 81828260

private def certUpperTransitionBandEntrySteps : List Nat := [
  1703, 1623, 1546, 1473, 1405, 1339, 1278, 1219, 1165, 1113, 1065, 1020, 979, 940, 904, 871,
  840, 813, 788, 765, 745, 728, 712, 700, 689, 681, 675, 672, 671, 671, 672, 675,
  681, 689, 700, 713, 728, 745, 766, 788, 813, 841, 871, 904, 940, 979, 1021, 1066,
  1114, 1166, 1221, 1279, 1341, 1406, 1475, 1548, 1625, 1705, 1789, 1877, 1969, 2064, 2162, 2264,
  2368, 2475, 2584, 2694, 2806, 2917, 3028, 3137, 3243, 3346, 3444, 3536, 3620, 3696, 3763, 3818,
  3863, 3894, 3913, 3910, 3888, 3853, 3806, 3748, 3679, 3601, 3515, 3422, 3323, 3219, 3112, 3002,
  2892, 2780, 2669, 2559, 2450, 2344, 2240, 2139, 2042, 1947, 1857, 1770, 1686, 1607, 1531, 1459,
  1391, 1326, 1265, 1208, 1154, 1103, 1056, 1012, 971, 933, 897, 865, 835, 809, 784, 762,
  743, 726, 712, 700, 690, 683, 678, 675, 675, 675, 677, 681, 688, 697, 709, 722,
  738, 757, 778, 802, 828, 857, 889, 923, 960, 1001, 1044, 1091, 1140, 1194, 1250, 1310,
  1374, 1441, 1512, 1587, 1665, 1748, 1834, 1924, 2017, 2114, 2215, 2318, 2424, 2532, 2642, 2753,
  2865, 2977, 3087, 3195, 3300, 3401, 3496, 3585, 3665, 3737, 3798, 3848, 3887, 3912, 3921, 3906,
  3878, 3837, 3783, 3719, 3645, 3563, 3472
]

private def certUpperTransitionBandEntryMidSteps : List Nat := [
  3376, 3274, 3168, 3059, 2948, 2837, 2725, 2614, 2504, 2397, 2291, 2189, 2089, 1993, 1900, 1812,
  1726, 1645, 1567, 1494, 1423, 1357, 1295, 1236, 1180, 1128, 1079, 1033, 991, 951, 915, 881,
  850, 822, 797, 774, 754, 736, 721, 708, 697, 689, 683, 680, 679, 679, 680, 684,
  690, 698, 709, 722, 737, 755, 776, 799, 825, 853, 884, 918, 955, 994, 1037, 1083,
  1132, 1184, 1240, 1300, 1363, 1429, 1500, 1574, 1652, 1734, 1819, 1909, 2002, 2099, 2198, 2301,
  2407, 2515, 2625, 2737, 2849, 2961, 3072, 3181, 3287, 3388, 3485, 3575, 3658, 3731, 3795, 3847,
  3887, 3915, 3929, 3916, 3889, 3850, 3799, 3736, 3663, 3582, 3492, 3396, 3295, 3189, 3080, 2969,
  2857, 2745, 2634, 2524, 2415, 2310, 2206, 2106, 2009, 1916, 1826, 1740, 1658, 1580, 1506, 1435,
  1368, 1305, 1245, 1189, 1136, 1087, 1041, 998, 958, 922, 888, 856, 828, 802, 779, 759,
  741, 726, 712, 702, 694, 688, 684, 683, 683, 684, 688, 694, 702, 713, 726, 742,
  760, 781, 804, 830, 858, 890, 924, 961, 1001, 1044, 1090, 1140, 1193, 1249, 1309, 1373,
  1440, 1511, 1586, 1664, 1747, 1833, 1923, 2017, 2114, 2215, 2318, 2425, 2533, 2644, 2756, 2868,
  2980, 3091, 3200, 3306, 3408, 3504, 3593
]

private def certUpperTransitionBandInitialSteps : List Nat := [
  3674, 3747, 3809, 3860, 3898, 3924, 3934, 3919, 3890, 3849, 3796, 3731, 3657, 3573, 3482, 3385,
  3282, 3176, 3066, 2955, 2843, 2730, 2619, 2509, 2400, 2295, 2191, 2092, 1995, 1902, 1813, 1728,
  1646, 1568, 1495, 1424, 1358, 1295, 1236, 1181, 1129, 1080, 1035, 992, 953, 917, 884, 853,
  825, 800, 778, 758, 741, 726, 713, 703, 696, 691, 688, 688, 688, 689, 694, 701,
  710, 722, 736, 752, 771, 793, 817, 844, 874, 906, 942, 980, 1021, 1066, 1114, 1165,
  1219, 1277, 1339, 1404, 1473, 1546, 1622, 1703, 1787, 1876, 1967, 2063, 2162, 2264, 2369, 2477,
  2587, 2699, 2811, 2924, 3036, 3146, 3254, 3359, 3458, 3552, 3638, 3715, 3783, 3840, 3885, 3918,
  3937, 3935, 3913, 3878, 3831, 3772, 3702, 3623, 3536, 3441, 3341, 3236, 3127, 3016, 2904, 2792,
  2679, 2568, 2458, 2351, 2246, 2144, 2046, 1951, 1860, 1772, 1689, 1609, 1533, 1461, 1393, 1328,
  1267, 1210, 1156, 1106, 1059, 1015, 974, 936, 902, 870, 841, 814, 791, 770, 751, 736,
  722, 711, 703, 697, 693, 692, 692, 693, 696, 703, 711, 722, 735, 751, 769, 790,
  814, 840, 869, 900, 935, 973, 1013, 1057, 1104, 1154, 1208, 1265, 1326, 1391, 1459, 1531,
  1607, 1687, 1770, 1858, 1949, 2044, 2143, 2244
]

private def certUpperTransitionBandInitialMidSteps : List Nat := [
  2349, 2457, 2567, 2678, 2791, 2904, 3016, 3128, 3236, 3342, 3443, 3538, 3626, 3706, 3776, 3835,
  3883, 3919, 3941, 3944, 3925, 3892, 3847, 3790, 3722, 3645, 3558, 3465, 3365, 3261, 3152, 3041,
  2929, 2816, 2703, 2592, 2481, 2373, 2268, 2165, 2066, 1970, 1878, 1790, 1705, 1625, 1548, 1475,
  1406, 1341, 1279, 1221, 1167, 1116, 1068, 1024, 982, 944, 909, 877, 848, 821, 797, 776,
  757, 741, 727, 716, 708, 701, 698, 696, 696, 697, 701, 707, 715, 726, 739, 755,
  774, 795, 818, 845, 874, 906, 941, 978, 1019, 1063, 1110, 1161, 1215, 1273, 1334, 1399,
  1468, 1540, 1617, 1697, 1781, 1869, 1961, 2057, 2156, 2258, 2364, 2472, 2582, 2694, 2807, 2920,
  3033, 3144, 3253, 3359, 3459, 3554, 3641, 3720, 3789, 3848, 3894, 3928, 3949, 3948, 3927, 3893,
  3846, 3788, 3718, 3639, 3552, 3457, 3356, 3251, 3142, 3030, 2918, 2804, 2691, 2579, 2469, 2361,
  2256, 2153, 2054, 1959, 1867, 1779, 1695, 1615, 1539, 1466, 1398, 1333, 1272, 1214, 1161, 1110,
  1063, 1019, 978, 941, 906, 875, 846, 820, 796, 775, 757, 742, 729, 718, 710, 705,
  701, 701, 701, 703, 707, 714, 723, 735, 749, 766, 785, 807, 831, 859, 889, 922,
  958, 997, 1039, 1085, 1133, 1186, 1241
]

private def certUpperTransitionBandLowerSteps : List Nat := [
  1300, 1363, 1430, 1500, 1575, 1653, 1735, 1821, 1911, 2005, 2102, 2203, 2307, 2414, 2523, 2634,
  2747, 2861, 2974, 3087, 3198, 3305, 3409, 3508, 3599, 3683, 3758, 3823, 3876, 3917, 3945, 3960,
  3947, 3919, 3879, 3827, 3763, 3689, 3605, 3514, 3416, 3312, 3205, 3094, 2982, 2868, 2755, 2642,
  2530, 2421, 2314, 2209, 2108, 2011, 1917, 1827, 1741, 1658, 1580, 1505, 1435, 1368, 1305, 1245,
  1190, 1137, 1089, 1043, 1001, 962, 926, 893, 862, 835, 810, 789, 769, 753, 738, 727,
  718, 711, 707, 706, 706, 707, 710, 716, 724, 735, 748, 764, 783, 804, 828, 854,
  884, 916, 951, 990, 1031, 1076, 1124, 1175, 1230, 1288, 1350, 1416, 1486, 1559, 1637, 1718,
  1803, 1893, 1986, 2082, 2183, 2286, 2393, 2502, 2613, 2726, 2840, 2954, 3067, 3178, 3287, 3392,
  3492, 3586, 3672, 3749, 3816, 3872, 3916, 3947, 3964, 3957, 3932, 3895, 3844, 3782, 3710, 3628,
  3538, 3441, 3338, 3231, 3120, 3008, 2894, 2780, 2667, 2554, 2444, 2336, 2231, 2130, 2031, 1936,
  1845, 1758, 1675, 1596, 1520, 1449, 1381, 1318, 1258, 1201, 1148, 1099, 1053, 1010, 971, 934,
  900, 870, 842, 817, 795, 775, 759, 744, 732, 723, 717, 712, 711, 711, 711, 715,
  721, 729, 740, 753, 769, 788, 809, 833
]

private def certUpperTransitionBandLowerMidSteps : List Nat := [
  860, 889, 922, 957, 996, 1038, 1083, 1131, 1183, 1238, 1297, 1359, 1425, 1496, 1570, 1648,
  1730, 1816, 1905, 1999, 2096, 2197, 2301, 2409, 2518, 2630, 2743, 2857, 2972, 3085, 3197, 3305,
  3410, 3510, 3603, 3688, 3764, 3830, 3885, 3927, 3956, 3972, 3960, 3934, 3894, 3842, 3778, 3704,
  3621, 3529, 3431, 3327, 3219, 3108, 2995, 2881, 2767, 2653, 2541, 2431, 2323, 2218, 2117, 2019,
  1924, 1834, 1747, 1664, 1586, 1511, 1440, 1373, 1310, 1250, 1194, 1142, 1093, 1048, 1006, 967,
  931, 898, 868, 840, 816, 795, 776, 759, 746, 735, 726, 720, 717, 716, 716, 717,
  722, 728, 737, 749, 764, 781, 800, 823, 848, 876, 906, 940, 977, 1017, 1060, 1106,
  1156, 1210, 1266, 1327, 1391, 1459, 1531, 1607, 1687, 1771, 1859, 1951, 2047, 2146, 2248, 2354,
  2463, 2574, 2687, 2801, 2915, 3030, 3143, 3254, 3361, 3464, 3561, 3650, 3732, 3803, 3864, 3913,
  3949, 3972, 3975, 3955, 3922, 3876, 3818, 3749, 3670, 3582, 3487, 3385, 3279, 3169, 3056, 2942,
  2827, 2713, 2600, 2488, 2379, 2273, 2169, 2069, 1973, 1880, 1791, 1707, 1626, 1549, 1476, 1407,
  1342, 1281, 1223, 1169, 1119, 1071, 1028, 987, 950, 916, 884, 856, 830, 808, 788, 770,
  756, 744, 734, 727, 723, 721, 721
]

private def certUpperTransitionBandCentralSteps : List Nat := [
  722, 725, 731, 739, 750, 764, 780, 799, 821, 845, 873, 903, 936, 972, 1011, 1054,
  1099, 1148, 1201, 1257, 1317, 1381, 1448, 1520, 1595, 1674, 1758, 1845, 1936, 2031, 2130, 2232,
  2338, 2446, 2557, 2670, 2784, 2899, 3014, 3128, 3239, 3347, 3451, 3550, 3641, 3724, 3798, 3861,
  3912, 3950, 3975, 3983, 3966, 3935, 3891, 3834, 3766, 3688, 3602, 3507, 3406, 3300, 3190, 3078,
  2963, 2849, 2734, 2620, 2508, 2398, 2291, 2187, 2086, 1989, 1896, 1806, 1720, 1639, 1562, 1488,
  1418, 1353, 1291, 1233, 1178, 1127, 1080, 1036, 995, 957, 923, 891, 862, 837, 814, 794,
  776, 761, 749, 740, 733, 728, 726, 727, 727, 731, 737, 745, 757, 770, 787, 806,
  828, 853, 880, 911, 944, 981, 1020, 1063, 1110, 1159, 1213, 1269, 1330, 1394, 1463, 1535,
  1611, 1691, 1775, 1863, 1955, 2051, 2151, 2254, 2361, 2470, 2581, 2695, 2809, 2925, 3040, 3153,
  3265, 3373, 3476, 3573, 3663, 3745, 3817, 3878, 3927, 3963, 3985, 3987, 3967, 3933, 3886, 3827,
  3757, 3677, 3588, 3492, 3389, 3282, 3171, 3058, 2943, 2828, 2713, 2599, 2487, 2378, 2271, 2167,
  2067, 1971, 1878, 1789, 1704, 1623, 1547, 1474, 1405, 1340, 1280, 1222, 1168, 1118, 1072, 1028,
  988, 952, 918, 887, 859, 834, 812
]

private def certUpperTransitionBandCentralMidSteps : List Nat := [
  793, 776, 762, 751, 742, 736, 733, 732, 732, 734, 739, 746, 755, 768, 783, 800,
  821, 844, 870, 899, 931, 966, 1004, 1045, 1090, 1138, 1190, 1245, 1304, 1366, 1433, 1503,
  1578, 1656, 1738, 1825, 1915, 2010, 2108, 2210, 2315, 2423, 2534, 2647, 2761, 2877, 2992, 3107,
  3220, 3330, 3436, 3536, 3630, 3716, 3792, 3858, 3913, 3955, 3983, 3998, 3984, 3955, 3914, 3860,
  3794, 3718, 3632, 3539, 3439, 3333, 3223, 3110, 2996, 2880, 2765, 2650, 2537, 2427, 2318, 2213,
  2111, 2013, 1918, 1828, 1741, 1659, 1580, 1506, 1435, 1369, 1306, 1247, 1192, 1141, 1093, 1048,
  1007, 969, 934, 902, 873, 847, 824, 804, 787, 772, 760, 750, 744, 740, 738, 738,
  739, 743, 750, 759, 771, 785, 802, 822, 845, 871, 899, 931, 965, 1003, 1044, 1088,
  1136, 1187, 1242, 1301, 1363, 1429, 1499, 1573, 1651, 1734, 1820, 1910, 2005, 2103, 2204, 2310,
  2418, 2529, 2642, 2757, 2872, 2988, 3103, 3216, 3327, 3433, 3535, 3629, 3716, 3793, 3860, 3916,
  3959, 3988, 4004, 3991, 3964, 3923, 3869, 3804, 3728, 3643, 3549, 3449, 3343, 3234, 3121, 3006,
  2890, 2774, 2659, 2546, 2435, 2326, 2220, 2118, 2020, 1925, 1834, 1747, 1664, 1585, 1511, 1440,
  1374, 1311, 1252, 1196, 1145, 1097, 1052, 1011
]

private def certUpperTransitionBandUpperMidSteps : List Nat := [
  973, 938, 906, 877, 852, 829, 808, 791, 777, 765, 756, 749, 745, 744, 744, 746,
  750, 757, 767, 779, 794, 812, 832, 855, 882, 911, 943, 979, 1017, 1059, 1104, 1153,
  1205, 1261, 1321, 1384, 1452, 1523, 1599, 1678, 1762, 1849, 1941, 2037, 2136, 2239, 2345, 2455,
  2567, 2681, 2796, 2912, 3028, 3143, 3256, 3366, 3471, 3570, 3663, 3747, 3822, 3885, 3937, 3976,
  4001, 4008, 3990, 3958, 3913, 3855, 3786, 3707, 3618, 3522, 3420, 3312, 3201, 3087, 2971, 2855,
  2739, 2625, 2512, 2401, 2293, 2188, 2087, 1990, 1896, 1806, 1720, 1639, 1562, 1488, 1419, 1354,
  1292, 1234, 1180, 1130, 1083, 1040, 1000, 963, 930, 899, 871, 847, 825, 806, 790, 777,
  766, 758, 753, 751, 751, 751, 754, 760, 768, 779, 793, 810, 829, 851, 876, 904,
  936, 970, 1007, 1048, 1092, 1140, 1191, 1245, 1304, 1366, 1432, 1502, 1577, 1655, 1737, 1824,
  1914, 2009, 2107, 2209, 2315, 2424, 2535, 2649, 2764, 2880, 2997, 3112, 3226, 3338, 3445, 3546,
  3641, 3729, 3806, 3874, 3929, 3972, 4002, 4017, 4003, 3975, 3934, 3879, 3813, 3736, 3650, 3556,
  3455, 3348, 3237, 3124, 3008, 2892, 2776, 2660, 2546, 2435, 2326, 2220, 2117, 2019, 1924, 1833,
  1746, 1663, 1585, 1510, 1440, 1373, 1311
]

private def certUpperTransitionBandUpperSteps : List Nat := [
  1252, 1197, 1146, 1098, 1054, 1013, 976, 941, 910, 882, 857, 835, 815, 799, 785, 774,
  766, 760, 758, 758, 758, 760, 766, 774, 785, 799, 815, 835, 857, 882, 910, 941,
  976, 1013, 1054, 1098, 1146, 1197, 1252, 1311, 1374, 1440, 1511, 1585, 1664, 1747, 1834, 1925,
  2020, 2119, 2222, 2328, 2437, 2549, 2663, 2779, 2895, 3012, 3128, 3242, 3353, 3460, 3562, 3656,
  3743, 3820, 3886, 3941, 3982, 4010, 4023, 4007, 3978, 3935, 3879, 3811, 3733, 3645, 3550, 3448,
  3340, 3229, 3115, 2999, 2882, 2765, 2650, 2536, 2424, 2315, 2210, 2108, 2009, 1914, 1824, 1738,
  1655, 1577, 1503, 1433, 1367, 1305, 1247, 1193, 1142, 1095, 1051, 1011, 974, 940, 910, 882,
  858, 836, 817, 802, 788, 778, 771, 766, 764, 764, 765, 769, 775, 784, 796, 811,
  829, 849, 873, 899, 928, 961, 997, 1036, 1078, 1124, 1173, 1226, 1283, 1344, 1408, 1477,
  1549, 1626, 1707, 1792, 1881, 1974, 2071, 2172, 2277, 2385, 2496, 2609, 2724, 2841, 2958, 3075,
  3190, 3303, 3413, 3517, 3616, 3707, 3789, 3861, 3922, 3970, 4005, 4026, 4023, 4000, 3964, 3914,
  3851, 3778, 3694, 3602, 3503, 3397, 3287, 3174, 3058, 2942, 2824, 2708, 2593, 2480, 2370, 2262,
  2158, 2058, 1961, 1869, 1780, 1696, 1616, 1540
]

private def certUpperTransitionBandOuterSteps : List Nat := [
  1468, 1400, 1336, 1276, 1220, 1168, 1119, 1074, 1032, 994, 959, 927, 898, 873, 850, 830,
  813, 799, 788, 780, 774, 772, 772, 772, 775, 780, 789, 800, 814, 831, 851, 874,
  900, 929, 961, 996, 1035, 1077, 1122, 1171, 1224, 1280, 1340, 1404, 1473, 1545, 1621, 1702,
  1786, 1875, 1968, 2065, 2166, 2271, 2378, 2489, 2603, 2718, 2835, 2952, 3069, 3185, 3299, 3409,
  3514, 3614, 3706, 3789, 3862, 3924, 3973, 4009, 4031, 4031, 4009, 3973, 3924, 3862, 3789, 3706,
  3614, 3515, 3410, 3299, 3186, 3070, 2953, 2835, 2719, 2603, 2490, 2379, 2271, 2167, 2066, 1969,
  1876, 1787, 1703, 1622, 1546, 1474, 1406, 1342, 1282, 1225, 1173, 1124, 1079, 1037, 999, 964,
  932, 903, 878, 855, 836, 819, 805, 795, 787, 781, 779, 779, 779, 783, 789, 798,
  810, 824, 842, 863, 886, 913, 942, 975, 1011, 1051, 1094, 1140, 1190, 1244, 1302, 1363,
  1428, 1498, 1572, 1649, 1731, 1817, 1908, 2002, 2101, 2203, 2309, 2418, 2530, 2644, 2761, 2878,
  2996, 3113, 3228, 3341, 3450, 3554, 3651, 3741, 3821, 3891, 3948, 3993, 4025, 4042, 4031, 4005,
  3964, 3910, 3844, 3767, 3680, 3585, 3484, 3376, 3264, 3149, 3033, 2915, 2798, 2681, 2566, 2453,
  2343, 2236, 2133, 2033, 1938, 1846, 1759
]

private def certUpperTransitionBandFinalSteps : List Nat := [
  1675, 1596, 1522, 1451, 1384, 1322, 1263, 1208, 1157, 1110, 1066, 1026, 989, 956, 925, 898,
  874, 853, 834, 819, 807, 797, 791, 787, 787, 787, 789, 794, 801, 812, 826, 842,
  862, 884, 910, 939, 970, 1006, 1044, 1086, 1131, 1180, 1233, 1290, 1350, 1414, 1483, 1556,
  1632, 1713, 1799, 1888, 1982, 2079, 2181, 2286, 2395, 2506, 2620, 2736, 2854, 2972, 3090, 3206,
  3320, 3430, 3536, 3635, 3727, 3809, 3882, 3943, 3991, 4026, 4046, 4042, 4018, 3980, 3929, 3866,
  3791, 3706, 3612, 3512, 3405, 3294, 3179, 3062, 2945, 2827, 2709, 2594, 2480, 2369, 2261, 2157,
  2057, 1960, 1867, 1779, 1695, 1615, 1539, 1468, 1400, 1337, 1278, 1222, 1170, 1123, 1078, 1037,
  1000, 966, 935, 907, 883, 862, 843, 828, 815, 806, 799, 795, 795, 795, 797, 802,
  810, 820, 834, 851, 871, 893, 919, 948, 980, 1016, 1055, 1097, 1143, 1193, 1246, 1303,
  1365, 1430, 1499, 1572, 1650, 1732, 1818, 1908, 2003, 2102, 2204, 2310, 2419, 2532, 2647, 2763,
  2881, 3000, 3118, 3234, 3348, 3457, 3562, 3660, 3750, 3831, 3902, 3960, 4006, 4038, 4055, 4045,
  4018, 3977, 3923, 3857, 3779, 3692, 3597, 3494, 3386, 3274, 3158, 3041, 2923, 2804, 2687, 2572,
  2458, 2348, 2241, 2137, 2037, 1941, 1850, 1762
]
def certUpperTransitionBandSteps : List Nat :=
  certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandCentralMidSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps ++ certUpperTransitionBandOuterSteps ++ certUpperTransitionBandFinalSteps

private theorem certUpperTransitionBand_entry_valid :
    checkBandChain20D cert20DGlobal 72352918 73093370 certUpperTransitionBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 73093370 73803478 certUpperTransitionBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_initial_valid :
    checkBandChain20D cert20DGlobal 73803478 74550690 certUpperTransitionBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 74550690 75330796 certUpperTransitionBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lower_valid :
    checkBandChain20D cert20DGlobal 75330796 76133218 certUpperTransitionBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 76133218 76941566 certUpperTransitionBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_central_valid :
    checkBandChain20D cert20DGlobal 76941566 77752148 certUpperTransitionBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 77752148 78564512 certUpperTransitionBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 78564512 79374922 certUpperTransitionBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_upper_valid :
    checkBandChain20D cert20DGlobal 79374922 80189384 certUpperTransitionBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_outer_valid :
    checkBandChain20D cert20DGlobal 80189384 81004466 certUpperTransitionBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_final_valid :
    checkBandChain20D cert20DGlobal 81004466 81828260 certUpperTransitionBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certUpperTransitionBand_valid :
    checkBandChain20D cert20DGlobal certUpperTransitionBandStart certUpperTransitionBandEnd certUpperTransitionBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 72352918 81004466 81828260
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandCentralMidSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps ++ certUpperTransitionBandOuterSteps) certUpperTransitionBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 72352918 80189384 81004466
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandCentralMidSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps) certUpperTransitionBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 72352918 79374922 80189384
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandCentralMidSteps ++ certUpperTransitionBandUpperMidSteps) certUpperTransitionBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 72352918 78564512 79374922
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandCentralMidSteps) certUpperTransitionBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 72352918 77752148 78564512
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps) certUpperTransitionBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 72352918 76941566 77752148
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps) certUpperTransitionBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 72352918 76133218 76941566
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps ++ certUpperTransitionBandLowerSteps) certUpperTransitionBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 72352918 75330796 76133218
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandInitialMidSteps) certUpperTransitionBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 72352918 74550690 75330796
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps ++ certUpperTransitionBandInitialSteps) certUpperTransitionBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 72352918 73803478 74550690
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandEntryMidSteps) certUpperTransitionBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 72352918 73093370 73803478
    (certUpperTransitionBandEntrySteps) certUpperTransitionBandEntryMidSteps
    certUpperTransitionBand_entry_valid certUpperTransitionBand_entrymid_valid) certUpperTransitionBand_initial_valid) certUpperTransitionBand_initialmid_valid) certUpperTransitionBand_lower_valid) certUpperTransitionBand_lowermid_valid) certUpperTransitionBand_central_valid) certUpperTransitionBand_centralmid_valid) certUpperTransitionBand_uppermid_valid) certUpperTransitionBand_upper_valid) certUpperTransitionBand_outer_valid) certUpperTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity20D
