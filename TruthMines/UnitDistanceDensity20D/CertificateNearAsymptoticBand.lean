import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-asymptotic oscillatory decay region `[81828260 / 65536, 92343004 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certNearAsymptoticBandStart : Nat := 81828260

def certNearAsymptoticBandEnd : Nat := 92343004

private def certNearAsymptoticBandEntrySteps : List Nat := [
  1679, 1600, 1525, 1455, 1388, 1326, 1267, 1213, 1162, 1115, 1072, 1032, 996, 963, 933, 906,
  883, 862, 845, 831, 819, 811, 805, 803, 803, 803, 807, 813, 822, 835, 850, 868,
  890, 914, 941, 972, 1006, 1044, 1085, 1129, 1177, 1229, 1285, 1344, 1408, 1476, 1548, 1624,
  1704, 1789, 1878, 1971, 2068, 2170, 2275, 2383, 2495, 2609, 2725, 2843, 2962, 3080, 3198, 3313,
  3424, 3531, 3632, 3726, 3810, 3885, 3948, 3998, 4035, 4057, 4058, 4036, 3999, 3949, 3887, 3813,
  3729, 3636, 3535, 3428, 3317, 3202, 3085, 2966, 2848, 2730, 2613, 2499, 2387, 2279, 2174, 2073,
  1975, 1882, 1793, 1708, 1628, 1552, 1480, 1412, 1348, 1289, 1233, 1181, 1133, 1089, 1048, 1011,
  977, 946, 919, 895, 874, 856, 841, 829, 821, 815, 812, 812, 812, 815, 821, 830,
  842, 857, 875, 896, 921, 948, 979, 1013, 1051, 1092, 1136, 1185, 1237, 1293, 1353, 1417,
  1485, 1557, 1633, 1714, 1799, 1889, 1982, 2080, 2182, 2287, 2396, 2508, 2623, 2740, 2858, 2977,
  3096, 3213, 3328, 3440, 3547, 3647, 3740, 3824, 3898, 3960, 4009, 4045, 4066, 4063, 4039, 4001,
  3950, 3886, 3810, 3725, 3631, 3529, 3421, 3309, 3193, 3076, 2957, 2838, 2720, 2604, 2489, 2378,
  2270, 2165, 2064, 1967, 1874, 1785, 1701
]

private def certNearAsymptoticBandEntryMidSteps : List Nat := [
  1621, 1545, 1474, 1407, 1344, 1285, 1230, 1179, 1131, 1087, 1047, 1011, 977, 947, 921, 898,
  877, 860, 846, 835, 827, 822, 820, 820, 821, 825, 833, 843, 856, 872, 892, 914,
  940, 969, 1001, 1037, 1076, 1119, 1165, 1216, 1270, 1328, 1390, 1456, 1526, 1601, 1680, 1763,
  1850, 1942, 2038, 2138, 2242, 2350, 2461, 2575, 2691, 2809, 2928, 3047, 3166, 3282, 3396, 3505,
  3609, 3706, 3794, 3873, 3940, 3996, 4037, 4065, 4075, 4058, 4026, 3980, 3922, 3851, 3769, 3678,
  3579, 3474, 3363, 3248, 3131, 3012, 2893, 2774, 2657, 2541, 2428, 2318, 2212, 2109, 2010, 1916,
  1825, 1739, 1657, 1580, 1506, 1437, 1373, 1312, 1256, 1203, 1154, 1109, 1068, 1030, 995, 964,
  937, 912, 891, 873, 858, 847, 838, 832, 830, 830, 830, 834, 840, 850, 863, 879,
  898, 920, 945, 974, 1006, 1042, 1081, 1123, 1170, 1220, 1274, 1332, 1394, 1460, 1530, 1605,
  1684, 1767, 1855, 1947, 2043, 2143, 2248, 2355, 2467, 2581, 2697, 2816, 2935, 3054, 3173, 3290,
  3404, 3514, 3618, 3714, 3803, 3881, 3949, 4004, 4045, 4073, 4082, 4064, 4032, 3985, 3926, 3854,
  3772, 3680, 3581, 3475, 3363, 3248, 3131, 3011, 2892, 2773, 2655, 2539, 2426, 2316, 2210, 2107,
  2008, 1914, 1824, 1737, 1656, 1579, 1506
]

private def certNearAsymptoticBandInitialSteps : List Nat := [
  1437, 1373, 1312, 1256, 1204, 1155, 1111, 1070, 1032, 998, 968, 941, 917, 896, 879, 865,
  853, 845, 840, 839, 839, 840, 845, 852, 863, 877, 894, 914, 937, 964, 994, 1027,
  1064, 1105, 1149, 1197, 1249, 1305, 1364, 1428, 1496, 1569, 1645, 1727, 1812, 1902, 1996, 2094,
  2197, 2303, 2413, 2526, 2641, 2759, 2878, 2998, 3118, 3236, 3352, 3464, 3572, 3673, 3766, 3850,
  3923, 3985, 4033, 4068, 4088, 4082, 4056, 4017, 3963, 3897, 3820, 3732, 3636, 3533, 3424, 3310,
  3193, 3074, 2954, 2835, 2716, 2599, 2485, 2373, 2264, 2160, 2059, 1962, 1869, 1781, 1698, 1618,
  1543, 1473, 1406, 1344, 1286, 1232, 1182, 1135, 1093, 1054, 1019, 987, 959, 934, 912, 893,
  878, 866, 857, 851, 849, 849, 849, 853, 860, 870, 883, 899, 919, 942, 968, 998,
  1031, 1067, 1107, 1151, 1199, 1250, 1306, 1365, 1429, 1497, 1569, 1646, 1727, 1812, 1902, 1996,
  2094, 2197, 2303, 2413, 2526, 2642, 2760, 2879, 2999, 3119, 3238, 3354, 3467, 3575, 3676, 3770,
  3854, 3928, 3990, 4039, 4074, 4094, 4089, 4064, 4024, 3971, 3905, 3827, 3740, 3643, 3540, 3430,
  3316, 3199, 3080, 2960, 2840, 2721, 2604, 2489, 2377, 2268, 2163, 2062, 1965, 1873, 1785, 1701,
  1621, 1547, 1476, 1410, 1347, 1290, 1236, 1186
]

private def certNearAsymptoticBandInitialMidSteps : List Nat := [
  1140, 1097, 1059, 1024, 992, 964, 940, 918, 900, 886, 874, 866, 860, 858, 859, 860,
  864, 872, 883, 897, 914, 935, 959, 986, 1017, 1051, 1089, 1130, 1176, 1225, 1278, 1335,
  1396, 1462, 1532, 1606, 1684, 1767, 1855, 1947, 2043, 2143, 2247, 2355, 2467, 2582, 2699, 2818,
  2938, 3058, 3178, 3296, 3411, 3522, 3628, 3726, 3816, 3896, 3965, 4021, 4064, 4092, 4103, 4086,
  4054, 4008, 3948, 3876, 3794, 3702, 3601, 3495, 3382, 3267, 3148, 3028, 2907, 2788, 2669, 2553,
  2439, 2328, 2221, 2118, 2019, 1924, 1833, 1747, 1665, 1588, 1515, 1447, 1383, 1323, 1267, 1215,
  1167, 1123, 1083, 1046, 1013, 984, 958, 935, 916, 900, 888, 878, 872, 869, 869, 870,
  873, 880, 890, 903, 920, 940, 963, 990, 1020, 1054, 1091, 1132, 1177, 1226, 1278, 1335,
  1396, 1461, 1530, 1604, 1682, 1765, 1852, 1944, 2040, 2140, 2244, 2352, 2464, 2578, 2696, 2815,
  2935, 3056, 3176, 3295, 3411, 3522, 3628, 3727, 3818, 3899, 3968, 4026, 4069, 4098, 4111, 4094,
  4063, 4017, 3958, 3886, 3804, 3712, 3612, 3505, 3392, 3276, 3157, 3037, 2916, 2796, 2677, 2561,
  2446, 2336, 2228, 2125, 2025, 1930, 1839, 1753, 1671, 1594, 1521, 1452, 1388, 1328, 1273, 1221,
  1173, 1129, 1089, 1053, 1020, 991, 965
]

private def certNearAsymptoticBandLowerSteps : List Nat := [
  943, 924, 908, 896, 887, 882, 880, 879, 881, 885, 892, 903, 917, 935, 956, 980,
  1008, 1039, 1074, 1113, 1155, 1201, 1252, 1306, 1364, 1427, 1494, 1565, 1640, 1721, 1805, 1894,
  1988, 2086, 2188, 2294, 2404, 2517, 2633, 2752, 2872, 2993, 3114, 3234, 3351, 3466, 3575, 3679,
  3775, 3861, 3938, 4002, 4054, 4091, 4114, 4113, 4089, 4051, 3999, 3934, 3857, 3770, 3674, 3570,
  3460, 3345, 3227, 3108, 2987, 2866, 2746, 2627, 2512, 2399, 2289, 2183, 2082, 1984, 1891, 1802,
  1718, 1638, 1563, 1492, 1426, 1364, 1306, 1252, 1202, 1157, 1115, 1077, 1043, 1012, 985, 961,
  941, 924, 911, 901, 894, 891, 891, 891, 894, 901, 911, 924, 941, 961, 985, 1012,
  1043, 1077, 1115, 1157, 1203, 1252, 1306, 1364, 1426, 1493, 1563, 1639, 1719, 1803, 1892, 1985,
  2083, 2185, 2291, 2401, 2514, 2630, 2749, 2869, 2990, 3111, 3232, 3350, 3465, 3575, 3679, 3776,
  3864, 3941, 4006, 4059, 4097, 4120, 4121, 4098, 4060, 4009, 3944, 3867, 3780, 3684, 3580, 3470,
  3356, 3237, 3117, 2996, 2875, 2754, 2636, 2520, 2406, 2297, 2191, 2089, 1991, 1897, 1808, 1724,
  1644, 1569, 1498, 1432, 1369, 1312, 1258, 1208, 1163, 1121, 1084, 1049, 1019, 992, 969, 949,
  933, 920, 910, 904, 902, 902, 902, 906
]

private def certNearAsymptoticBandLowerMidSteps : List Nat := [
  914, 925, 939, 957, 978, 1003, 1031, 1063, 1098, 1138, 1181, 1228, 1279, 1335, 1394, 1458,
  1526, 1599, 1676, 1758, 1845, 1935, 2031, 2130, 2234, 2342, 2454, 2568, 2686, 2806, 2927, 3048,
  3170, 3290, 3407, 3520, 3628, 3730, 3823, 3906, 3978, 4038, 4085, 4117, 4133, 4120, 4090, 4046,
  3988, 3917, 3835, 3744, 3644, 3536, 3424, 3307, 3188, 3066, 2945, 2824, 2704, 2586, 2471, 2359,
  2251, 2146, 2046, 1950, 1859, 1772, 1690, 1612, 1539, 1470, 1406, 1346, 1290, 1239, 1192, 1148,
  1109, 1073, 1041, 1013, 988, 967, 949, 935, 925, 917, 914, 913, 913, 916, 923, 933,
  947, 963, 984, 1008, 1035, 1067, 1102, 1141, 1183, 1230, 1281, 1336, 1395, 1458, 1526, 1599,
  1676, 1757, 1843, 1934, 2029, 2129, 2232, 2340, 2452, 2567, 2684, 2804, 2925, 3047, 3169, 3289,
  3407, 3521, 3630, 3732, 3825, 3910, 3983, 4043, 4090, 4123, 4140, 4128, 4099, 4055, 3997, 3927,
  3845, 3753, 3653, 3546, 3433, 3316, 3196, 3075, 2953, 2832, 2711, 2593, 2478, 2366, 2257, 2153,
  2052, 1956, 1865, 1778, 1695, 1618, 1544, 1476, 1412, 1352, 1296, 1245, 1198, 1154, 1115, 1080,
  1048, 1020, 996, 975, 958, 945, 935, 928, 925, 925, 925, 929, 937, 948, 962, 980,
  1002, 1027, 1056, 1088, 1125, 1165, 1209
]

private def certNearAsymptoticBandCentralSteps : List Nat := [
  1257, 1310, 1366, 1427, 1493, 1563, 1637, 1716, 1800, 1888, 1981, 2078, 2180, 2285, 2395, 2508,
  2625, 2744, 2865, 2987, 3109, 3230, 3350, 3467, 3579, 3685, 3783, 3873, 3952, 4020, 4074, 4115,
  4141, 4145, 4123, 4087, 4036, 3972, 3896, 3809, 3713, 3609, 3498, 3383, 3264, 3143, 3021, 2899,
  2778, 2658, 2541, 2427, 2316, 2210, 2107, 2008, 1915, 1825, 1741, 1661, 1585, 1514, 1448, 1386,
  1328, 1275, 1226, 1181, 1140, 1103, 1070, 1041, 1015, 993, 975, 960, 949, 941, 938, 937,
  937, 940, 946, 957, 970, 988, 1009, 1033, 1061, 1093, 1129, 1169, 1213, 1261, 1313, 1369,
  1430, 1495, 1564, 1638, 1717, 1801, 1889, 1982, 2079, 2180, 2286, 2396, 2509, 2626, 2745, 2866,
  2988, 3111, 3233, 3353, 3470, 3582, 3689, 3788, 3878, 3958, 4026, 4081, 4122, 4148, 4152, 4131,
  4095, 4044, 3980, 3904, 3817, 3720, 3616, 3505, 3389, 3270, 3149, 3027, 2904, 2783, 2663, 2546,
  2431, 2321, 2214, 2111, 2012, 1918, 1829, 1745, 1664, 1589, 1518, 1452, 1391, 1333, 1280, 1232,
  1187, 1146, 1110, 1077, 1048, 1023, 1002, 984, 970, 959, 952, 949, 949, 950, 954, 961,
  972, 987, 1006, 1028, 1053, 1083, 1117, 1154, 1195, 1241, 1290, 1344, 1402, 1465, 1532, 1604,
  1680, 1761, 1847, 1937, 2032, 2132, 2235
]

private def certNearAsymptoticBandCentralMidSteps : List Nat := [
  2343, 2455, 2570, 2688, 2809, 2931, 3054, 3176, 3298, 3417, 3532, 3642, 3745, 3841, 3926, 4000,
  4062, 4111, 4144, 4163, 4151, 4122, 4078, 4021, 3950, 3868, 3775, 3674, 3566, 3453, 3335, 3214,
  3092, 2969, 2847, 2726, 2607, 2491, 2378, 2269, 2164, 2063, 1967, 1876, 1789, 1707, 1629, 1556,
  1488, 1424, 1365, 1310, 1260, 1214, 1171, 1133, 1099, 1069, 1043, 1020, 1001, 986, 974, 966,
  962, 962, 962, 965, 972, 982, 996, 1014, 1036, 1061, 1090, 1123, 1160, 1201, 1246, 1296,
  1349, 1407, 1470, 1537, 1608, 1685, 1766, 1851, 1942, 2037, 2136, 2240, 2348, 2460, 2576, 2694,
  2815, 2937, 3060, 3183, 3305, 3424, 3540, 3650, 3754, 3849, 3935, 4009, 4071, 4119, 4152, 4171,
  4158, 4129, 4085, 4026, 3955, 3872, 3779, 3678, 3569, 3455, 3337, 3216, 3093, 2970, 2847, 2726,
  2607, 2491, 2379, 2270, 2165, 2064, 1968, 1876, 1790, 1708, 1630, 1558, 1490, 1427, 1368, 1314,
  1263, 1218, 1176, 1138, 1105, 1075, 1050, 1028, 1010, 995, 985, 978, 975, 975, 975, 979,
  987, 999, 1014, 1034, 1057, 1083, 1114, 1149, 1188, 1230, 1277, 1329, 1384, 1444, 1509, 1578,
  1652, 1731, 1815, 1903, 1996, 2093, 2195, 2301, 2412, 2526, 2643, 2763, 2885, 3008, 3132, 3254,
  3375, 3493, 3606, 3713, 3813, 3904, 3984, 4052
]

private def certNearAsymptoticBandUpperMidSteps : List Nat := [
  4106, 4147, 4172, 4174, 4152, 4114, 4062, 3996, 3918, 3829, 3731, 3625, 3513, 3396, 3276, 3153,
  3030, 2907, 2785, 2664, 2547, 2432, 2321, 2215, 2112, 2014, 1920, 1831, 1747, 1668, 1594, 1524,
  1459, 1398, 1342, 1291, 1243, 1200, 1161, 1126, 1096, 1069, 1046, 1026, 1011, 1000, 992, 988,
  988, 988, 991, 999, 1010, 1025, 1044, 1066, 1093, 1123, 1157, 1196, 1239, 1286, 1337, 1393,
  1453, 1517, 1587, 1661, 1740, 1824, 1912, 2005, 2103, 2205, 2312, 2423, 2537, 2655, 2775, 2897,
  3021, 3145, 3268, 3389, 3507, 3620, 3727, 3826, 3916, 3996, 4063, 4117, 4157, 4181, 4181, 4157,
  4118, 4065, 3998, 3919, 3829, 3730, 3623, 3510, 3393, 3272, 3149, 3025, 2902, 2779, 2659, 2541,
  2427, 2316, 2210, 2108, 2010, 1917, 1828, 1745, 1666, 1592, 1523, 1458, 1398, 1343, 1292, 1245,
  1203, 1165, 1131, 1101, 1075, 1053, 1035, 1020, 1010, 1003, 1001, 1001, 1002, 1007, 1016, 1028,
  1045, 1065, 1089, 1117, 1150, 1186, 1227, 1271, 1320, 1374, 1432, 1494, 1562, 1634, 1710, 1792,
  1878, 1970, 2066, 2166, 2271, 2380, 2493, 2610, 2729, 2851, 2974, 3099, 3222, 3345, 3464, 3580,
  3690, 3793, 3888, 3972, 4045, 4105, 4150, 4181, 4194, 4177, 4144, 4096, 4034, 3959, 3873, 3777,
  3673, 3562, 3446, 3326, 3203, 3080, 2956
]

private def certNearAsymptoticBandUpperSteps : List Nat := [
  2832, 2711, 2592, 2476, 2364, 2256, 2151, 2052, 1957, 1867, 1781, 1701, 1625, 1554, 1488, 1427,
  1370, 1317, 1269, 1226, 1186, 1151, 1120, 1093, 1070, 1051, 1036, 1025, 1018, 1014, 1014, 1015,
  1019, 1028, 1040, 1056, 1076, 1100, 1128, 1160, 1197, 1237, 1282, 1331, 1385, 1443, 1506, 1574,
  1646, 1723, 1805, 1892, 1984, 2080, 2181, 2287, 2396, 2510, 2627, 2747, 2869, 2993, 3117, 3241,
  3364, 3484, 3599, 3709, 3811, 3905, 3988, 4060, 4118, 4163, 4192, 4201, 4182, 4147, 4097, 4033,
  3957, 3869, 3772, 3667, 3554, 3437, 3317, 3193, 3069, 2945, 2822, 2700, 2582, 2466, 2354, 2246,
  2143, 2044, 1949, 1860, 1775, 1695, 1620, 1550, 1485, 1424, 1368, 1317, 1270, 1227, 1189, 1155,
  1125, 1099, 1077, 1059, 1045, 1036, 1030, 1028, 1028, 1030, 1036, 1046, 1060, 1078, 1100, 1126,
  1156, 1190, 1229, 1272, 1319, 1370, 1427, 1488, 1553, 1624, 1699, 1779, 1864, 1954, 2049, 2148,
  2252, 2360, 2473, 2589, 2708, 2830, 2953, 3078, 3203, 3326, 3447, 3565, 3677, 3783, 3880, 3967,
  4044, 4107, 4157, 4191, 4210, 4198, 4169, 4124, 4065, 3992, 3908, 3814, 3711, 3600, 3484, 3364,
  3241, 3117, 2993, 2869, 2746, 2626, 2510, 2396, 2287, 2181, 2081, 1985, 1894, 1807, 1726, 1650,
  1578, 1511, 1449, 1392, 1340, 1291, 1248, 1208
]

private def certNearAsymptoticBandOuterSteps : List Nat := [
  1174, 1143, 1116, 1094, 1075, 1061, 1051, 1044, 1042, 1042, 1044, 1049, 1059, 1073, 1091, 1113,
  1139, 1169, 1204, 1242, 1285, 1333, 1385, 1442, 1503, 1569, 1640, 1716, 1797, 1882, 1973, 2069,
  2169, 2274, 2383, 2496, 2613, 2733, 2855, 2979, 3104, 3229, 3352, 3473, 3590, 3702, 3807, 3903,
  3989, 4063, 4124, 4172, 4204, 4219, 4202, 4170, 4122, 4060, 3986, 3899, 3803, 3698, 3586, 3469,
  3348, 3225, 3100, 2975, 2851, 2729, 2610, 2493, 2380, 2271, 2167, 2067, 1972, 1882, 1797, 1716,
  1641, 1571, 1505, 1444, 1388, 1337, 1290, 1247, 1209, 1176, 1146, 1121, 1100, 1083, 1070, 1061,
  1057, 1056, 1056, 1060, 1067, 1079, 1095, 1115, 1139, 1167, 1200, 1237, 1278, 1324, 1374, 1429,
  1489, 1553, 1622, 1696, 1775, 1859, 1948, 2042, 2141, 2245, 2352, 2464, 2580, 2699, 2821, 2945,
  3070, 3195, 3320, 3442, 3561, 3675, 3782, 3881, 3971, 4049, 4115, 4167, 4204, 4225, 4217, 4190,
  4146, 4088, 4017, 3934, 3840, 3737, 3627, 3511, 3391, 3267, 3143, 3018, 2893, 2770, 2649, 2532,
  2418, 2307, 2202, 2100, 2004, 1912, 1826, 1744, 1667, 1596, 1529, 1467, 1410, 1358, 1310, 1266,
  1228, 1193, 1163, 1137, 1116, 1098, 1085, 1076, 1071, 1071, 1071, 1074, 1082, 1093, 1109, 1129,
  1154, 1182, 1215, 1252, 1294, 1340, 1391
]

private def certNearAsymptoticBandFinalSteps : List Nat := [
  1447, 1507, 1572, 1642, 1717, 1797, 1882, 1972, 2067, 2167, 2271, 2380, 2493, 2610, 2730, 2852,
  2977, 3102, 3228, 3352, 3474, 3592, 3705, 3811, 3909, 3996, 4072, 4135, 4184, 4218, 4236, 4221,
  4189, 4143, 4081, 4007, 3921, 3825, 3720, 3608, 3490, 3369, 3245, 3120, 2994, 2870, 2747, 2627,
  2510, 2396, 2287, 2182, 2082, 1987, 1896, 1811, 1731, 1655, 1585, 1520, 1459, 1404, 1353, 1306,
  1265, 1227, 1195, 1166, 1142, 1122, 1107, 1095, 1088, 1085, 1085, 1086, 1092, 1102, 1116, 1134,
  1156, 1183, 1214, 1250, 1290, 1334, 1384, 1437, 1496, 1560, 1628, 1702, 1780, 1864, 1952, 2046,
  2144, 2248, 2355, 2467, 2583, 2703, 2825, 2949, 3075, 3201, 3326, 3449, 3568, 3683, 3792, 3892,
  3982, 4062, 4129, 4181, 4219, 4241, 4235, 4207, 4164, 4106, 4035, 3951, 3857, 3754, 3643, 3526,
  3406, 3282, 3156, 3031, 2905, 2782, 2661, 2543, 2428, 2318, 2212, 2111, 2014, 1923, 1836, 1755,
  1678, 1607, 1541, 1479, 1423, 1371, 1324, 1282, 1244, 1211, 1182, 1158, 1137, 1122, 1110, 1103,
  1100, 1100, 1101, 1107, 1117, 1131, 1150, 1173, 1200, 1231, 1267, 1308, 1353, 1403, 1458, 1518,
  1582, 1652, 1726, 1806, 1891, 1981, 2075, 2175, 2280, 2389, 2502, 2619, 2739, 2862, 2987, 3113,
  3239, 3364, 3487, 3606, 3719, 3826, 3924, 4012
]
def certNearAsymptoticBandSteps : List Nat :=
  certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandCentralMidSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps ++ certNearAsymptoticBandOuterSteps ++ certNearAsymptoticBandFinalSteps

private theorem certNearAsymptoticBand_entry_valid :
    checkBandChain20D cert20DGlobal 81828260 82654692 certNearAsymptoticBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 82654692 83486692 certNearAsymptoticBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_initial_valid :
    checkBandChain20D cert20DGlobal 83486692 84324950 certNearAsymptoticBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 84324950 85162392 certNearAsymptoticBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lower_valid :
    checkBandChain20D cert20DGlobal 85162392 86003756 certNearAsymptoticBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 86003756 86850228 certNearAsymptoticBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_central_valid :
    checkBandChain20D cert20DGlobal 86850228 87718916 certNearAsymptoticBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 87718916 88649766 certNearAsymptoticBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 88649766 89606298 certNearAsymptoticBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_upper_valid :
    checkBandChain20D cert20DGlobal 89606298 90508342 certNearAsymptoticBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_outer_valid :
    checkBandChain20D cert20DGlobal 90508342 91383042 certNearAsymptoticBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_final_valid :
    checkBandChain20D cert20DGlobal 91383042 92343004 certNearAsymptoticBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certNearAsymptoticBand_valid :
    checkBandChain20D cert20DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 81828260 91383042 92343004
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandCentralMidSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps ++ certNearAsymptoticBandOuterSteps) certNearAsymptoticBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 81828260 90508342 91383042
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandCentralMidSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps) certNearAsymptoticBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 81828260 89606298 90508342
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandCentralMidSteps ++ certNearAsymptoticBandUpperMidSteps) certNearAsymptoticBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 81828260 88649766 89606298
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandCentralMidSteps) certNearAsymptoticBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 81828260 87718916 88649766
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps) certNearAsymptoticBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 81828260 86850228 87718916
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps) certNearAsymptoticBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 81828260 86003756 86850228
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps ++ certNearAsymptoticBandLowerSteps) certNearAsymptoticBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 81828260 85162392 86003756
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandInitialMidSteps) certNearAsymptoticBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 81828260 84324950 85162392
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps ++ certNearAsymptoticBandInitialSteps) certNearAsymptoticBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 81828260 83486692 84324950
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandEntryMidSteps) certNearAsymptoticBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 81828260 82654692 83486692
    (certNearAsymptoticBandEntrySteps) certNearAsymptoticBandEntryMidSteps
    certNearAsymptoticBand_entry_valid certNearAsymptoticBand_entrymid_valid) certNearAsymptoticBand_initial_valid) certNearAsymptoticBand_initialmid_valid) certNearAsymptoticBand_lower_valid) certNearAsymptoticBand_lowermid_valid) certNearAsymptoticBand_central_valid) certNearAsymptoticBand_centralmid_valid) certNearAsymptoticBand_uppermid_valid) certNearAsymptoticBand_upper_valid) certNearAsymptoticBand_outer_valid) certNearAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity20D
