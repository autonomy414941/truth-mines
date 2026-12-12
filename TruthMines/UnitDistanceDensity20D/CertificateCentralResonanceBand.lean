import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateCentralResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
central hypermetric resonance region `[29239782 / 65536, 38622404 / 65536]` (`2392` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certCentralResonanceBandStart : Nat := 29239782

def certCentralResonanceBandEnd : Nat := 38622404

private def certCentralResonanceBandEntrySteps : List Nat := [
  1774, 1833, 1895, 1958, 2023, 2089, 2157, 2225, 2295, 2365, 2435, 2504, 2574, 2642, 2708, 2773,
  2835, 2895, 2950, 3002, 3049, 3092, 3129, 3160, 3184, 3203, 3214, 3216, 3206, 3190, 3168, 3139,
  3104, 3063, 3017, 2967, 2912, 2854, 2793, 2729, 2663, 2595, 2526, 2456, 2386, 2316, 2247, 2178,
  2110, 2043, 1978, 1914, 1852, 1792, 1734, 1678, 1624, 1572, 1523, 1476, 1431, 1389, 1349, 1311,
  1276, 1243, 1212, 1184, 1158, 1134, 1113, 1094, 1077, 1062, 1049, 1039, 1031, 1025, 1021, 1020,
  1020, 1021, 1024, 1029, 1037, 1046, 1058, 1072, 1088, 1107, 1128, 1151, 1176, 1204, 1234, 1266,
  1301, 1338, 1377, 1419, 1463, 1510, 1559, 1610, 1663, 1719, 1776, 1836, 1898, 1962, 2027, 2094,
  2162, 2231, 2301, 2371, 2442, 2512, 2582, 2650, 2717, 2783, 2845, 2905, 2961, 3013, 3061, 3103,
  3140, 3171, 3196, 3214, 3226, 3227, 3217, 3201, 3177, 3148, 3112, 3071, 3025, 2974, 2918, 2860,
  2797, 2733, 2666, 2598, 2528, 2458, 2387, 2317, 2247, 2177, 2109, 2042, 1976, 1912, 1850, 1790,
  1731, 1675, 1621, 1570, 1520, 1473, 1429, 1386, 1346, 1309, 1274, 1241, 1210, 1182, 1156, 1133,
  1112, 1093, 1076, 1062, 1049, 1040, 1032, 1026, 1023, 1022, 1022, 1023, 1027, 1032, 1040, 1051,
  1063, 1077, 1094, 1113, 1135, 1159, 1185
]

private def certCentralResonanceBandEntryMidSteps : List Nat := [
  1213, 1244, 1277, 1312, 1350, 1390, 1433, 1478, 1525, 1575, 1627, 1681, 1738, 1796, 1857, 1920,
  1984, 2050, 2118, 2187, 2257, 2327, 2398, 2469, 2540, 2610, 2679, 2746, 2811, 2873, 2932, 2988,
  3039, 3085, 3126, 3162, 3191, 3214, 3230, 3239, 3235, 3223, 3204, 3178, 3147, 3109, 3065, 3017,
  2964, 2907, 2846, 2783, 2717, 2649, 2579, 2509, 2438, 2367, 2296, 2226, 2156, 2088, 2021, 1955,
  1891, 1830, 1770, 1712, 1656, 1603, 1552, 1503, 1457, 1413, 1371, 1332, 1295, 1261, 1229, 1199,
  1172, 1147, 1125, 1104, 1086, 1070, 1057, 1046, 1037, 1030, 1025, 1023, 1023, 1023, 1025, 1030,
  1037, 1046, 1057, 1071, 1086, 1104, 1125, 1147, 1172, 1200, 1229, 1262, 1296, 1333, 1372, 1414,
  1458, 1504, 1553, 1604, 1658, 1714, 1772, 1832, 1894, 1958, 2024, 2091, 2160, 2230, 2301, 2372,
  2444, 2515, 2586, 2656, 2724, 2791, 2855, 2916, 2973, 3027, 3076, 3119, 3157, 3190, 3215, 3235,
  3247, 3249, 3239, 3223, 3200, 3170, 3134, 3093, 3046, 2994, 2938, 2878, 2816, 2750, 2682, 2613,
  2542, 2471, 2399, 2328, 2257, 2186, 2117, 2049, 1983, 1918, 1855, 1794, 1735, 1678, 1624, 1571,
  1522, 1474, 1429, 1386, 1346, 1309, 1273, 1240, 1210, 1181, 1156, 1132, 1111, 1092, 1075, 1061,
  1049, 1039, 1032, 1026, 1024, 1023, 1023
]

private def certCentralResonanceBandInitialSteps : List Nat := [
  1025, 1028, 1034, 1043, 1054, 1066, 1082, 1099, 1119, 1141, 1166, 1192, 1222, 1253, 1287, 1323,
  1362, 1404, 1447, 1493, 1542, 1593, 1646, 1702, 1759, 1819, 1881, 1945, 2011, 2079, 2148, 2218,
  2289, 2360, 2432, 2504, 2576, 2647, 2716, 2783, 2848, 2911, 2969, 3024, 3074, 3120, 3159, 3193,
  3221, 3241, 3255, 3260, 3252, 3237, 3215, 3186, 3151, 3110, 3064, 3013, 2957, 2898, 2835, 2769,
  2701, 2631, 2560, 2489, 2417, 2345, 2273, 2202, 2132, 2063, 1996, 1931, 1867, 1805, 1746, 1688,
  1633, 1580, 1530, 1482, 1436, 1393, 1352, 1314, 1278, 1244, 1213, 1185, 1158, 1134, 1113, 1094,
  1077, 1062, 1050, 1039, 1032, 1026, 1023, 1022, 1022, 1023, 1027, 1033, 1041, 1051, 1064, 1079,
  1096, 1116, 1138, 1162, 1189, 1218, 1250, 1284, 1320, 1359, 1400, 1444, 1490, 1538, 1589, 1643,
  1698, 1756, 1816, 1879, 1943, 2009, 2077, 2146, 2216, 2288, 2360, 2433, 2505, 2577, 2648, 2718,
  2786, 2852, 2915, 2974, 3030, 3081, 3127, 3167, 3201, 3229, 3250, 3264, 3270, 3262, 3247, 3225,
  3196, 3161, 3120, 3074, 3022, 2966, 2906, 2843, 2777, 2708, 2638, 2567, 2495, 2422, 2350, 2277,
  2206, 2136, 2066, 1999, 1933, 1869, 1807, 1747, 1689, 1633, 1580, 1530, 1481, 1436, 1392, 1351,
  1313, 1277, 1243, 1212, 1183, 1157, 1133, 1111
]

private def certCentralResonanceBandInitialMidSteps : List Nat := [
  1092, 1075, 1060, 1048, 1038, 1030, 1024, 1021, 1020, 1020, 1022, 1025, 1031, 1040, 1050, 1063,
  1078, 1096, 1115, 1138, 1162, 1189, 1218, 1250, 1284, 1321, 1360, 1401, 1445, 1492, 1541, 1592,
  1646, 1702, 1760, 1821, 1884, 1948, 2015, 2083, 2153, 2224, 2296, 2369, 2442, 2515, 2587, 2659,
  2729, 2798, 2864, 2927, 2986, 3042, 3093, 3139, 3179, 3213, 3240, 3261, 3275, 3279, 3271, 3255,
  3232, 3202, 3166, 3124, 3077, 3024, 2968, 2907, 2843, 2776, 2707, 2636, 2564, 2491, 2418, 2345,
  2272, 2200, 2130, 2060, 1992, 1926, 1862, 1800, 1740, 1682, 1627, 1574, 1523, 1475, 1429, 1386,
  1345, 1306, 1271, 1237, 1206, 1177, 1151, 1128, 1106, 1087, 1070, 1056, 1044, 1034, 1026, 1021,
  1018, 1018, 1018, 1019, 1023, 1030, 1038, 1049, 1062, 1078, 1096, 1116, 1139, 1163, 1191, 1221,
  1253, 1288, 1325, 1364, 1406, 1451, 1498, 1547, 1599, 1654, 1710, 1769, 1831, 1894, 1959, 2027,
  2096, 2166, 2238, 2310, 2383, 2457, 2530, 2603, 2675, 2746, 2814, 2880, 2943, 3003, 3058, 3109,
  3154, 3193, 3227, 3253, 3273, 3285, 3287, 3277, 3260, 3236, 3205, 3167, 3124, 3075, 3021, 2963,
  2901, 2836, 2768, 2698, 2627, 2554, 2481, 2407, 2334, 2261, 2189, 2118, 2048, 1980, 1914, 1850,
  1788, 1728, 1670, 1615, 1562, 1512, 1464
]

private def certCentralResonanceBandLowerSteps : List Nat := [
  1418, 1375, 1335, 1297, 1261, 1228, 1198, 1169, 1144, 1120, 1099, 1080, 1064, 1050, 1038, 1029,
  1022, 1017, 1014, 1014, 1014, 1016, 1021, 1028, 1037, 1048, 1062, 1078, 1096, 1117, 1140, 1166,
  1194, 1224, 1257, 1292, 1330, 1370, 1413, 1458, 1506, 1556, 1609, 1664, 1721, 1781, 1843, 1907,
  1973, 2041, 2111, 2182, 2254, 2327, 2401, 2475, 2549, 2622, 2694, 2765, 2834, 2900, 2962, 3022,
  3076, 3126, 3171, 3209, 3241, 3267, 3285, 3296, 3294, 3283, 3264, 3238, 3205, 3166, 3121, 3071,
  3015, 2956, 2893, 2826, 2758, 2687, 2614, 2541, 2467, 2393, 2319, 2246, 2173, 2102, 2033, 1965,
  1899, 1835, 1773, 1713, 1656, 1601, 1548, 1498, 1451, 1405, 1363, 1323, 1285, 1250, 1217, 1187,
  1159, 1134, 1111, 1091, 1072, 1056, 1043, 1032, 1023, 1016, 1012, 1010, 1010, 1010, 1013, 1018,
  1025, 1035, 1047, 1061, 1078, 1097, 1118, 1142, 1168, 1196, 1227, 1261, 1297, 1335, 1376, 1420,
  1466, 1514, 1565, 1618, 1674, 1733, 1793, 1856, 1921, 1988, 2056, 2127, 2198, 2271, 2345, 2419,
  2494, 2568, 2642, 2714, 2785, 2854, 2919, 2982, 3041, 3095, 3144, 3187, 3225, 3256, 3280, 3296,
  3306, 3301, 3287, 3267, 3239, 3204, 3163, 3117, 3065, 3008, 2947, 2883, 2815, 2745, 2673, 2600,
  2526, 2452, 2377, 2303, 2229, 2157, 2086
]

private def certCentralResonanceBandLowerMidSteps : List Nat := [
  2016, 1949, 1883, 1819, 1757, 1698, 1640, 1586, 1534, 1484, 1437, 1392, 1350, 1310, 1273, 1238,
  1206, 1176, 1149, 1124, 1102, 1082, 1064, 1048, 1035, 1025, 1016, 1010, 1006, 1005, 1005, 1006,
  1009, 1014, 1022, 1032, 1045, 1060, 1077, 1096, 1118, 1142, 1169, 1198, 1230, 1264, 1300, 1339,
  1381, 1425, 1472, 1521, 1572, 1627, 1683, 1742, 1803, 1867, 1933, 2000, 2070, 2141, 2213, 2287,
  2361, 2436, 2511, 2585, 2659, 2732, 2803, 2871, 2937, 2999, 3058, 3111, 3160, 3202, 3239, 3269,
  3291, 3307, 3314, 3307, 3292, 3269, 3240, 3204, 3161, 3113, 3060, 3002, 2940, 2874, 2805, 2735,
  2662, 2588, 2513, 2438, 2363, 2289, 2215, 2142, 2071, 2002, 1934, 1868, 1804, 1743, 1683, 1626,
  1572, 1520, 1471, 1424, 1379, 1338, 1298, 1261, 1227, 1195, 1166, 1139, 1115, 1092, 1073, 1055,
  1040, 1028, 1017, 1009, 1003, 1000, 999, 999, 1000, 1004, 1010, 1018, 1028, 1041, 1056, 1074,
  1094, 1116, 1141, 1168, 1197, 1229, 1264, 1301, 1341, 1383, 1427, 1474, 1524, 1576, 1631, 1688,
  1748, 1809, 1874, 1940, 2008, 2078, 2150, 2223, 2297, 2372, 2447, 2522, 2597, 2672, 2745, 2816,
  2884, 2950, 3013, 3071, 3124, 3172, 3214, 3250, 3279, 3301, 3316, 3321, 3313, 3297, 3273, 3243,
  3205, 3162, 3112, 3058, 2999, 2936, 2869, 2800
]

private def certCentralResonanceBandCentralSteps : List Nat := [
  2728, 2655, 2580, 2505, 2430, 2354, 2279, 2205, 2132, 2061, 1991, 1923, 1857, 1794, 1732, 1673,
  1616, 1562, 1510, 1461, 1414, 1370, 1328, 1289, 1252, 1218, 1186, 1157, 1130, 1106, 1084, 1065,
  1047, 1033, 1020, 1010, 1002, 996, 993, 992, 992, 994, 998, 1004, 1012, 1023, 1036, 1051,
  1069, 1089, 1111, 1136, 1164, 1193, 1226, 1260, 1298, 1337, 1380, 1424, 1472, 1522, 1574, 1629,
  1687, 1747, 1809, 1873, 1940, 2009, 2079, 2151, 2224, 2299, 2374, 2450, 2526, 2602, 2676, 2750,
  2821, 2890, 2957, 3019, 3078, 3131, 3180, 3222, 3258, 3287, 3309, 3324, 3329, 3320, 3303, 3279,
  3248, 3211, 3167, 3117, 3062, 3002, 2938, 2871, 2801, 2729, 2655, 2580, 2504, 2428, 2352, 2277,
  2203, 2130, 2058, 1988, 1919, 1853, 1789, 1728, 1668, 1611, 1557, 1505, 1455, 1408, 1364, 1322,
  1283, 1246, 1212, 1180, 1151, 1124, 1100, 1078, 1058, 1041, 1026, 1013, 1003, 995, 989, 986,
  985, 985, 986, 990, 996, 1004, 1015, 1028, 1043, 1061, 1081, 1103, 1128, 1155, 1185, 1217,
  1251, 1289, 1328, 1370, 1415, 1463, 1512, 1565, 1620, 1677, 1737, 1799, 1864, 1931, 1999, 2070,
  2142, 2216, 2291, 2366, 2443, 2519, 2595, 2670, 2745, 2817, 2887, 2954, 3017, 3077, 3131, 3181,
  3224, 3261, 3291, 3314, 3330, 3337, 3329
]

private def certCentralResonanceBandCentralMidSteps : List Nat := [
  3313, 3289, 3259, 3221, 3178, 3128, 3073, 3013, 2950, 2882, 2812, 2740, 2665, 2590, 2514, 2437,
  2361, 2285, 2210, 2136, 2064, 1993, 1925, 1858, 1793, 1731, 1671, 1613, 1559, 1506, 1456, 1409,
  1364, 1322, 1282, 1245, 1210, 1178, 1148, 1121, 1096, 1074, 1053, 1036, 1020, 1007, 997, 988,
  982, 979, 977, 977, 978, 981, 987, 995, 1005, 1017, 1032, 1049, 1069, 1090, 1115, 1141,
  1171, 1202, 1236, 1273, 1312, 1354, 1398, 1445, 1494, 1546, 1601, 1658, 1717, 1779, 1843, 1910,
  1978, 2049, 2121, 2195, 2270, 2346, 2422, 2499, 2576, 2652, 2727, 2800, 2871, 2940, 3005, 3066,
  3122, 3173, 3219, 3258, 3290, 3316, 3333, 3343, 3338, 3325, 3303, 3274, 3238, 3196, 3148, 3094,
  3035, 2972, 2905, 2835, 2762, 2688, 2612, 2536, 2459, 2382, 2306, 2230, 2155, 2082, 2011, 1941,
  1873, 1808, 1745, 1684, 1625, 1569, 1516, 1465, 1417, 1371, 1328, 1287, 1249, 1214, 1180, 1150,
  1122, 1096, 1073, 1052, 1033, 1017, 1003, 992, 983, 976, 971, 969, 969, 969, 971, 976,
  983, 992, 1004, 1017, 1034, 1052, 1073, 1096, 1122, 1150, 1181, 1214, 1250, 1288, 1329, 1372,
  1418, 1466, 1517, 1571, 1627, 1685, 1746, 1810, 1876, 1943, 2013, 2085, 2159, 2233, 2309, 2386,
  2463, 2540, 2617, 2693, 2768, 2841, 2911
]

private def certCentralResonanceBandUpperMidSteps : List Nat := [
  2978, 3042, 3101, 3155, 3204, 3246, 3282, 3311, 3332, 3346, 3349, 3339, 3321, 3295, 3262, 3223,
  3177, 3125, 3068, 3006, 2941, 2872, 2800, 2726, 2650, 2573, 2496, 2419, 2342, 2265, 2190, 2115,
  2043, 1972, 1903, 1836, 1771, 1709, 1649, 1591, 1537, 1484, 1435, 1387, 1343, 1301, 1261, 1224,
  1190, 1158, 1128, 1101, 1077, 1054, 1035, 1017, 1002, 989, 978, 970, 964, 961, 959, 959,
  960, 964, 969, 977, 987, 1000, 1014, 1031, 1051, 1073, 1097, 1124, 1153, 1184, 1218, 1255,
  1294, 1336, 1380, 1427, 1476, 1528, 1583, 1640, 1699, 1761, 1826, 1892, 1961, 2032, 2105, 2179,
  2255, 2331, 2409, 2486, 2564, 2641, 2717, 2792, 2865, 2934, 3001, 3064, 3122, 3175, 3222, 3263,
  3297, 3324, 3344, 3355, 3353, 3341, 3320, 3292, 3257, 3215, 3167, 3113, 3055, 2991, 2924, 2854,
  2781, 2706, 2629, 2552, 2474, 2396, 2319, 2242, 2166, 2092, 2020, 1949, 1880, 1814, 1749, 1687,
  1628, 1571, 1517, 1465, 1416, 1369, 1325, 1283, 1244, 1208, 1174, 1142, 1113, 1087, 1063, 1041,
  1022, 1004, 990, 977, 967, 959, 954, 950, 949, 949, 951, 954, 960, 968, 979, 992,
  1007, 1024, 1044, 1066, 1091, 1118, 1147, 1179, 1213, 1250, 1289, 1331, 1376, 1423, 1472, 1525,
  1580, 1637, 1697, 1759, 1824, 1891, 1961, 2032
]

private def certCentralResonanceBandUpperSteps : List Nat := [
  2105, 2180, 2256, 2333, 2410, 2489, 2567, 2644, 2721, 2796, 2869, 2939, 3006, 3069, 3128, 3181,
  3228, 3270, 3304, 3331, 3350, 3362, 3359, 3346, 3326, 3297, 3262, 3219, 3171, 3116, 3057, 2993,
  2926, 2855, 2781, 2706, 2629, 2551, 2472, 2394, 2316, 2239, 2163, 2089, 2016, 1945, 1876, 1809,
  1744, 1682, 1622, 1565, 1511, 1458, 1409, 1362, 1318, 1276, 1237, 1201, 1166, 1135, 1106, 1079,
  1055, 1033, 1013, 996, 981, 968, 958, 950, 944, 940, 939, 939, 940, 943, 949, 957,
  967, 979, 994, 1011, 1031, 1052, 1076, 1103, 1132, 1163, 1197, 1233, 1272, 1314, 1358, 1405,
  1454, 1506, 1560, 1617, 1677, 1739, 1803, 1870, 1939, 2010, 2083, 2158, 2234, 2311, 2389, 2468,
  2546, 2625, 2702, 2778, 2852, 2924, 2992, 3057, 3117, 3172, 3221, 3265, 3301, 3330, 3352, 3365,
  3368, 3357, 3338, 3311, 3277, 3237, 3189, 3136, 3077, 3014, 2947, 2877, 2803, 2728, 2651, 2572,
  2494, 2415, 2336, 2259, 2182, 2107, 2033, 1961, 1891, 1823, 1758, 1695, 1634, 1576, 1520, 1467,
  1417, 1369, 1324, 1281, 1241, 1204, 1169, 1136, 1106, 1078, 1053, 1030, 1010, 992, 976, 962,
  951, 942, 935, 931, 928, 928, 928, 931, 935, 942, 951, 963, 976, 992, 1011, 1031,
  1054, 1079, 1107, 1137, 1170, 1205, 1243
]

private def certCentralResonanceBandOuterSteps : List Nat := [
  1283, 1326, 1371, 1419, 1470, 1523, 1579, 1637, 1698, 1761, 1827, 1895, 1965, 2037, 2111, 2187,
  2264, 2342, 2421, 2500, 2579, 2657, 2735, 2811, 2884, 2955, 3022, 3086, 3144, 3197, 3245, 3285,
  3319, 3346, 3364, 3375, 3370, 3356, 3334, 3304, 3267, 3223, 3173, 3117, 3056, 2991, 2922, 2849,
  2774, 2698, 2620, 2541, 2461, 2382, 2304, 2226, 2149, 2074, 2001, 1929, 1860, 1793, 1728, 1666,
  1606, 1548, 1493, 1441, 1392, 1345, 1300, 1258, 1219, 1182, 1148, 1116, 1087, 1060, 1036, 1013,
  993, 976, 961, 948, 937, 929, 922, 918, 917, 917, 917, 920, 925, 933, 942, 954,
  968, 985, 1003, 1024, 1048, 1073, 1101, 1132, 1165, 1201, 1239, 1279, 1322, 1368, 1417, 1468,
  1521, 1577, 1636, 1697, 1761, 1827, 1896, 1966, 2039, 2114, 2190, 2267, 2346, 2425, 2505, 2584,
  2663, 2741, 2817, 2891, 2962, 3029, 3093, 3152, 3205, 3252, 3293, 3326, 3352, 3371, 3381, 3375,
  3360, 3338, 3307, 3269, 3225, 3174, 3117, 3056, 2990, 2920, 2847, 2772, 2695, 2616, 2537, 2457,
  2377, 2298, 2220, 2143, 2068, 1994, 1922, 1853, 1785, 1720, 1658, 1598, 1540, 1485, 1433, 1383,
  1336, 1292, 1250, 1210, 1173, 1139, 1107, 1078, 1051, 1026, 1004, 984, 966, 950, 937, 926,
  918, 911, 907, 905, 905, 905, 908
]

private def certCentralResonanceBandFinalSteps : List Nat := [
  913, 920, 929, 940, 954, 970, 988, 1009, 1032, 1057, 1085, 1115, 1147, 1182, 1220, 1260,
  1302, 1348, 1395, 1446, 1499, 1554, 1613, 1673, 1737, 1803, 1871, 1941, 2013, 2088, 2164, 2241,
  2320, 2399, 2479, 2559, 2639, 2717, 2795, 2870, 2942, 3012, 3077, 3138, 3193, 3243, 3286, 3322,
  3351, 3371, 3384, 3384, 3372, 3351, 3323, 3287, 3244, 3195, 3140, 3079, 3014, 2945, 2873, 2798,
  2721, 2642, 2562, 2482, 2402, 2322, 2243, 2166, 2089, 2015, 1942, 1871, 1803, 1737, 1673, 1612,
  1553, 1497, 1444, 1393, 1345, 1299, 1256, 1216, 1178, 1142, 1109, 1079, 1051, 1025, 1002, 981,
  962, 945, 931, 919, 910, 902, 897, 894, 893, 893, 894, 898, 903, 911, 922, 934,
  949, 966, 985, 1006, 1030, 1056, 1085, 1116, 1150, 1186, 1224, 1265, 1309, 1355, 1404, 1455,
  1509, 1566, 1625, 1687, 1751, 1818, 1887, 1958, 2032, 2107, 2184, 2262, 2341, 2421, 2502, 2582,
  2662, 2741, 2818, 2893, 2965, 3033, 3098, 3158, 3212, 3260, 3301, 3336, 3363, 3381, 3392, 3387,
  3372, 3349, 3319, 3281, 3236, 3184, 3127, 3065, 2998, 2928, 2854, 2778, 2699, 2620, 2540, 2459,
  2379, 2299, 2220, 2142, 2066, 1991, 1919, 1848, 1780, 1715, 1651, 1590, 1532, 1477, 1424, 1373,
  1326, 1281, 1238, 1198, 1160, 1125, 1093, 1063
]
def certCentralResonanceBandSteps : List Nat :=
  certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandCentralMidSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps ++ certCentralResonanceBandOuterSteps ++ certCentralResonanceBandFinalSteps

private theorem certCentralResonanceBand_entry_valid :
    checkBandChain20D cert20DGlobal 29239782 30026442 certCentralResonanceBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 30026442 30824430 certCentralResonanceBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_initial_valid :
    checkBandChain20D cert20DGlobal 30824430 31627028 certCentralResonanceBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 31627028 32424206 certCentralResonanceBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lower_valid :
    checkBandChain20D cert20DGlobal 32424206 33211818 certCentralResonanceBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 33211818 33989278 certCentralResonanceBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_central_valid :
    checkBandChain20D cert20DGlobal 33989278 34744500 certCentralResonanceBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 34744500 35492446 certCentralResonanceBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 35492446 36257088 certCentralResonanceBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_upper_valid :
    checkBandChain20D cert20DGlobal 36257088 37035452 certCentralResonanceBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_outer_valid :
    checkBandChain20D cert20DGlobal 37035452 37827518 certCentralResonanceBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_final_valid :
    checkBandChain20D cert20DGlobal 37827518 38622404 certCentralResonanceBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certCentralResonanceBand_valid :
    checkBandChain20D cert20DGlobal certCentralResonanceBandStart certCentralResonanceBandEnd certCentralResonanceBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 29239782 37827518 38622404
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandCentralMidSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps ++ certCentralResonanceBandOuterSteps) certCentralResonanceBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 29239782 37035452 37827518
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandCentralMidSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps) certCentralResonanceBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 29239782 36257088 37035452
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandCentralMidSteps ++ certCentralResonanceBandUpperMidSteps) certCentralResonanceBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 29239782 35492446 36257088
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandCentralMidSteps) certCentralResonanceBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 29239782 34744500 35492446
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps) certCentralResonanceBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 29239782 33989278 34744500
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps) certCentralResonanceBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 29239782 33211818 33989278
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps ++ certCentralResonanceBandLowerSteps) certCentralResonanceBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 29239782 32424206 33211818
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandInitialMidSteps) certCentralResonanceBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 29239782 31627028 32424206
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps ++ certCentralResonanceBandInitialSteps) certCentralResonanceBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 29239782 30824430 31627028
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandEntryMidSteps) certCentralResonanceBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 29239782 30026442 30824430
    (certCentralResonanceBandEntrySteps) certCentralResonanceBandEntryMidSteps
    certCentralResonanceBand_entry_valid certCentralResonanceBand_entrymid_valid) certCentralResonanceBand_initial_valid) certCentralResonanceBand_initialmid_valid) certCentralResonanceBand_lower_valid) certCentralResonanceBand_lowermid_valid) certCentralResonanceBand_central_valid) certCentralResonanceBand_centralmid_valid) certCentralResonanceBand_uppermid_valid) certCentralResonanceBand_upper_valid) certCentralResonanceBand_outer_valid) certCentralResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity20D
