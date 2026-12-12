import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateLowerMidResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower-middle hypermetric resonance region `[20751582 / 65536, 29239782 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certLowerMidResonanceBandStart : Nat := 20751582

def certLowerMidResonanceBandEnd : Nat := 29239782

private def certLowerMidResonanceBandEntrySteps : List Nat := [
  2800, 2775, 2746, 2713, 2676, 2636, 2593, 2546, 2497, 2446, 2393, 2338, 2283, 2226, 2169, 2111,
  2053, 1995, 1938, 1881, 1824, 1769, 1714, 1660, 1608, 1557, 1507, 1458, 1411, 1366, 1322, 1279,
  1238, 1199, 1161, 1124, 1089, 1056, 1024, 994, 965, 938, 912, 887, 864, 842, 822, 803,
  785, 768, 753, 740, 727, 716, 706, 697, 689, 683, 677, 673, 671, 669, 669, 669,
  669, 671, 675, 679, 685, 691, 700, 709, 719, 731, 744, 759, 774, 791, 809, 829,
  850, 872, 896, 921, 947, 975, 1005, 1036, 1068, 1102, 1138, 1175, 1214, 1254, 1296, 1339,
  1384, 1431, 1479, 1528, 1579, 1631, 1684, 1739, 1794, 1851, 1908, 1966, 2024, 2083, 2142, 2200,
  2258, 2315, 2372, 2427, 2480, 2531, 2580, 2627, 2670, 2710, 2746, 2779, 2807, 2830, 2849, 2863,
  2872, 2873, 2866, 2855, 2838, 2816, 2790, 2759, 2725, 2686, 2644, 2599, 2551, 2501, 2448, 2394,
  2338, 2282, 2224, 2166, 2107, 2049, 1990, 1933, 1875, 1819, 1763, 1708, 1655, 1602, 1551, 1502,
  1454, 1407, 1362, 1318, 1276, 1236, 1197, 1159, 1124, 1090, 1057, 1026, 997, 969, 942, 917,
  894, 872, 851, 832, 814, 798, 783, 769, 757, 746, 736, 728, 721, 715, 710, 707,
  705, 704, 704, 705, 707, 710, 714
]

private def certLowerMidResonanceBandEntryMidSteps : List Nat := [
  720, 727, 735, 745, 756, 768, 782, 796, 813, 830, 849, 870, 892, 915, 940, 966,
  994, 1024, 1055, 1087, 1121, 1157, 1194, 1233, 1274, 1316, 1360, 1405, 1452, 1500, 1550, 1601,
  1654, 1708, 1763, 1819, 1876, 1934, 1993, 2052, 2111, 2171, 2230, 2288, 2346, 2403, 2458, 2512,
  2563, 2612, 2658, 2701, 2741, 2777, 2809, 2836, 2859, 2876, 2889, 2896, 2895, 2886, 2873, 2854,
  2831, 2803, 2771, 2734, 2694, 2650, 2604, 2554, 2502, 2449, 2393, 2336, 2279, 2220, 2161, 2102,
  2043, 1984, 1926, 1868, 1811, 1755, 1701, 1647, 1595, 1544, 1495, 1447, 1401, 1356, 1313, 1272,
  1232, 1194, 1157, 1123, 1089, 1058, 1028, 999, 972, 947, 923, 901, 880, 861, 843, 827,
  812, 798, 786, 775, 766, 758, 751, 746, 742, 739, 738, 738, 738, 740, 742, 747,
  752, 759, 767, 777, 788, 801, 814, 830, 846, 864, 884, 905, 928, 952, 978, 1005,
  1034, 1064, 1096, 1130, 1165, 1202, 1241, 1281, 1323, 1367, 1412, 1459, 1507, 1557, 1609, 1661,
  1716, 1771, 1828, 1885, 1944, 2003, 2062, 2122, 2182, 2242, 2301, 2360, 2417, 2473, 2528, 2580,
  2630, 2677, 2720, 2761, 2797, 2829, 2857, 2880, 2898, 2911, 2919, 2917, 2909, 2895, 2876, 2852,
  2824, 2791, 2754, 2713, 2669, 2621, 2571
]

private def certLowerMidResonanceBandInitialSteps : List Nat := [
  2518, 2464, 2408, 2350, 2292, 2232, 2173, 2113, 2053, 1994, 1935, 1877, 1820, 1764, 1709, 1655,
  1603, 1552, 1502, 1454, 1408, 1364, 1321, 1279, 1240, 1202, 1166, 1131, 1098, 1067, 1038, 1010,
  984, 959, 936, 914, 894, 876, 859, 844, 830, 817, 806, 797, 788, 781, 776, 772,
  770, 769, 769, 769, 771, 775, 779, 785, 793, 802, 813, 824, 838, 853, 869, 887,
  906, 928, 950, 974, 1000, 1027, 1056, 1087, 1119, 1153, 1189, 1226, 1265, 1306, 1349, 1393,
  1439, 1486, 1535, 1586, 1638, 1692, 1747, 1803, 1861, 1919, 1978, 2038, 2098, 2159, 2219, 2279,
  2339, 2398, 2456, 2512, 2566, 2618, 2667, 2714, 2757, 2796, 2831, 2862, 2889, 2910, 2926, 2937,
  2942, 2936, 2925, 2909, 2887, 2861, 2830, 2795, 2756, 2712, 2666, 2617, 2565, 2510, 2454, 2397,
  2338, 2279, 2218, 2158, 2098, 2037, 1978, 1919, 1861, 1804, 1748, 1693, 1639, 1588, 1537, 1488,
  1441, 1396, 1352, 1310, 1270, 1231, 1194, 1159, 1126, 1094, 1064, 1036, 1009, 984, 961, 939,
  919, 900, 884, 868, 854, 842, 831, 822, 814, 808, 803, 800, 798, 798, 798, 799,
  802, 806, 812, 819, 828, 838, 850, 863, 878, 894, 912, 932, 953, 976, 1000, 1026,
  1054, 1084, 1115, 1148, 1182, 1219, 1257, 1297
]

private def certLowerMidResonanceBandInitialMidSteps : List Nat := [
  1339, 1382, 1427, 1474, 1523, 1573, 1625, 1678, 1732, 1788, 1846, 1904, 1963, 2023, 2084, 2145,
  2206, 2267, 2328, 2388, 2447, 2504, 2560, 2614, 2665, 2713, 2758, 2800, 2837, 2870, 2899, 2923,
  2941, 2954, 2962, 2960, 2951, 2937, 2917, 2892, 2862, 2828, 2790, 2748, 2702, 2653, 2601, 2547,
  2491, 2433, 2374, 2314, 2253, 2192, 2131, 2070, 2010, 1950, 1891, 1834, 1777, 1721, 1667, 1614,
  1563, 1514, 1466, 1420, 1376, 1333, 1292, 1253, 1216, 1180, 1147, 1115, 1085, 1056, 1029, 1004,
  981, 959, 939, 921, 904, 889, 876, 864, 854, 845, 838, 832, 828, 825, 825, 825,
  825, 827, 831, 836, 843, 852, 862, 874, 887, 902, 918, 936, 956, 977, 1000, 1025,
  1052, 1080, 1110, 1142, 1175, 1210, 1247, 1286, 1327, 1370, 1414, 1460, 1508, 1557, 1608, 1661,
  1716, 1771, 1828, 1887, 1946, 2006, 2067, 2129, 2190, 2252, 2313, 2374, 2434, 2493, 2551, 2606,
  2659, 2709, 2756, 2800, 2840, 2876, 2907, 2933, 2954, 2970, 2980, 2983, 2976, 2964, 2946, 2923,
  2895, 2862, 2825, 2783, 2738, 2690, 2639, 2585, 2529, 2471, 2412, 2351, 2290, 2229, 2167, 2106,
  2045, 1984, 1924, 1866, 1808, 1751, 1697, 1643, 1591, 1541, 1492, 1445, 1400, 1357, 1316, 1276,
  1238, 1203, 1168, 1136, 1105, 1077, 1050
]

private def certLowerMidResonanceBandLowerSteps : List Nat := [
  1025, 1001, 980, 960, 941, 925, 910, 896, 885, 875, 867, 860, 855, 851, 850, 849,
  849, 851, 854, 858, 865, 873, 882, 893, 906, 921, 937, 955, 974, 996, 1019, 1043,
  1070, 1098, 1128, 1160, 1194, 1230, 1267, 1306, 1347, 1391, 1435, 1482, 1530, 1581, 1632, 1686,
  1741, 1797, 1855, 1914, 1974, 2035, 2097, 2159, 2221, 2283, 2345, 2407, 2467, 2526, 2584, 2639,
  2692, 2742, 2788, 2831, 2870, 2905, 2935, 2960, 2980, 2994, 3002, 3001, 2992, 2978, 2958, 2933,
  2902, 2868, 2828, 2785, 2738, 2688, 2635, 2580, 2522, 2463, 2403, 2342, 2280, 2217, 2155, 2093,
  2032, 1971, 1911, 1852, 1795, 1739, 1684, 1631, 1580, 1530, 1482, 1436, 1391, 1349, 1308, 1269,
  1232, 1197, 1164, 1133, 1103, 1076, 1050, 1026, 1004, 983, 965, 948, 932, 919, 907, 897,
  889, 882, 877, 873, 872, 872, 872, 874, 877, 882, 889, 897, 907, 919, 933, 948,
  965, 984, 1004, 1026, 1051, 1076, 1104, 1134, 1165, 1198, 1234, 1271, 1310, 1351, 1393, 1438,
  1484, 1533, 1583, 1635, 1688, 1743, 1800, 1858, 1917, 1978, 2039, 2101, 2164, 2226, 2289, 2352,
  2414, 2475, 2535, 2593, 2649, 2703, 2754, 2802, 2846, 2885, 2921, 2951, 2977, 2997, 3012, 3021,
  3021, 3012, 2998, 2978, 2953, 2922, 2887, 2847
]

private def certLowerMidResonanceBandLowerMidSteps : List Nat := [
  2804, 2757, 2706, 2652, 2596, 2538, 2479, 2418, 2356, 2293, 2230, 2168, 2105, 2043, 1982, 1922,
  1862, 1805, 1748, 1693, 1640, 1588, 1538, 1490, 1444, 1399, 1356, 1316, 1277, 1240, 1206, 1173,
  1142, 1112, 1085, 1060, 1036, 1015, 995, 976, 960, 946, 933, 922, 912, 905, 899, 895,
  893, 892, 892, 893, 896, 901, 907, 915, 925, 937, 950, 965, 982, 1001, 1021, 1044,
  1068, 1094, 1122, 1152, 1184, 1217, 1253, 1290, 1330, 1371, 1415, 1460, 1507, 1556, 1607, 1659,
  1714, 1770, 1827, 1886, 1946, 2007, 2069, 2132, 2195, 2259, 2322, 2385, 2448, 2509, 2569, 2627,
  2683, 2737, 2787, 2834, 2877, 2916, 2950, 2979, 3003, 3022, 3034, 3041, 3037, 3026, 3009, 2987,
  2959, 2927, 2889, 2847, 2802, 2753, 2700, 2645, 2587, 2528, 2467, 2405, 2342, 2279, 2216, 2152,
  2089, 2027, 1966, 1906, 1847, 1789, 1733, 1678, 1625, 1574, 1525, 1477, 1432, 1388, 1346, 1306,
  1269, 1233, 1199, 1167, 1137, 1109, 1083, 1059, 1036, 1016, 997, 980, 966, 952, 941, 932,
  924, 918, 914, 911, 911, 911, 912, 915, 920, 926, 935, 945, 957, 971, 986, 1004,
  1023, 1044, 1067, 1092, 1119, 1148, 1179, 1211, 1246, 1283, 1321, 1362, 1404, 1449, 1495, 1544,
  1594, 1646, 1700, 1756, 1813, 1871, 1931
]

private def certLowerMidResonanceBandCentralSteps : List Nat := [
  1993, 2055, 2118, 2182, 2246, 2310, 2373, 2437, 2499, 2560, 2620, 2677, 2732, 2784, 2833, 2878,
  2919, 2955, 2987, 3013, 3034, 3048, 3057, 3057, 3048, 3033, 3012, 2986, 2954, 2918, 2877, 2832,
  2784, 2731, 2677, 2619, 2560, 2498, 2436, 2373, 2309, 2245, 2181, 2118, 2055, 1993, 1931, 1872,
  1813, 1756, 1701, 1647, 1595, 1545, 1497, 1451, 1407, 1364, 1324, 1286, 1250, 1215, 1183, 1153,
  1124, 1098, 1074, 1051, 1031, 1012, 995, 980, 967, 956, 947, 939, 934, 930, 928, 928,
  928, 929, 933, 938, 945, 955, 965, 978, 993, 1009, 1028, 1048, 1070, 1094, 1121, 1149,
  1179, 1211, 1245, 1281, 1319, 1359, 1401, 1445, 1491, 1540, 1590, 1641, 1695, 1751, 1808, 1866,
  1926, 1988, 2050, 2114, 2178, 2242, 2307, 2371, 2435, 2499, 2561, 2621, 2680, 2736, 2789, 2839,
  2885, 2927, 2965, 2998, 3025, 3047, 3063, 3074, 3075, 3067, 3053, 3033, 3007, 2976, 2940, 2899,
  2854, 2806, 2753, 2698, 2641, 2581, 2519, 2456, 2393, 2328, 2264, 2199, 2135, 2071, 2009, 1947,
  1887, 1828, 1770, 1714, 1660, 1608, 1557, 1509, 1462, 1418, 1375, 1335, 1297, 1260, 1226, 1193,
  1163, 1135, 1108, 1084, 1062, 1041, 1023, 1006, 992, 979, 968, 959, 952, 947, 944, 943,
  943, 943, 946, 950, 956, 964, 974
]

private def certLowerMidResonanceBandCentralMidSteps : List Nat := [
  986, 1000, 1015, 1033, 1052, 1074, 1097, 1123, 1150, 1180, 1211, 1245, 1280, 1318, 1358, 1400,
  1443, 1489, 1537, 1587, 1639, 1692, 1748, 1805, 1864, 1924, 1986, 2048, 2112, 2176, 2241, 2307,
  2372, 2436, 2500, 2563, 2625, 2684, 2741, 2795, 2846, 2894, 2937, 2976, 3009, 3038, 3061, 3078,
  3089, 3092, 3084, 3071, 3051, 3026, 2995, 2959, 2919, 2874, 2825, 2772, 2717, 2659, 2599, 2537,
  2473, 2409, 2344, 2279, 2214, 2149, 2085, 2022, 1960, 1899, 1839, 1781, 1725, 1670, 1618, 1567,
  1518, 1471, 1426, 1384, 1343, 1305, 1268, 1234, 1201, 1171, 1143, 1117, 1093, 1070, 1050, 1032,
  1016, 1002, 989, 979, 970, 964, 959, 957, 956, 956, 957, 960, 965, 972, 981, 992,
  1005, 1020, 1037, 1055, 1076, 1099, 1123, 1150, 1179, 1210, 1243, 1278, 1315, 1354, 1396, 1439,
  1484, 1532, 1581, 1633, 1686, 1742, 1799, 1858, 1918, 1980, 2043, 2107, 2171, 2237, 2302, 2368,
  2434, 2498, 2562, 2624, 2685, 2743, 2798, 2851, 2899, 2944, 2984, 3019, 3049, 3073, 3091, 3104,
  3109, 3102, 3089, 3070, 3046, 3016, 2980, 2940, 2895, 2846, 2794, 2738, 2680, 2619, 2557, 2493,
  2428, 2362, 2297, 2231, 2166, 2101, 2037, 1975, 1913, 1853, 1795, 1738, 1683, 1630, 1578, 1529,
  1482, 1437, 1394, 1353, 1314, 1277, 1243, 1210
]

private def certLowerMidResonanceBandUpperMidSteps : List Nat := [
  1180, 1152, 1126, 1102, 1079, 1059, 1041, 1025, 1011, 999, 989, 981, 975, 971, 969, 968,
  968, 970, 974, 979, 987, 997, 1008, 1022, 1038, 1055, 1075, 1097, 1120, 1146, 1174, 1204,
  1236, 1270, 1306, 1345, 1385, 1428, 1473, 1520, 1569, 1620, 1673, 1728, 1784, 1843, 1903, 1965,
  2028, 2092, 2157, 2223, 2289, 2355, 2421, 2487, 2552, 2615, 2677, 2736, 2793, 2847, 2897, 2944,
  2986, 3023, 3055, 3081, 3101, 3116, 3124, 3120, 3109, 3092, 3069, 3040, 3005, 2966, 2922, 2874,
  2822, 2766, 2708, 2647, 2585, 2521, 2456, 2390, 2323, 2257, 2191, 2126, 2061, 1998, 1936, 1875,
  1815, 1758, 1702, 1648, 1596, 1546, 1498, 1453, 1409, 1368, 1328, 1291, 1256, 1223, 1192, 1164,
  1137, 1113, 1091, 1070, 1052, 1036, 1022, 1010, 999, 991, 985, 981, 979, 979, 979, 981,
  985, 991, 999, 1009, 1021, 1035, 1051, 1069, 1089, 1112, 1136, 1162, 1191, 1222, 1254, 1289,
  1327, 1366, 1407, 1451, 1497, 1545, 1595, 1647, 1701, 1757, 1815, 1874, 1935, 1998, 2062, 2127,
  2193, 2259, 2326, 2393, 2459, 2525, 2590, 2653, 2715, 2774, 2830, 2883, 2932, 2977, 3017, 3052,
  3082, 3106, 3123, 3135, 3138, 3130, 3116, 3096, 3070, 3038, 3001, 2958, 2912, 2861, 2807, 2750,
  2690, 2627, 2563, 2498, 2432, 2365, 2299
]

private def certLowerMidResonanceBandUpperSteps : List Nat := [
  2232, 2166, 2100, 2036, 1972, 1910, 1850, 1791, 1734, 1679, 1626, 1575, 1526, 1479, 1434, 1391,
  1351, 1313, 1277, 1243, 1211, 1182, 1154, 1129, 1106, 1085, 1066, 1049, 1034, 1021, 1011, 1002,
  996, 991, 989, 988, 988, 990, 993, 999, 1007, 1017, 1029, 1042, 1058, 1077, 1097, 1119,
  1143, 1170, 1198, 1229, 1262, 1297, 1335, 1374, 1416, 1460, 1506, 1555, 1605, 1658, 1712, 1768,
  1827, 1887, 1949, 2012, 2076, 2142, 2208, 2275, 2343, 2410, 2477, 2543, 2609, 2672, 2734, 2793,
  2849, 2902, 2951, 2996, 3036, 3070, 3100, 3123, 3140, 3151, 3152, 3143, 3127, 3106, 3078, 3045,
  3007, 2963, 2915, 2863, 2808, 2750, 2689, 2625, 2561, 2495, 2428, 2360, 2293, 2226, 2159, 2094,
  2029, 1965, 1903, 1843, 1784, 1727, 1672, 1619, 1568, 1520, 1473, 1428, 1386, 1346, 1308, 1273,
  1240, 1208, 1179, 1153, 1128, 1105, 1085, 1067, 1051, 1037, 1025, 1015, 1007, 1001, 998, 996,
  996, 997, 999, 1004, 1011, 1020, 1031, 1044, 1059, 1076, 1095, 1117, 1141, 1166, 1194, 1224,
  1257, 1291, 1328, 1367, 1408, 1452, 1498, 1546, 1596, 1648, 1702, 1758, 1817, 1877, 1938, 2001,
  2066, 2132, 2199, 2266, 2334, 2402, 2469, 2536, 2602, 2667, 2730, 2790, 2848, 2902, 2952, 2999,
  3040, 3076, 3107, 3132, 3150, 3163, 3166, 3159
]

private def certLowerMidResonanceBandOuterSteps : List Nat := [
  3145, 3124, 3097, 3065, 3027, 2984, 2937, 2885, 2830, 2772, 2710, 2647, 2582, 2516, 2448, 2380,
  2313, 2245, 2178, 2111, 2046, 1982, 1919, 1858, 1798, 1741, 1685, 1632, 1580, 1531, 1484, 1439,
  1396, 1356, 1317, 1281, 1248, 1216, 1187, 1160, 1135, 1112, 1092, 1074, 1057, 1043, 1031, 1021,
  1014, 1008, 1004, 1003, 1003, 1004, 1007, 1012, 1019, 1028, 1039, 1052, 1068, 1085, 1105, 1127,
  1151, 1178, 1206, 1237, 1270, 1305, 1343, 1382, 1424, 1469, 1515, 1564, 1615, 1668, 1723, 1780,
  1839, 1900, 1963, 2027, 2092, 2159, 2226, 2294, 2363, 2431, 2499, 2566, 2633, 2697, 2760, 2820,
  2877, 2930, 2980, 3025, 3065, 3100, 3129, 3152, 3168, 3178, 3178, 3168, 3151, 3128, 3099, 3064,
  3024, 2979, 2930, 2876, 2819, 2759, 2697, 2632, 2566, 2498, 2430, 2362, 2293, 2225, 2158, 2091,
  2026, 1962, 1900, 1839, 1780, 1723, 1667, 1614, 1564, 1515, 1469, 1424, 1383, 1343, 1305, 1270,
  1238, 1207, 1179, 1153, 1129, 1107, 1088, 1070, 1055, 1042, 1031, 1022, 1016, 1011, 1009, 1009,
  1009, 1011, 1015, 1021, 1030, 1040, 1053, 1068, 1085, 1104, 1125, 1149, 1175, 1203, 1233, 1266,
  1300, 1337, 1377, 1419, 1462, 1509, 1557, 1608, 1661, 1716, 1773, 1832, 1893, 1955, 2020, 2085,
  2152, 2220, 2288, 2357, 2426, 2495, 2563
]

private def certLowerMidResonanceBandFinalSteps : List Nat := [
  2630, 2695, 2759, 2820, 2878, 2933, 2983, 3029, 3071, 3107, 3137, 3161, 3179, 3190, 3191, 3182,
  3166, 3144, 3116, 3081, 3042, 2997, 2947, 2894, 2837, 2777, 2714, 2649, 2582, 2514, 2446, 2377,
  2308, 2239, 2171, 2104, 2038, 1974, 1910, 1849, 1790, 1732, 1676, 1623, 1572, 1523, 1476, 1431,
  1389, 1349, 1311, 1276, 1243, 1212, 1183, 1157, 1133, 1111, 1092, 1075, 1059, 1046, 1035, 1027,
  1020, 1016, 1014, 1014, 1014, 1016, 1020, 1027, 1036, 1046, 1059, 1075, 1092, 1111, 1133, 1157,
  1184, 1212, 1243, 1276, 1311, 1349, 1389, 1431, 1476, 1523, 1572, 1624, 1678, 1733, 1791, 1851,
  1913, 1976, 2041, 2107, 2175, 2243, 2312, 2382, 2451, 2520, 2589, 2656, 2722, 2785, 2846, 2904,
  2958, 3007, 3053, 3093, 3128, 3157, 3179, 3195, 3204, 3202, 3190, 3172, 3148, 3118, 3081, 3039,
  2993, 2942, 2886, 2828, 2766, 2702, 2636, 2568, 2500, 2430, 2361, 2291, 2222, 2154, 2087, 2021,
  1957, 1894, 1832, 1773, 1716, 1661, 1608, 1557, 1508, 1462, 1418, 1377, 1338, 1301, 1266, 1234,
  1204, 1176, 1150, 1127, 1106, 1088, 1071, 1057, 1045, 1035, 1027, 1022, 1018, 1017, 1017, 1018,
  1022, 1027, 1035, 1045, 1057, 1071, 1087, 1106, 1127, 1150, 1175, 1203, 1233, 1265, 1300, 1337,
  1376, 1418, 1462, 1508, 1557, 1608, 1661, 1716
]
def certLowerMidResonanceBandSteps : List Nat :=
  certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps ++ certLowerMidResonanceBandCentralMidSteps ++ certLowerMidResonanceBandUpperMidSteps ++ certLowerMidResonanceBandUpperSteps ++ certLowerMidResonanceBandOuterSteps ++ certLowerMidResonanceBandFinalSteps

private theorem certLowerMidResonanceBand_entry_valid :
    checkBandChain20D cert20DGlobal 20751582 21355950 certLowerMidResonanceBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 21355950 22034558 certLowerMidResonanceBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_initial_valid :
    checkBandChain20D cert20DGlobal 22034558 22635494 certLowerMidResonanceBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 22635494 23380070 certLowerMidResonanceBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_lower_valid :
    checkBandChain20D cert20DGlobal 23380070 24073776 certLowerMidResonanceBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 24073776 24729862 certLowerMidResonanceBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_central_valid :
    checkBandChain20D cert20DGlobal 24729862 25480862 certLowerMidResonanceBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 25480862 26259176 certLowerMidResonanceBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 26259176 27014562 certLowerMidResonanceBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_upper_valid :
    checkBandChain20D cert20DGlobal 27014562 27743860 certLowerMidResonanceBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_outer_valid :
    checkBandChain20D cert20DGlobal 27743860 28472994 certLowerMidResonanceBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerMidResonanceBand_final_valid :
    checkBandChain20D cert20DGlobal 28472994 29239782 certLowerMidResonanceBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certLowerMidResonanceBand_valid :
    checkBandChain20D cert20DGlobal certLowerMidResonanceBandStart certLowerMidResonanceBandEnd certLowerMidResonanceBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 20751582 28472994 29239782
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps ++ certLowerMidResonanceBandCentralMidSteps ++ certLowerMidResonanceBandUpperMidSteps ++ certLowerMidResonanceBandUpperSteps ++ certLowerMidResonanceBandOuterSteps) certLowerMidResonanceBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 20751582 27743860 28472994
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps ++ certLowerMidResonanceBandCentralMidSteps ++ certLowerMidResonanceBandUpperMidSteps ++ certLowerMidResonanceBandUpperSteps) certLowerMidResonanceBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 20751582 27014562 27743860
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps ++ certLowerMidResonanceBandCentralMidSteps ++ certLowerMidResonanceBandUpperMidSteps) certLowerMidResonanceBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 20751582 26259176 27014562
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps ++ certLowerMidResonanceBandCentralMidSteps) certLowerMidResonanceBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 20751582 25480862 26259176
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps ++ certLowerMidResonanceBandCentralSteps) certLowerMidResonanceBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 20751582 24729862 25480862
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps ++ certLowerMidResonanceBandLowerSteps ++ certLowerMidResonanceBandLowerMidSteps) certLowerMidResonanceBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 20751582 24073776 24729862
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps ++ certLowerMidResonanceBandLowerSteps) certLowerMidResonanceBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 20751582 23380070 24073776
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps ++ certLowerMidResonanceBandInitialMidSteps) certLowerMidResonanceBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 20751582 22635494 23380070
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps ++ certLowerMidResonanceBandInitialSteps) certLowerMidResonanceBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 20751582 22034558 22635494
    (certLowerMidResonanceBandEntrySteps ++ certLowerMidResonanceBandEntryMidSteps) certLowerMidResonanceBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 20751582 21355950 22034558
    (certLowerMidResonanceBandEntrySteps) certLowerMidResonanceBandEntryMidSteps
    certLowerMidResonanceBand_entry_valid certLowerMidResonanceBand_entrymid_valid) certLowerMidResonanceBand_initial_valid) certLowerMidResonanceBand_initialmid_valid) certLowerMidResonanceBand_lower_valid) certLowerMidResonanceBand_lowermid_valid) certLowerMidResonanceBand_central_valid) certLowerMidResonanceBand_centralmid_valid) certLowerMidResonanceBand_uppermid_valid) certLowerMidResonanceBand_upper_valid) certLowerMidResonanceBand_outer_valid) certLowerMidResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity20D
