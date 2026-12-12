import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateUpperMidResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper-middle hypermetric resonance region `[38622404 / 65536, 47279206 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certUpperMidResonanceBandStart : Nat := 38622404

def certUpperMidResonanceBandEnd : Nat := 47279206

private def certUpperMidResonanceBandEntrySteps : List Nat := [
  1035, 1010, 987, 966, 947, 931, 918, 906, 896, 889, 884, 881, 880, 880, 882, 885,
  891, 899, 910, 922, 937, 954, 973, 994, 1018, 1044, 1073, 1104, 1137, 1173, 1212, 1252,
  1296, 1342, 1391, 1442, 1496, 1553, 1612, 1674, 1738, 1805, 1874, 1945, 2018, 2094, 2171, 2249,
  2329, 2409, 2490, 2571, 2651, 2731, 2808, 2884, 2957, 3027, 3092, 3153, 3208, 3258, 3301, 3336,
  3364, 3384, 3396, 3394, 3380, 3358, 3328, 3291, 3247, 3196, 3139, 3077, 3011, 2941, 2867, 2790,
  2712, 2632, 2552, 2471, 2390, 2309, 2230, 2151, 2074, 1999, 1926, 1855, 1786, 1720, 1656, 1595,
  1536, 1479, 1426, 1375, 1326, 1281, 1237, 1197, 1159, 1123, 1090, 1059, 1031, 1005, 981, 960,
  940, 924, 909, 897, 886, 878, 872, 869, 867, 867, 868, 871, 876, 883, 892, 904,
  918, 934, 952, 972, 995, 1020, 1048, 1078, 1110, 1144, 1182, 1221, 1263, 1308, 1356, 1406,
  1458, 1514, 1572, 1632, 1695, 1761, 1829, 1899, 1972, 2046, 2123, 2201, 2280, 2360, 2441, 2523,
  2604, 2684, 2764, 2841, 2916, 2989, 3057, 3121, 3180, 3234, 3281, 3321, 3354, 3379, 3396, 3403,
  3395, 3377, 3352, 3319, 3278, 3231, 3178, 3118, 3054, 2985, 2913, 2838, 2760, 2680, 2600, 2518,
  2437, 2356, 2275, 2196, 2118, 2041, 1966
]

private def certUpperMidResonanceBandEntryMidSteps : List Nat := [
  1894, 1823, 1755, 1689, 1626, 1565, 1507, 1452, 1399, 1349, 1301, 1256, 1214, 1174, 1137, 1102,
  1069, 1039, 1011, 986, 963, 942, 924, 907, 893, 881, 872, 864, 858, 855, 854, 854,
  855, 858, 864, 871, 881, 893, 907, 923, 941, 962, 985, 1010, 1038, 1068, 1100, 1135,
  1172, 1212, 1254, 1299, 1347, 1397, 1450, 1505, 1563, 1624, 1687, 1753, 1821, 1891, 1964, 2039,
  2116, 2194, 2274, 2354, 2436, 2518, 2599, 2680, 2760, 2838, 2914, 2987, 3056, 3121, 3180, 3234,
  3282, 3323, 3357, 3382, 3400, 3409, 3401, 3384, 3359, 3326, 3286, 3238, 3185, 3125, 3061, 2992,
  2920, 2844, 2766, 2686, 2605, 2523, 2442, 2360, 2279, 2199, 2120, 2043, 1968, 1895, 1824, 1755,
  1689, 1626, 1564, 1506, 1450, 1397, 1346, 1298, 1253, 1210, 1169, 1132, 1096, 1063, 1033, 1005,
  979, 955, 934, 915, 898, 883, 871, 861, 852, 846, 843, 841, 841, 841, 843, 848,
  855, 864, 875, 888, 903, 921, 941, 963, 987, 1014, 1043, 1074, 1108, 1144, 1183, 1224,
  1268, 1314, 1363, 1415, 1469, 1526, 1585, 1647, 1712, 1779, 1849, 1921, 1995, 2071, 2148, 2228,
  2308, 2390, 2472, 2554, 2636, 2717, 2797, 2874, 2949, 3021, 3088, 3151, 3209, 3261, 3306, 3344,
  3374, 3396, 3410, 3411, 3399, 3379, 3350
]

private def certUpperMidResonanceBandInitialSteps : List Nat := [
  3313, 3270, 3219, 3163, 3100, 3034, 2963, 2888, 2811, 2732, 2651, 2569, 2486, 2404, 2322, 2241,
  2162, 2083, 2007, 1932, 1860, 1789, 1721, 1656, 1593, 1533, 1475, 1420, 1368, 1318, 1271, 1227,
  1185, 1145, 1108, 1074, 1041, 1012, 984, 959, 936, 916, 897, 881, 867, 855, 845, 837,
  832, 828, 827, 827, 828, 831, 836, 843, 852, 863, 877, 892, 910, 930, 952, 977,
  1004, 1033, 1064, 1098, 1134, 1173, 1214, 1258, 1305, 1354, 1406, 1460, 1517, 1577, 1639, 1704,
  1771, 1841, 1913, 1987, 2063, 2141, 2221, 2302, 2384, 2466, 2549, 2631, 2713, 2793, 2871, 2947,
  3019, 3087, 3151, 3209, 3262, 3308, 3346, 3377, 3400, 3415, 3417, 3405, 3385, 3357, 3321, 3277,
  3227, 3170, 3108, 3041, 2970, 2895, 2817, 2738, 2656, 2574, 2491, 2409, 2326, 2245, 2165, 2086,
  2009, 1934, 1861, 1790, 1722, 1656, 1593, 1532, 1474, 1418, 1365, 1315, 1268, 1223, 1180, 1140,
  1103, 1068, 1035, 1005, 977, 952, 928, 907, 888, 871, 857, 844, 834, 826, 820, 815,
  813, 813, 813, 816, 820, 826, 835, 845, 858, 873, 889, 908, 930, 953, 979, 1007,
  1037, 1070, 1105, 1143, 1183, 1226, 1271, 1319, 1369, 1422, 1478, 1536, 1597, 1661, 1727, 1795,
  1866, 1940, 2015, 2092, 2172, 2252, 2334, 2416
]

private def certUpperMidResonanceBandInitialMidSteps : List Nat := [
  2499, 2582, 2665, 2746, 2826, 2904, 2979, 3050, 3117, 3179, 3235, 3286, 3329, 3365, 3393, 3412,
  3423, 3418, 3403, 3379, 3348, 3308, 3261, 3208, 3149, 3084, 3015, 2942, 2866, 2787, 2706, 2624,
  2541, 2457, 2374, 2292, 2211, 2130, 2052, 1975, 1901, 1828, 1758, 1691, 1625, 1563, 1503, 1446,
  1391, 1339, 1290, 1243, 1198, 1157, 1118, 1081, 1047, 1015, 985, 958, 933, 910, 889, 871,
  855, 841, 829, 819, 811, 805, 801, 799, 799, 800, 802, 807, 813, 822, 832, 845,
  860, 877, 896, 917, 941, 967, 995, 1025, 1058, 1093, 1131, 1171, 1213, 1258, 1306, 1356,
  1409, 1465, 1523, 1584, 1648, 1714, 1782, 1853, 1927, 2002, 2080, 2159, 2240, 2322, 2405, 2488,
  2571, 2655, 2737, 2817, 2896, 2971, 3043, 3111, 3175, 3232, 3284, 3328, 3365, 3394, 3415, 3428,
  3425, 3411, 3388, 3357, 3318, 3272, 3219, 3160, 3096, 3027, 2954, 2878, 2799, 2717, 2635, 2552,
  2468, 2385, 2302, 2220, 2139, 2060, 1983, 1907, 1834, 1764, 1695, 1630, 1566, 1506, 1448, 1393,
  1340, 1290, 1243, 1198, 1155, 1116, 1078, 1043, 1011, 981, 953, 927, 904, 882, 863, 846,
  832, 819, 808, 800, 793, 788, 786, 785, 785, 787, 790, 796, 804, 813, 825, 839,
  855, 873, 893, 915, 940, 967, 996
]

private def certUpperMidResonanceBandLowerSteps : List Nat := [
  1027, 1061, 1097, 1136, 1177, 1220, 1266, 1315, 1367, 1421, 1477, 1537, 1599, 1663, 1731, 1800,
  1872, 1947, 2023, 2101, 2182, 2263, 2346, 2429, 2513, 2597, 2680, 2762, 2843, 2921, 2996, 3067,
  3134, 3196, 3252, 3302, 3345, 3380, 3407, 3425, 3435, 3427, 3410, 3384, 3351, 3309, 3261, 3206,
  3145, 3078, 3008, 2933, 2855, 2775, 2693, 2610, 2526, 2442, 2358, 2275, 2193, 2113, 2034, 1957,
  1882, 1809, 1739, 1671, 1606, 1543, 1483, 1426, 1371, 1319, 1269, 1222, 1178, 1136, 1097, 1060,
  1026, 993, 964, 936, 911, 888, 867, 848, 831, 817, 804, 794, 785, 778, 774, 772,
  771, 771, 773, 776, 782, 789, 799, 811, 824, 840, 858, 878, 900, 924, 951, 979,
  1011, 1044, 1080, 1118, 1159, 1202, 1248, 1296, 1347, 1401, 1457, 1516, 1577, 1641, 1708, 1778,
  1849, 1923, 2000, 2078, 2158, 2240, 2322, 2406, 2490, 2575, 2659, 2742, 2823, 2902, 2979, 3051,
  3120, 3184, 3242, 3294, 3338, 3376, 3405, 3426, 3438, 3435, 3420, 3397, 3365, 3325, 3279, 3225,
  3165, 3100, 3030, 2956, 2878, 2798, 2716, 2633, 2549, 2464, 2380, 2296, 2213, 2132, 2052, 1975,
  1899, 1825, 1754, 1685, 1619, 1555, 1494, 1436, 1380, 1327, 1276, 1229, 1183, 1140, 1100, 1062,
  1027, 994, 963, 935, 909, 885, 863, 843
]

private def certUpperMidResonanceBandLowerMidSteps : List Nat := [
  825, 810, 796, 785, 775, 768, 762, 759, 757, 757, 757, 760, 764, 771, 779, 789,
  802, 816, 833, 851, 872, 894, 919, 946, 976, 1008, 1042, 1078, 1117, 1158, 1202, 1248,
  1297, 1349, 1403, 1460, 1520, 1582, 1647, 1714, 1784, 1857, 1931, 2008, 2087, 2168, 2250, 2333,
  2417, 2502, 2587, 2671, 2754, 2836, 2915, 2991, 3064, 3133, 3196, 3254, 3305, 3349, 3385, 3413,
  3433, 3444, 3438, 3422, 3398, 3365, 3324, 3275, 3220, 3159, 3093, 3022, 2947, 2869, 2788, 2705,
  2621, 2537, 2452, 2367, 2283, 2200, 2119, 2039, 1961, 1885, 1811, 1740, 1672, 1605, 1542, 1481,
  1423, 1367, 1314, 1264, 1216, 1171, 1128, 1088, 1050, 1015, 982, 951, 923, 896, 872, 851,
  831, 813, 797, 784, 772, 762, 754, 749, 745, 743, 743, 743, 745, 749, 755, 763,
  773, 785, 799, 815, 833, 853, 875, 899, 926, 954, 985, 1018, 1054, 1092, 1132, 1175,
  1221, 1269, 1320, 1373, 1429, 1487, 1549, 1613, 1679, 1748, 1820, 1894, 1970, 2048, 2129, 2211,
  2294, 2378, 2463, 2548, 2633, 2717, 2800, 2881, 2959, 3034, 3105, 3171, 3232, 3286, 3334, 3374,
  3406, 3430, 3445, 3448, 3436, 3415, 3385, 3348, 3302, 3250, 3192, 3127, 3058, 2984, 2907, 2827,
  2744, 2660, 2576, 2490, 2405, 2320, 2236
]

private def certUpperMidResonanceBandCentralSteps : List Nat := [
  2154, 2073, 1994, 1917, 1842, 1769, 1699, 1631, 1566, 1504, 1444, 1387, 1332, 1281, 1231, 1185,
  1141, 1099, 1060, 1023, 989, 957, 927, 900, 875, 851, 830, 811, 794, 779, 766, 755,
  746, 739, 734, 730, 729, 729, 729, 732, 736, 743, 751, 761, 774, 788, 804, 822,
  842, 864, 889, 916, 944, 975, 1009, 1045, 1083, 1123, 1166, 1212, 1260, 1311, 1364, 1420,
  1479, 1540, 1604, 1671, 1740, 1812, 1886, 1962, 2041, 2122, 2204, 2287, 2372, 2457, 2543, 2628,
  2713, 2796, 2878, 2956, 3032, 3104, 3170, 3232, 3287, 3336, 3376, 3410, 3434, 3450, 3454, 3442,
  3421, 3392, 3355, 3310, 3258, 3199, 3135, 3065, 2991, 2914, 2833, 2751, 2667, 2581, 2496, 2410,
  2325, 2240, 2157, 2076, 1996, 1919, 1843, 1770, 1700, 1632, 1566, 1503, 1443, 1386, 1331, 1278,
  1229, 1182, 1137, 1095, 1056, 1019, 984, 952, 921, 893, 868, 844, 822, 803, 785, 770,
  756, 745, 735, 727, 721, 717, 715, 715, 715, 717, 721, 726, 734, 743, 754, 768,
  783, 800, 819, 840, 864, 889, 917, 947, 979, 1013, 1050, 1089, 1131, 1175, 1222, 1271,
  1323, 1377, 1434, 1494, 1557, 1622, 1690, 1760, 1833, 1908, 1986, 2065, 2147, 2230, 2314, 2399,
  2485, 2571, 2657, 2741, 2825, 2906, 2984
]

private def certUpperMidResonanceBandCentralMidSteps : List Nat := [
  3059, 3129, 3195, 3255, 3308, 3354, 3393, 3423, 3445, 3458, 3456, 3441, 3418, 3386, 3345, 3298,
  3243, 3182, 3115, 3044, 2969, 2890, 2808, 2724, 2639, 2553, 2467, 2381, 2296, 2212, 2129, 2048,
  1968, 1891, 1816, 1743, 1673, 1606, 1541, 1479, 1419, 1362, 1308, 1256, 1208, 1161, 1117, 1076,
  1037, 1000, 966, 934, 904, 877, 851, 828, 806, 787, 770, 755, 742, 730, 721, 713,
  707, 704, 702, 701, 701, 703, 707, 712, 720, 729, 740, 753, 768, 785, 804, 825,
  848, 873, 901, 930, 962, 996, 1032, 1071, 1112, 1156, 1202, 1251, 1302, 1356, 1413, 1472,
  1534, 1599, 1666, 1736, 1808, 1883, 1960, 2039, 2121, 2204, 2288, 2373, 2460, 2546, 2632, 2718,
  2802, 2884, 2964, 3040, 3112, 3180, 3242, 3297, 3346, 3387, 3420, 3445, 3461, 3464, 3452, 3431,
  3401, 3363, 3317, 3264, 3204, 3139, 3068, 2994, 2915, 2834, 2750, 2665, 2579, 2492, 2406, 2320,
  2235, 2151, 2069, 1989, 1911, 1835, 1761, 1690, 1622, 1556, 1492, 1432, 1374, 1319, 1266, 1216,
  1168, 1124, 1081, 1041, 1004, 969, 936, 905, 877, 850, 826, 804, 784, 766, 749, 735,
  723, 712, 704, 697, 692, 689, 688, 688, 688, 691, 695, 701, 709, 719, 731, 745,
  760, 778, 797, 819, 842, 868, 896, 926
]

private def certUpperMidResonanceBandUpperMidSteps : List Nat := [
  958, 992, 1029, 1068, 1110, 1154, 1201, 1250, 1302, 1356, 1413, 1473, 1536, 1601, 1669, 1739,
  1812, 1887, 1965, 2045, 2127, 2210, 2295, 2381, 2467, 2554, 2641, 2727, 2811, 2894, 2973, 3050,
  3122, 3189, 3251, 3306, 3355, 3396, 3428, 3452, 3467, 3468, 3455, 3433, 3403, 3363, 3317, 3263,
  3202, 3136, 3065, 2989, 2910, 2828, 2744, 2658, 2571, 2484, 2398, 2311, 2226, 2142, 2060, 1979,
  1901, 1825, 1751, 1680, 1612, 1546, 1482, 1422, 1364, 1309, 1256, 1206, 1159, 1114, 1071, 1032,
  994, 959, 926, 895, 866, 840, 816, 793, 773, 755, 738, 724, 711, 701, 692, 685,
  679, 676, 674, 674, 675, 677, 680, 686, 694, 703, 714, 727, 742, 759, 778, 798,
  821, 846, 873, 902, 933, 967, 1003, 1041, 1081, 1124, 1170, 1218, 1269, 1322, 1378, 1436,
  1498, 1562, 1628, 1698, 1770, 1844, 1921, 2000, 2081, 2164, 2248, 2334, 2421, 2508, 2595, 2682,
  2768, 2852, 2933, 3012, 3087, 3157, 3223, 3282, 3334, 3379, 3417, 3445, 3465, 3476, 3469, 3451,
  3425, 3390, 3347, 3297, 3239, 3176, 3106, 3033, 2955, 2874, 2790, 2705, 2618, 2531, 2444, 2357,
  2271, 2186, 2102, 2020, 1940, 1863, 1788, 1715, 1645, 1577, 1512, 1450, 1390, 1333, 1279, 1227,
  1178, 1132, 1088, 1047, 1007, 971, 936
]

private def certUpperMidResonanceBandUpperSteps : List Nat := [
  904, 874, 846, 821, 797, 775, 756, 738, 722, 708, 696, 686, 677, 670, 666, 663,
  661, 661, 662, 664, 668, 674, 682, 691, 702, 716, 731, 748, 766, 787, 810, 835,
  862, 891, 922, 955, 991, 1029, 1069, 1112, 1158, 1206, 1256, 1309, 1365, 1423, 1485, 1548,
  1615, 1684, 1756, 1830, 1907, 1986, 2067, 2150, 2235, 2321, 2408, 2495, 2583, 2670, 2756, 2841,
  2924, 3003, 3079, 3151, 3217, 3278, 3331, 3378, 3417, 3447, 3468, 3480, 3476, 3460, 3435, 3401,
  3359, 3309, 3252, 3189, 3120, 3047, 2969, 2888, 2804, 2719, 2632, 2544, 2456, 2369, 2282, 2197,
  2113, 2030, 1950, 1872, 1796, 1722, 1651, 1583, 1518, 1455, 1394, 1337, 1282, 1230, 1180, 1133,
  1089, 1047, 1007, 970, 935, 902, 871, 843, 817, 792, 770, 750, 732, 715, 700, 688,
  677, 668, 660, 655, 651, 649, 648, 648, 650, 653, 658, 665, 673, 684, 696, 710,
  726, 743, 763, 785, 808, 834, 861, 891, 923, 957, 994, 1032, 1074, 1117, 1164, 1212,
  1264, 1318, 1374, 1434, 1496, 1560, 1628, 1698, 1771, 1846, 1923, 2003, 2085, 2169, 2254, 2341,
  2428, 2516, 2604, 2692, 2778, 2863, 2945, 3024, 3100, 3171, 3236, 3295, 3348, 3393, 3430, 3458,
  3477, 3487, 3478, 3460, 3432, 3396, 3352, 3300
]

private def certUpperMidResonanceBandOuterSteps : List Nat := [
  3242, 3177, 3106, 3031, 2952, 2870, 2786, 2699, 2612, 2524, 2436, 2348, 2261, 2175, 2091, 2009,
  1929, 1851, 1775, 1702, 1632, 1564, 1499, 1436, 1376, 1319, 1265, 1213, 1164, 1117, 1073, 1031,
  992, 955, 920, 888, 858, 829, 803, 779, 757, 737, 719, 703, 688, 675, 665, 655,
  648, 642, 639, 636, 636, 636, 637, 640, 645, 652, 660, 670, 682, 695, 711, 728,
  747, 768, 791, 816, 844, 873, 904, 938, 974, 1012, 1052, 1095, 1141, 1189, 1239, 1292,
  1348, 1407, 1468, 1532, 1599, 1668, 1740, 1815, 1892, 1971, 2052, 2136, 2221, 2307, 2395, 2483,
  2572, 2660, 2747, 2833, 2917, 2998, 3075, 3148, 3216, 3278, 3333, 3382, 3422, 3454, 3477, 3490,
  3488, 3473, 3449, 3416, 3375, 3325, 3269, 3206, 3137, 3063, 2985, 2904, 2820, 2733, 2646, 2558,
  2469, 2381, 2293, 2207, 2121, 2038, 1957, 1878, 1801, 1727, 1655, 1586, 1519, 1456, 1394, 1336,
  1281, 1228, 1177, 1129, 1084, 1041, 1001, 963, 927, 894, 862, 833, 806, 781, 758, 737,
  718, 700, 685, 671, 659, 649, 640, 634, 629, 625, 624, 624, 624, 626, 629, 635,
  642, 651, 661, 673, 687, 703, 721, 740, 762, 785, 810, 838, 868, 899, 933, 969,
  1008, 1048, 1092, 1137, 1186, 1237, 1290
]

private def certUpperMidResonanceBandFinalSteps : List Nat := [
  1346, 1405, 1467, 1531, 1598, 1668, 1740, 1815, 1892, 1972, 2054, 2138, 2223, 2310, 2398, 2487,
  2576, 2664, 2752, 2838, 2922, 3003, 3081, 3154, 3222, 3284, 3340, 3388, 3428, 3460, 3483, 3496,
  3494, 3478, 3453, 3420, 3378, 3328, 3271, 3207, 3138, 3063, 2985, 2903, 2818, 2732, 2644, 2555,
  2466, 2377, 2289, 2203, 2117, 2034, 1952, 1873, 1796, 1721, 1649, 1580, 1514, 1450, 1389, 1330,
  1274, 1221, 1171, 1123, 1077, 1035, 994, 956, 920, 886, 855, 826, 798, 773, 750, 729,
  709, 692, 676, 662, 650, 639, 631, 623, 618, 614, 612, 612, 612, 613, 617, 621,
  628, 636, 646, 658, 671, 686, 703, 722, 743, 765, 789, 816, 845, 875, 908, 943,
  981, 1020, 1063, 1107, 1154, 1204, 1256, 1311, 1369, 1429, 1492, 1558, 1626, 1697, 1771, 1847,
  1926, 2007, 2090, 2175, 2262, 2349, 2438, 2527, 2617, 2705, 2793, 2878, 2962, 3042, 3118, 3189,
  3255, 3315, 3368, 3412, 3449, 3477, 3496, 3504, 3493, 3474, 3445, 3407, 3361, 3307, 3247, 3180,
  3108, 3032, 2951, 2867, 2781, 2693, 2605, 2515, 2426, 2337, 2249, 2163, 2078, 1995, 1914, 1836,
  1759, 1686, 1615, 1547, 1481, 1418, 1358, 1301, 1246, 1194, 1144, 1097, 1053, 1011, 971, 934,
  899, 866, 835, 807, 780, 756, 733, 713
]
def certUpperMidResonanceBandSteps : List Nat :=
  certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps ++ certUpperMidResonanceBandCentralMidSteps ++ certUpperMidResonanceBandUpperMidSteps ++ certUpperMidResonanceBandUpperSteps ++ certUpperMidResonanceBandOuterSteps ++ certUpperMidResonanceBandFinalSteps

private theorem certUpperMidResonanceBand_entry_valid :
    checkBandChain20D cert20DGlobal 38622404 39395576 certUpperMidResonanceBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 39395576 40114066 certUpperMidResonanceBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_initial_valid :
    checkBandChain20D cert20DGlobal 40114066 40808924 certUpperMidResonanceBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 40808924 41555032 certUpperMidResonanceBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_lower_valid :
    checkBandChain20D cert20DGlobal 41555032 42337930 certUpperMidResonanceBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 42337930 43087214 certUpperMidResonanceBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_central_valid :
    checkBandChain20D cert20DGlobal 43087214 43728340 certUpperMidResonanceBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 43728340 44437232 certUpperMidResonanceBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 44437232 45209286 certUpperMidResonanceBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_upper_valid :
    checkBandChain20D cert20DGlobal 45209286 45896592 certUpperMidResonanceBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_outer_valid :
    checkBandChain20D cert20DGlobal 45896592 46516662 certUpperMidResonanceBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certUpperMidResonanceBand_final_valid :
    checkBandChain20D cert20DGlobal 46516662 47279206 certUpperMidResonanceBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certUpperMidResonanceBand_valid :
    checkBandChain20D cert20DGlobal certUpperMidResonanceBandStart certUpperMidResonanceBandEnd certUpperMidResonanceBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 38622404 46516662 47279206
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps ++ certUpperMidResonanceBandCentralMidSteps ++ certUpperMidResonanceBandUpperMidSteps ++ certUpperMidResonanceBandUpperSteps ++ certUpperMidResonanceBandOuterSteps) certUpperMidResonanceBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 38622404 45896592 46516662
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps ++ certUpperMidResonanceBandCentralMidSteps ++ certUpperMidResonanceBandUpperMidSteps ++ certUpperMidResonanceBandUpperSteps) certUpperMidResonanceBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 38622404 45209286 45896592
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps ++ certUpperMidResonanceBandCentralMidSteps ++ certUpperMidResonanceBandUpperMidSteps) certUpperMidResonanceBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 38622404 44437232 45209286
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps ++ certUpperMidResonanceBandCentralMidSteps) certUpperMidResonanceBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 38622404 43728340 44437232
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps ++ certUpperMidResonanceBandCentralSteps) certUpperMidResonanceBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 38622404 43087214 43728340
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps ++ certUpperMidResonanceBandLowerSteps ++ certUpperMidResonanceBandLowerMidSteps) certUpperMidResonanceBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 38622404 42337930 43087214
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps ++ certUpperMidResonanceBandLowerSteps) certUpperMidResonanceBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 38622404 41555032 42337930
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps ++ certUpperMidResonanceBandInitialMidSteps) certUpperMidResonanceBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 38622404 40808924 41555032
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps ++ certUpperMidResonanceBandInitialSteps) certUpperMidResonanceBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 38622404 40114066 40808924
    (certUpperMidResonanceBandEntrySteps ++ certUpperMidResonanceBandEntryMidSteps) certUpperMidResonanceBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 38622404 39395576 40114066
    (certUpperMidResonanceBandEntrySteps) certUpperMidResonanceBandEntryMidSteps
    certUpperMidResonanceBand_entry_valid certUpperMidResonanceBand_entrymid_valid) certUpperMidResonanceBand_initial_valid) certUpperMidResonanceBand_initialmid_valid) certUpperMidResonanceBand_lower_valid) certUpperMidResonanceBand_lowermid_valid) certUpperMidResonanceBand_central_valid) certUpperMidResonanceBand_centralmid_valid) certUpperMidResonanceBand_uppermid_valid) certUpperMidResonanceBand_upper_valid) certUpperMidResonanceBand_outer_valid) certUpperMidResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity20D
