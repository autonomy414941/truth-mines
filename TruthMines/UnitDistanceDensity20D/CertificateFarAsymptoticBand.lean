import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
far-asymptotic envelope region `[92343004 / 65536, 104857600 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certFarAsymptoticBandStart : Nat := 92343004

def certFarAsymptoticBandEnd : Nat := 104857600

private def certFarAsymptoticBandEntrySteps : List Nat := [
  4089, 4152, 4201, 4235, 4252, 4237, 4205, 4158, 4096, 4021, 3934, 3837, 3731, 3618, 3500, 3378,
  3253, 3127, 3001, 2876, 2753, 2633, 2516, 2402, 2293, 2188, 2088, 1993, 1903, 1818, 1738, 1663,
  1594, 1529, 1470, 1415, 1365, 1319, 1279, 1243, 1212, 1185, 1162, 1144, 1130, 1121, 1116, 1115,
  1115, 1119, 1127, 1139, 1156, 1177, 1203, 1233, 1267, 1306, 1350, 1399, 1452, 1510, 1573, 1641,
  1715, 1793, 1877, 1965, 2059, 2157, 2261, 2369, 2482, 2598, 2718, 2841, 2965, 3092, 3218, 3344,
  3467, 3587, 3703, 3811, 3912, 4002, 4082, 4148, 4201, 4238, 4259, 4250, 4222, 4177, 4118, 4045,
  3960, 3865, 3760, 3649, 3531, 3409, 3285, 3158, 3032, 2907, 2783, 2662, 2543, 2429, 2319, 2213,
  2112, 2016, 1925, 1839, 1759, 1683, 1613, 1547, 1487, 1432, 1381, 1336, 1295, 1258, 1227, 1200,
  1177, 1159, 1145, 1136, 1131, 1130, 1130, 1134, 1143, 1156, 1173, 1195, 1221, 1252, 1287, 1327,
  1372, 1421, 1476, 1535, 1599, 1669, 1743, 1823, 1908, 1998, 2093, 2193, 2298, 2408, 2522, 2639,
  2760, 2884, 3009, 3136, 3263, 3388, 3511, 3630, 3744, 3851, 3949, 4036, 4112, 4174, 4222, 4255,
  4269, 4252, 4218, 4168, 4105, 4028, 3939, 3840, 3733, 3618, 3499, 3376, 3250, 3124, 2997, 2872,
  2748, 2628, 2511, 2398, 2289, 2185, 2085
]

private def certFarAsymptoticBandEntryMidSteps : List Nat := [
  1991, 1902, 1818, 1739, 1665, 1597, 1534, 1475, 1422, 1373, 1330, 1291, 1257, 1227, 1202, 1182,
  1166, 1155, 1148, 1145, 1145, 1148, 1154, 1165, 1181, 1201, 1226, 1255, 1289, 1327, 1371, 1419,
  1472, 1530, 1593, 1661, 1735, 1813, 1897, 1986, 2080, 2180, 2284, 2393, 2506, 2623, 2744, 2867,
  2993, 3119, 3246, 3373, 3496, 3617, 3732, 3840, 3940, 4030, 4108, 4173, 4224, 4259, 4278, 4264,
  4233, 4186, 4124, 4049, 3962, 3864, 3758, 3644, 3525, 3402, 3277, 3150, 3023, 2897, 2774, 2652,
  2535, 2421, 2311, 2206, 2106, 2011, 1921, 1836, 1757, 1683, 1613, 1550, 1491, 1437, 1389, 1345,
  1306, 1271, 1242, 1217, 1196, 1181, 1170, 1163, 1161, 1161, 1164, 1171, 1182, 1199, 1220, 1245,
  1275, 1310, 1350, 1394, 1443, 1498, 1557, 1622, 1691, 1766, 1846, 1932, 2023, 2118, 2219, 2325,
  2435, 2550, 2669, 2790, 2915, 3041, 3169, 3296, 3422, 3545, 3664, 3777, 3883, 3980, 4066, 4140,
  4201, 4246, 4276, 4285, 4264, 4227, 4175, 4108, 4028, 3936, 3835, 3726, 3610, 3489, 3364, 3238,
  3111, 2984, 2858, 2735, 2615, 2499, 2386, 2278, 2175, 2076, 1983, 1895, 1813, 1735, 1663, 1596,
  1535, 1478, 1427, 1380, 1339, 1302, 1270, 1243, 1220, 1203, 1189, 1181, 1177, 1177, 1178, 1183,
  1193, 1208, 1227, 1251, 1280, 1313, 1352
]

private def certFarAsymptoticBandInitialSteps : List Nat := [
  1395, 1443, 1496, 1554, 1618, 1686, 1760, 1839, 1924, 2014, 2109, 2209, 2314, 2424, 2538, 2656,
  2778, 2902, 3028, 3156, 3283, 3410, 3534, 3654, 3768, 3876, 3975, 4063, 4139, 4202, 4250, 4282,
  4295, 4277, 4242, 4191, 4126, 4048, 3957, 3857, 3748, 3633, 3512, 3388, 3261, 3133, 3006, 2880,
  2757, 2636, 2519, 2405, 2297, 2193, 2094, 2000, 1912, 1829, 1751, 1678, 1611, 1549, 1492, 1441,
  1394, 1352, 1316, 1284, 1257, 1235, 1217, 1204, 1196, 1193, 1193, 1194, 1200, 1211, 1226, 1246,
  1271, 1301, 1336, 1375, 1420, 1469, 1524, 1583, 1648, 1719, 1794, 1875, 1961, 2053, 2150, 2252,
  2358, 2470, 2586, 2705, 2828, 2954, 3081, 3209, 3336, 3462, 3585, 3704, 3816, 3921, 4017, 4101,
  4172, 4230, 4272, 4298, 4299, 4274, 4233, 4177, 4106, 4023, 3929, 3825, 3713, 3595, 3472, 3346,
  3219, 3091, 2964, 2839, 2716, 2596, 2480, 2369, 2262, 2160, 2063, 1971, 1885, 1804, 1728, 1658,
  1593, 1534, 1480, 1430, 1386, 1347, 1313, 1284, 1259, 1240, 1225, 1215, 1210, 1209, 1209, 1214,
  1223, 1237, 1255, 1279, 1307, 1340, 1379, 1422, 1470, 1524, 1582, 1646, 1715, 1790, 1870, 1955,
  2046, 2142, 2244, 2350, 2461, 2576, 2695, 2818, 2943, 3071, 3199, 3327, 3454, 3577, 3697, 3811,
  3917, 4014, 4100, 4173, 4233, 4277, 4305, 4310
]

private def certFarAsymptoticBandInitialMidSteps : List Nat := [
  4287, 4248, 4193, 4124, 4041, 3948, 3844, 3733, 3615, 3492, 3367, 3239, 3111, 2984, 2858, 2734,
  2614, 2498, 2386, 2278, 2176, 2078, 1986, 1900, 1818, 1742, 1672, 1607, 1547, 1493, 1444, 1399,
  1360, 1326, 1297, 1273, 1254, 1240, 1230, 1225, 1225, 1226, 1231, 1241, 1255, 1275, 1300, 1329,
  1364, 1403, 1448, 1497, 1552, 1613, 1678, 1749, 1825, 1907, 1995, 2087, 2185, 2288, 2396, 2509,
  2626, 2747, 2871, 2997, 3125, 3254, 3382, 3508, 3631, 3749, 3860, 3963, 4056, 4138, 4206, 4260,
  4299, 4321, 4312, 4283, 4237, 4176, 4101, 4014, 3916, 3809, 3695, 3575, 3450, 3323, 3195, 3067,
  2940, 2814, 2692, 2573, 2458, 2348, 2242, 2142, 2047, 1957, 1873, 1794, 1720, 1652, 1590, 1533,
  1481, 1434, 1393, 1356, 1325, 1299, 1277, 1261, 1249, 1243, 1241, 1241, 1245, 1253, 1266, 1284,
  1307, 1336, 1369, 1407, 1450, 1499, 1553, 1612, 1677, 1747, 1822, 1903, 1989, 2081, 2179, 2281,
  2389, 2501, 2618, 2738, 2862, 2988, 3116, 3245, 3374, 3500, 3624, 3743, 3855, 3960, 4055, 4138,
  4208, 4264, 4304, 4328, 4324, 4296, 4252, 4192, 4119, 4032, 3935, 3829, 3714, 3594, 3470, 3343,
  3214, 3086, 2958, 2833, 2710, 2590, 2475, 2364, 2258, 2157, 2062, 1972, 1887, 1808, 1734, 1666,
  1603, 1546, 1494, 1447, 1406, 1370, 1339
]

private def certFarAsymptoticBandLowerSteps : List Nat := [
  1313, 1292, 1276, 1265, 1259, 1258, 1258, 1262, 1271, 1285, 1305, 1329, 1358, 1392, 1432, 1477,
  1527, 1582, 1643, 1709, 1781, 1858, 1941, 2030, 2123, 2223, 2327, 2436, 2550, 2669, 2791, 2916,
  3043, 3172, 3301, 3429, 3555, 3678, 3795, 3905, 4006, 4097, 4176, 4241, 4291, 4325, 4341, 4324,
  4289, 4239, 4173, 4094, 4003, 3902, 3792, 3675, 3553, 3427, 3298, 3170, 3041, 2914, 2789, 2667,
  2549, 2436, 2327, 2223, 2124, 2031, 1943, 1860, 1784, 1713, 1647, 1587, 1533, 1483, 1439, 1401,
  1367, 1339, 1316, 1298, 1285, 1277, 1274, 1274, 1277, 1284, 1297, 1314, 1337, 1365, 1398, 1436,
  1480, 1528, 1583, 1642, 1708, 1778, 1855, 1937, 2024, 2117, 2216, 2319, 2428, 2542, 2660, 2781,
  2906, 3034, 3163, 3292, 3421, 3548, 3671, 3789, 3900, 4003, 4095, 4176, 4243, 4295, 4331, 4350,
  4336, 4303, 4254, 4190, 4112, 4022, 3922, 3812, 3695, 3573, 3447, 3319, 3190, 3061, 2933, 2808,
  2686, 2567, 2453, 2344, 2239, 2140, 2046, 1958, 1875, 1798, 1727, 1661, 1601, 1546, 1497, 1453,
  1415, 1381, 1353, 1330, 1313, 1300, 1293, 1291, 1291, 1294, 1302, 1316, 1334, 1358, 1387, 1421,
  1461, 1506, 1556, 1612, 1673, 1740, 1812, 1890, 1974, 2064, 2159, 2259, 2365, 2475, 2591, 2710,
  2833, 2959, 3088, 3217, 3347, 3475, 3601, 3723
]

private def certFarAsymptoticBandLowerMidSteps : List Nat := [
  3839, 3948, 4047, 4136, 4211, 4273, 4320, 4350, 4357, 4335, 4296, 4241, 4171, 4088, 3993, 3889,
  3776, 3656, 3532, 3405, 3276, 3146, 3018, 2891, 2766, 2645, 2528, 2416, 2308, 2206, 2109, 2017,
  1931, 1851, 1777, 1708, 1645, 1587, 1535, 1489, 1447, 1412, 1381, 1356, 1336, 1322, 1312, 1308,
  1308, 1309, 1316, 1327, 1344, 1366, 1394, 1426, 1464, 1508, 1557, 1611, 1671, 1737, 1808, 1885,
  1968, 2056, 2150, 2250, 2355, 2465, 2579, 2698, 2821, 2947, 3075, 3205, 3335, 3464, 3591, 3714,
  3831, 3941, 4042, 4133, 4211, 4275, 4324, 4356, 4368, 4348, 4311, 4258, 4190, 4108, 4015, 3911,
  3799, 3680, 3556, 3428, 3299, 3169, 3040, 2913, 2788, 2666, 2549, 2436, 2327, 2224, 2127, 2035,
  1948, 1868, 1793, 1724, 1660, 1602, 1550, 1504, 1462, 1427, 1396, 1371, 1352, 1338, 1328, 1325,
  1325, 1327, 1334, 1346, 1364, 1387, 1415, 1449, 1488, 1533, 1583, 1639, 1700, 1768, 1841, 1919,
  2004, 2094, 2190, 2291, 2398, 2509, 2626, 2746, 2870, 2997, 3126, 3257, 3387, 3515, 3641, 3763,
  3878, 3986, 4084, 4170, 4244, 4303, 4346, 4373, 4373, 4346, 4303, 4245, 4171, 4085, 3987, 3880,
  3765, 3644, 3518, 3389, 3259, 3129, 3001, 2874, 2750, 2629, 2513, 2402, 2296, 2195, 2099, 2009,
  1925, 1847, 1774, 1708, 1647, 1591, 1542
]

private def certFarAsymptoticBandCentralSteps : List Nat := [
  1498, 1459, 1426, 1399, 1377, 1360, 1349, 1343, 1342, 1342, 1347, 1358, 1373, 1395, 1421, 1453,
  1491, 1534, 1582, 1637, 1697, 1763, 1834, 1912, 1995, 2084, 2179, 2279, 2384, 2495, 2611, 2731,
  2854, 2981, 3110, 3241, 3371, 3500, 3627, 3750, 3867, 3976, 4076, 4165, 4241, 4303, 4350, 4379,
  4385, 4361, 4321, 4265, 4193, 4109, 4012, 3906, 3792, 3671, 3546, 3417, 3287, 3157, 3027, 2900,
  2775, 2654, 2537, 2425, 2318, 2216, 2120, 2030, 1945, 1866, 1793, 1726, 1664, 1609, 1559, 1514,
  1476, 1443, 1415, 1393, 1376, 1365, 1360, 1360, 1360, 1365, 1376, 1392, 1414, 1442, 1475, 1513,
  1557, 1607, 1663, 1724, 1791, 1864, 1943, 2027, 2118, 2214, 2316, 2423, 2536, 2653, 2774, 2899,
  3026, 3156, 3287, 3418, 3547, 3673, 3794, 3910, 4017, 4114, 4199, 4271, 4329, 4370, 4394, 4389,
  4360, 4314, 4253, 4177, 4088, 3988, 3879, 3762, 3640, 3513, 3383, 3252, 3122, 2993, 2866, 2742,
  2623, 2507, 2396, 2291, 2191, 2097, 2008, 1926, 1849, 1778, 1713, 1654, 1601, 1554, 1512, 1476,
  1445, 1420, 1401, 1387, 1379, 1376, 1376, 1379, 1388, 1402, 1422, 1447, 1478, 1514, 1556, 1604,
  1658, 1717, 1783, 1854, 1931, 2014, 2103, 2198, 2299, 2404, 2516, 2632, 2752, 2876, 3004, 3133,
  3264, 3395, 3525, 3653, 3776, 3893, 4002
]

private def certFarAsymptoticBandCentralMidSteps : List Nat := [
  4102, 4190, 4266, 4327, 4372, 4400, 4403, 4378, 4335, 4277, 4204, 4117, 4019, 3912, 3796, 3674,
  3547, 3418, 3287, 3156, 3026, 2899, 2774, 2653, 2537, 2425, 2319, 2218, 2123, 2033, 1949, 1872,
  1800, 1734, 1675, 1621, 1573, 1530, 1494, 1463, 1438, 1418, 1405, 1396, 1394, 1394, 1397, 1406,
  1420, 1440, 1466, 1497, 1534, 1577, 1626, 1680, 1741, 1807, 1880, 1958, 2042, 2132, 2228, 2330,
  2437, 2550, 2667, 2788, 2914, 3042, 3172, 3304, 3435, 3565, 3691, 3813, 3929, 4037, 4134, 4220,
  4292, 4349, 4391, 4414, 4408, 4378, 4331, 4269, 4192, 4102, 4001, 3891, 3773, 3649, 3521, 3391,
  3260, 3129, 2999, 2872, 2749, 2629, 2513, 2403, 2298, 2199, 2105, 2017, 1936, 1860, 1790, 1727,
  1669, 1617, 1571, 1531, 1497, 1468, 1446, 1429, 1417, 1412, 1412, 1412, 1418, 1430, 1447, 1470,
  1499, 1534, 1574, 1621, 1673, 1731, 1795, 1866, 1942, 2024, 2112, 2207, 2307, 2412, 2523, 2639,
  2759, 2884, 3011, 3141, 3273, 3405, 3535, 3663, 3787, 3905, 4016, 4117, 4206, 4283, 4345, 4390,
  4419, 4423, 4398, 4356, 4297, 4224, 4137, 4039, 3930, 3814, 3691, 3564, 3434, 3303, 3171, 3041,
  2913, 2788, 2667, 2551, 2439, 2332, 2232, 2137, 2047, 1964, 1887, 1816, 1752, 1693, 1640, 1593,
  1552, 1517, 1488, 1465, 1447, 1435, 1429, 1429
]

private def certFarAsymptoticBandUpperMidSteps : List Nat := [
  1430, 1435, 1447, 1464, 1487, 1516, 1551, 1592, 1639, 1691, 1750, 1815, 1886, 1963, 2046, 2135,
  2230, 2331, 2437, 2549, 2666, 2787, 2912, 3040, 3171, 3303, 3435, 3565, 3693, 3817, 3934, 4043,
  4142, 4230, 4304, 4364, 4407, 4432, 4430, 4401, 4356, 4294, 4218, 4129, 4028, 3918, 3800, 3676,
  3547, 3417, 3285, 3154, 3023, 2896, 2771, 2651, 2535, 2425, 2319, 2220, 2126, 2038, 1957, 1881,
  1812, 1749, 1691, 1640, 1595, 1556, 1523, 1496, 1475, 1459, 1450, 1446, 1446, 1449, 1457, 1471,
  1491, 1517, 1549, 1587, 1631, 1680, 1736, 1798, 1866, 1941, 2021, 2108, 2200, 2299, 2403, 2513,
  2628, 2748, 2872, 2999, 3129, 3261, 3393, 3525, 3654, 3780, 3900, 4013, 4116, 4209, 4288, 4353,
  4403, 4435, 4445, 4423, 4384, 4328, 4257, 4172, 4074, 3967, 3851, 3729, 3601, 3471, 3339, 3207,
  3076, 2948, 2822, 2700, 2582, 2470, 2363, 2261, 2166, 2076, 1992, 1915, 1844, 1779, 1720, 1668,
  1621, 1581, 1546, 1518, 1496, 1479, 1469, 1464, 1464, 1466, 1473, 1487, 1506, 1532, 1564, 1601,
  1645, 1694, 1750, 1812, 1880, 1955, 2035, 2122, 2215, 2314, 2419, 2529, 2644, 2765, 2889, 3017,
  3147, 3279, 3412, 3544, 3673, 3799, 3919, 4031, 4134, 4226, 4304, 4368, 4416, 4447, 4454, 4430,
  4389, 4332, 4259, 4172, 4073, 3965, 3848
]

private def certFarAsymptoticBandUpperSteps : List Nat := [
  3724, 3597, 3466, 3333, 3201, 3070, 2941, 2816, 2694, 2577, 2465, 2359, 2258, 2163, 2074, 1992,
  1915, 1845, 1782, 1724, 1673, 1628, 1588, 1555, 1529, 1508, 1493, 1484, 1482, 1482, 1485, 1495,
  1511, 1532, 1560, 1594, 1634, 1680, 1732, 1791, 1856, 1927, 2004, 2088, 2178, 2274, 2376, 2483,
  2596, 2714, 2837, 2963, 3093, 3225, 3357, 3490, 3621, 3749, 3872, 3989, 4096, 4194, 4279, 4350,
  4406, 4445, 4467, 4454, 4420, 4370, 4303, 4223, 4129, 4024, 3910, 3789, 3663, 3533, 3401, 3268,
  3136, 3006, 2879, 2755, 2636, 2522, 2413, 2310, 2212, 2121, 2036, 1957, 1884, 1818, 1759, 1705,
  1658, 1617, 1582, 1553, 1531, 1514, 1504, 1500, 1500, 1502, 1510, 1525, 1545, 1572, 1605, 1644,
  1689, 1741, 1799, 1863, 1933, 2010, 2093, 2183, 2279, 2380, 2488, 2601, 2719, 2841, 2968, 3097,
  3229, 3362, 3495, 3627, 3755, 3879, 3995, 4104, 4202, 4288, 4359, 4416, 4455, 4477, 4464, 4431,
  4380, 4314, 4233, 4139, 4034, 3920, 3798, 3672, 3541, 3409, 3276, 3144, 3014, 2886, 2762, 2643,
  2529, 2420, 2317, 2219, 2128, 2044, 1965, 1893, 1827, 1768, 1715, 1669, 1628, 1594, 1566, 1545,
  1530, 1520, 1518, 1518, 1521, 1531, 1547, 1569, 1597, 1632, 1673, 1720, 1774, 1834, 1900, 1973,
  2052, 2138, 2229, 2327, 2431, 2541, 2656, 2776
]

private def certFarAsymptoticBandOuterSteps : List Nat := [
  2901, 3029, 3160, 3293, 3426, 3559, 3690, 3816, 3938, 4052, 4156, 4250, 4330, 4395, 4445, 4477,
  4485, 4462, 4421, 4363, 4290, 4203, 4104, 3994, 3877, 3752, 3623, 3492, 3359, 3226, 3094, 2964,
  2838, 2717, 2599, 2487, 2381, 2281, 2186, 2098, 2016, 1941, 1872, 1810, 1754, 1705, 1662, 1625,
  1594, 1570, 1552, 1541, 1536, 1536, 1537, 1545, 1559, 1579, 1605, 1638, 1678, 1723, 1775, 1834,
  1899, 1970, 2048, 2132, 2223, 2320, 2423, 2532, 2646, 2766, 2889, 3017, 3148, 3281, 3415, 3548,
  3679, 3807, 3930, 4045, 4151, 4247, 4329, 4397, 4449, 4484, 4497, 4477, 4438, 4382, 4310, 4225,
  4127, 4018, 3901, 3777, 3648, 3517, 3383, 3250, 3118, 2988, 2861, 2739, 2621, 2508, 2401, 2300,
  2205, 2116, 2034, 1959, 1890, 1827, 1771, 1721, 1678, 1641, 1611, 1587, 1570, 1558, 1554, 1554,
  1556, 1564, 1578, 1599, 1627, 1661, 1701, 1748, 1801, 1861, 1927, 2000, 2079, 2165, 2257, 2356,
  2461, 2571, 2687, 2808, 2933, 3062, 3194, 3327, 3461, 3594, 3725, 3852, 3973, 4086, 4190, 4282,
  4361, 4424, 4471, 4501, 4503, 4477, 4433, 4372, 4296, 4206, 4104, 3993, 3873, 3747, 3617, 3484,
  3350, 3217, 3085, 2956, 2830, 2709, 2593, 2482, 2377, 2278, 2185, 2099, 2019, 1946, 1879, 1819,
  1765, 1718, 1678, 1644, 1617, 1596, 1581
]

private def certFarAsymptoticBandFinalSteps : List Nat := [
  1573, 1572, 1572, 1577, 1589, 1607, 1632, 1663, 1700, 1744, 1795, 1853, 1917, 1987, 2064, 2148,
  2238, 2335, 2437, 2546, 2660, 2780, 2904, 3032, 3163, 3297, 3431, 3565, 3697, 3825, 3949, 4065,
  4172, 4267, 4350, 4418, 4470, 4505, 4518, 4497, 4457, 4400, 4328, 4241, 4142, 4033, 3915, 3790,
  3660, 3528, 3394, 3260, 3127, 2997, 2871, 2748, 2630, 2518, 2411, 2311, 2217, 2129, 2048, 1973,
  1905, 1844, 1789, 1741, 1700, 1665, 1637, 1615, 1600, 1592, 1590, 1590, 1595, 1606, 1624, 1649,
  1680, 1718, 1762, 1813, 1871, 1935, 2006, 2083, 2168, 2259, 2356, 2459, 2569, 2684, 2804, 2929,
  3058, 3189, 3323, 3458, 3592, 3724, 3852, 3975, 4090, 4196, 4290, 4371, 4437, 4487, 4519, 4526,
  4502, 4460, 4401, 4326, 4237, 4136, 4024, 3905, 3779, 3648, 3515, 3381, 3247, 3114, 2984, 2858,
  2736, 2619, 2508, 2403, 2303, 2210, 2124, 2044, 1971, 1904, 1845, 1792, 1746, 1706, 1673, 1647,
  1628, 1615, 1609, 1609, 1609, 1617, 1630, 1651, 1678, 1712, 1753, 1800, 1854, 1915, 1983, 2057,
  2138, 2226, 2320, 2420, 2527, 2640, 2758, 2881, 3008, 3139, 3272, 3407, 3541, 3675, 3805, 3931,
  4050, 4160, 4260, 4348, 4421, 4478, 4518, 4539, 4525, 4491, 4438, 4370, 4286, 4190, 4082, 3965,
  3841, 3712, 3580, 3445, 3311, 3178, 3046, 1984
]
def certFarAsymptoticBandSteps : List Nat :=
  certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandCentralMidSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps ++ certFarAsymptoticBandOuterSteps ++ certFarAsymptoticBandFinalSteps

private theorem certFarAsymptoticBand_entry_valid :
    checkBandChain20D cert20DGlobal 92343004 93352994 certFarAsymptoticBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 93352994 94257722 certFarAsymptoticBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_initial_valid :
    checkBandChain20D cert20DGlobal 94257722 95270582 certFarAsymptoticBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 95270582 96278000 certFarAsymptoticBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lower_valid :
    checkBandChain20D cert20DGlobal 96278000 97253826 certFarAsymptoticBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 97253826 98327242 certFarAsymptoticBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_central_valid :
    checkBandChain20D cert20DGlobal 98327242 99328708 certFarAsymptoticBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 99328708 100411346 certFarAsymptoticBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 100411346 101513542 certFarAsymptoticBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_upper_valid :
    checkBandChain20D cert20DGlobal 101513542 102550702 certFarAsymptoticBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_outer_valid :
    checkBandChain20D cert20DGlobal 102550702 103698518 certFarAsymptoticBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_final_valid :
    checkBandChain20D cert20DGlobal 103698518 104857600 certFarAsymptoticBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certFarAsymptoticBand_valid :
    checkBandChain20D cert20DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 92343004 103698518 104857600
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandCentralMidSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps ++ certFarAsymptoticBandOuterSteps) certFarAsymptoticBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 92343004 102550702 103698518
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandCentralMidSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps) certFarAsymptoticBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 92343004 101513542 102550702
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandCentralMidSteps ++ certFarAsymptoticBandUpperMidSteps) certFarAsymptoticBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 92343004 100411346 101513542
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandCentralMidSteps) certFarAsymptoticBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 92343004 99328708 100411346
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps) certFarAsymptoticBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 92343004 98327242 99328708
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps) certFarAsymptoticBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 92343004 97253826 98327242
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps ++ certFarAsymptoticBandLowerSteps) certFarAsymptoticBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 92343004 96278000 97253826
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandInitialMidSteps) certFarAsymptoticBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 92343004 95270582 96278000
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps ++ certFarAsymptoticBandInitialSteps) certFarAsymptoticBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 92343004 94257722 95270582
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandEntryMidSteps) certFarAsymptoticBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 92343004 93352994 94257722
    (certFarAsymptoticBandEntrySteps) certFarAsymptoticBandEntryMidSteps
    certFarAsymptoticBand_entry_valid certFarAsymptoticBand_entrymid_valid) certFarAsymptoticBand_initial_valid) certFarAsymptoticBand_initialmid_valid) certFarAsymptoticBand_lower_valid) certFarAsymptoticBand_lowermid_valid) certFarAsymptoticBand_central_valid) certFarAsymptoticBand_centralmid_valid) certFarAsymptoticBand_uppermid_valid) certFarAsymptoticBand_upper_valid) certFarAsymptoticBand_outer_valid) certFarAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity20D
