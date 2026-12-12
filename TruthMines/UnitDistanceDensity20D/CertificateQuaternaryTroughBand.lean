import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateQuaternaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
quaternary spectral trough `[9624598 / 65536, 15166746 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certQuaternaryTroughBandStart : Nat := 9624598

def certQuaternaryTroughBandEnd : Nat := 15166746

private def certQuaternaryTroughBandEntrySteps : List Nat := [
  2211, 2197, 2180, 2161, 2140, 2118, 2093, 2067, 2040, 2011, 1981, 1950, 1918, 1886, 1852, 1818,
  1783, 1748, 1713, 1678, 1642, 1607, 1571, 1536, 1501, 1467, 1433, 1399, 1365, 1333, 1300, 1269,
  1238, 1208, 1178, 1149, 1121, 1094, 1067, 1041, 1016, 992, 968, 945, 923, 902, 882, 862,
  843, 825, 808, 791, 776, 761, 746, 733, 720, 708, 696, 686, 676, 667, 658, 650,
  643, 636, 631, 625, 621, 617, 614, 612, 610, 609, 608, 608, 609, 610, 611, 613,
  616, 620, 624, 629, 635, 641, 648, 656, 664, 673, 683, 694, 705, 717, 730, 743,
  757, 772, 788, 804, 822, 840, 859, 878, 899, 920, 942, 965, 988, 1013, 1038, 1064,
  1091, 1118, 1147, 1176, 1206, 1236, 1268, 1300, 1332, 1366, 1399, 1434, 1469, 1504, 1540, 1576,
  1612, 1648, 1685, 1721, 1757, 1793, 1829, 1864, 1899, 1933, 1966, 1999, 2030, 2060, 2088, 2116,
  2141, 2165, 2187, 2207, 2225, 2241, 2254, 2265, 2274, 2280, 2283, 2282, 2278, 2271, 2262, 2250,
  2236, 2220, 2202, 2181, 2159, 2135, 2108, 2081, 2052, 2021, 1990, 1957, 1924, 1889, 1854, 1818,
  1783, 1746, 1710, 1673, 1636, 1600, 1563, 1527, 1491, 1456, 1421, 1386, 1352, 1319, 1286, 1254,
  1223, 1192, 1162, 1133, 1104, 1077, 1050
]

private def certQuaternaryTroughBandEntryMidSteps : List Nat := [
  1024, 998, 974, 950, 928, 906, 884, 864, 844, 826, 808, 790, 774, 758, 743, 729,
  716, 703, 691, 680, 669, 660, 651, 642, 635, 628, 621, 616, 611, 607, 603, 600,
  598, 597, 596, 596, 596, 596, 598, 600, 602, 606, 609, 614, 619, 625, 632, 640,
  648, 657, 666, 676, 687, 699, 712, 725, 739, 754, 769, 785, 802, 820, 839, 858,
  879, 900, 922, 945, 968, 993, 1018, 1044, 1071, 1099, 1127, 1157, 1187, 1218, 1249, 1282,
  1315, 1348, 1383, 1418, 1453, 1489, 1526, 1563, 1600, 1637, 1675, 1712, 1750, 1787, 1824, 1861,
  1897, 1933, 1967, 2001, 2034, 2066, 2096, 2125, 2152, 2178, 2202, 2223, 2243, 2260, 2275, 2288,
  2298, 2305, 2310, 2311, 2308, 2302, 2294, 2283, 2269, 2253, 2235, 2215, 2192, 2168, 2141, 2113,
  2084, 2053, 2020, 1987, 1953, 1917, 1881, 1845, 1808, 1770, 1733, 1695, 1657, 1619, 1582, 1544,
  1507, 1471, 1435, 1399, 1364, 1329, 1296, 1262, 1230, 1198, 1167, 1137, 1108, 1079, 1052, 1025,
  999, 973, 949, 925, 903, 881, 860, 839, 820, 801, 783, 766, 750, 735, 720, 706,
  693, 680, 668, 657, 647, 638, 629, 621, 613, 606, 600, 595, 590, 586, 583, 580,
  578, 577, 576, 576, 577, 577, 579
]

private def certQuaternaryTroughBandInitialSteps : List Nat := [
  581, 584, 587, 591, 596, 601, 608, 614, 622, 630, 639, 649, 659, 671, 682, 695,
  709, 723, 738, 753, 770, 787, 805, 824, 844, 865, 886, 908, 931, 955, 980, 1006,
  1032, 1059, 1088, 1117, 1147, 1177, 1209, 1241, 1274, 1308, 1342, 1377, 1413, 1449, 1486, 1524,
  1561, 1599, 1638, 1676, 1715, 1754, 1792, 1830, 1868, 1905, 1942, 1978, 2013, 2047, 2080, 2112,
  2142, 2170, 2197, 2222, 2244, 2265, 2283, 2299, 2312, 2322, 2330, 2335, 2337, 2333, 2327, 2319,
  2308, 2294, 2277, 2259, 2237, 2214, 2189, 2162, 2133, 2102, 2070, 2037, 2002, 1967, 1930, 1893,
  1855, 1817, 1779, 1740, 1701, 1662, 1623, 1585, 1546, 1508, 1471, 1434, 1397, 1361, 1326, 1291,
  1257, 1224, 1192, 1160, 1129, 1099, 1070, 1042, 1014, 988, 962, 937, 913, 890, 868, 846,
  825, 805, 786, 768, 751, 734, 718, 703, 689, 675, 662, 650, 639, 628, 618, 609,
  600, 592, 585, 579, 573, 568, 564, 560, 557, 554, 552, 551, 551, 551, 551, 552,
  554, 556, 559, 562, 567, 572, 577, 583, 590, 598, 606, 615, 625, 635, 647, 659,
  671, 685, 699, 714, 729, 746, 763, 781, 800, 820, 841, 862, 884, 907, 931, 956,
  982, 1009, 1036, 1064, 1094, 1124, 1155, 1186
]

private def certQuaternaryTroughBandInitialMidSteps : List Nat := [
  1219, 1252, 1286, 1321, 1357, 1393, 1430, 1467, 1505, 1544, 1583, 1622, 1661, 1701, 1741, 1780,
  1820, 1859, 1898, 1936, 1973, 2010, 2045, 2080, 2113, 2145, 2175, 2203, 2230, 2254, 2276, 2296,
  2314, 2328, 2340, 2350, 2356, 2360, 2358, 2353, 2345, 2335, 2322, 2306, 2287, 2266, 2243, 2218,
  2191, 2161, 2131, 2098, 2064, 2029, 1993, 1956, 1918, 1879, 1840, 1800, 1761, 1721, 1681, 1641,
  1601, 1562, 1522, 1484, 1446, 1408, 1371, 1335, 1299, 1264, 1230, 1196, 1164, 1132, 1101, 1071,
  1042, 1013, 986, 959, 934, 909, 885, 861, 839, 818, 797, 777, 758, 740, 722, 706,
  690, 675, 660, 647, 634, 622, 611, 600, 590, 581, 572, 564, 557, 550, 544, 539,
  534, 531, 527, 524, 522, 521, 520, 520, 520, 521, 522, 524, 526, 529, 533, 538,
  543, 549, 555, 562, 570, 578, 587, 597, 608, 619, 631, 643, 657, 671, 686, 702,
  718, 735, 753, 772, 792, 813, 834, 856, 879, 903, 928, 954, 980, 1008, 1036, 1065,
  1096, 1127, 1158, 1191, 1225, 1259, 1294, 1330, 1367, 1404, 1442, 1481, 1520, 1559, 1599, 1640,
  1680, 1721, 1761, 1802, 1842, 1882, 1922, 1961, 1999, 2036, 2072, 2107, 2141, 2173, 2203, 2232,
  2258, 2282, 2304, 2323, 2340, 2354, 2366
]

private def certQuaternaryTroughBandLowerSteps : List Nat := [
  2374, 2380, 2381, 2377, 2371, 2361, 2349, 2334, 2317, 2297, 2274, 2249, 2222, 2193, 2162, 2129,
  2095, 2060, 2023, 1985, 1946, 1907, 1867, 1827, 1786, 1745, 1704, 1663, 1623, 1582, 1542, 1502,
  1463, 1424, 1386, 1348, 1311, 1275, 1240, 1206, 1172, 1139, 1107, 1076, 1045, 1016, 988, 960,
  933, 907, 882, 858, 835, 812, 791, 770, 750, 731, 713, 695, 678, 663, 647, 633,
  619, 606, 594, 582, 571, 561, 551, 542, 534, 527, 520, 513, 508, 503, 498, 494,
  491, 489, 487, 485, 485, 485, 485, 485, 486, 488, 490, 493, 497, 501, 506, 512,
  518, 525, 532, 540, 549, 558, 568, 579, 590, 602, 615, 629, 643, 658, 674, 691,
  708, 726, 745, 765, 786, 807, 829, 853, 877, 902, 927, 954, 982, 1010, 1040, 1070,
  1101, 1133, 1166, 1200, 1235, 1270, 1306, 1343, 1381, 1420, 1459, 1498, 1539, 1579, 1620, 1662,
  1703, 1745, 1786, 1828, 1869, 1910, 1950, 1990, 2028, 2066, 2103, 2138, 2172, 2204, 2234, 2262,
  2288, 2311, 2333, 2351, 2367, 2380, 2390, 2397, 2401, 2399, 2393, 2385, 2374, 2360, 2343, 2323,
  2301, 2276, 2249, 2220, 2189, 2156, 2122, 2086, 2049, 2010, 1971, 1931, 1890, 1849, 1807, 1766,
  1724, 1682, 1640, 1598, 1557, 1516, 1476, 1436
]

private def certQuaternaryTroughBandLowerMidSteps : List Nat := [
  1397, 1358, 1320, 1283, 1247, 1211, 1177, 1143, 1110, 1078, 1046, 1016, 987, 958, 930, 904,
  878, 853, 829, 805, 783, 761, 740, 721, 701, 683, 665, 649, 633, 617, 603, 589,
  575, 563, 551, 540, 529, 520, 510, 502, 494, 487, 480, 474, 468, 463, 459, 455,
  452, 450, 448, 446, 445, 445, 445, 446, 446, 448, 450, 453, 456, 460, 464, 469,
  475, 481, 488, 495, 503, 512, 521, 531, 542, 553, 565, 578, 591, 605, 620, 635,
  651, 669, 686, 705, 724, 744, 765, 787, 810, 833, 858, 883, 909, 936, 964, 993,
  1023, 1054, 1086, 1118, 1152, 1186, 1221, 1257, 1294, 1332, 1370, 1409, 1449, 1489, 1530, 1572,
  1614, 1656, 1698, 1741, 1783, 1826, 1868, 1910, 1951, 1992, 2032, 2071, 2108, 2145, 2179, 2213,
  2244, 2273, 2300, 2325, 2347, 2366, 2383, 2396, 2407, 2415, 2419, 2418, 2413, 2405, 2393, 2379,
  2362, 2342, 2319, 2294, 2267, 2237, 2206, 2172, 2137, 2100, 2062, 2023, 1983, 1941, 1900, 1858,
  1815, 1772, 1729, 1687, 1644, 1601, 1559, 1518, 1476, 1436, 1395, 1356, 1317, 1280, 1242, 1206,
  1171, 1136, 1102, 1070, 1038, 1007, 977, 948, 919, 892, 865, 840, 815, 791, 768, 746,
  725, 704, 684, 665, 647, 630, 613
]

private def certQuaternaryTroughBandCentralSteps : List Nat := [
  597, 582, 567, 553, 540, 528, 516, 505, 494, 484, 475, 466, 458, 450, 443, 437,
  431, 426, 421, 417, 413, 410, 407, 405, 404, 403, 402, 403, 403, 403, 405, 406,
  408, 411, 415, 418, 423, 428, 433, 439, 446, 453, 461, 469, 478, 488, 498, 509,
  520, 533, 545, 559, 573, 588, 603, 620, 637, 654, 673, 692, 713, 734, 755, 778,
  801, 826, 851, 877, 904, 932, 961, 990, 1021, 1053, 1085, 1119, 1153, 1188, 1224, 1261,
  1299, 1338, 1377, 1417, 1458, 1499, 1541, 1584, 1627, 1670, 1713, 1757, 1800, 1844, 1887, 1929,
  1971, 2013, 2053, 2093, 2131, 2168, 2203, 2236, 2268, 2297, 2324, 2348, 2370, 2389, 2405, 2418,
  2428, 2435, 2437, 2434, 2428, 2419, 2406, 2390, 2372, 2350, 2326, 2299, 2270, 2239, 2206, 2171,
  2134, 2096, 2056, 2016, 1974, 1932, 1889, 1846, 1803, 1759, 1715, 1671, 1628, 1585, 1542, 1499,
  1458, 1416, 1376, 1336, 1297, 1258, 1221, 1184, 1149, 1114, 1080, 1047, 1015, 984, 953, 924,
  895, 868, 841, 815, 791, 767, 743, 721, 700, 679, 659, 640, 621, 603, 587, 570,
  555, 540, 526, 512, 499, 487, 476, 464, 454, 444, 435, 426, 418, 410, 403, 397,
  391, 385, 380, 376, 372, 368, 365
]

private def certQuaternaryTroughBandCentralMidSteps : List Nat := [
  363, 361, 359, 358, 357, 357, 357, 358, 359, 360, 362, 364, 367, 370, 374, 378,
  383, 388, 394, 401, 407, 415, 423, 431, 440, 450, 460, 471, 482, 494, 507, 520,
  534, 549, 564, 580, 597, 614, 632, 651, 671, 692, 713, 735, 758, 782, 807, 832,
  858, 886, 914, 943, 973, 1004, 1036, 1069, 1103, 1138, 1173, 1210, 1248, 1286, 1325, 1365,
  1406, 1447, 1489, 1532, 1575, 1619, 1663, 1707, 1751, 1796, 1840, 1884, 1928, 1971, 2013, 2055,
  2095, 2135, 2173, 2209, 2243, 2276, 2306, 2334, 2360, 2383, 2402, 2419, 2433, 2444, 2451, 2455,
  2453, 2447, 2437, 2425, 2409, 2390, 2369, 2344, 2318, 2288, 2256, 2223, 2187, 2150, 2111, 2071,
  2029, 1987, 1944, 1900, 1856, 1811, 1767, 1722, 1678, 1633, 1589, 1545, 1502, 1460, 1417, 1376,
  1336, 1296, 1257, 1218, 1181, 1145, 1109, 1075, 1041, 1008, 976, 945, 916, 887, 858, 831,
  805, 779, 755, 731, 708, 686, 665, 644, 624, 605, 587, 570, 553, 537, 521, 506,
  492, 479, 466, 454, 442, 431, 420, 410, 400, 392, 383, 375, 368, 360, 354, 348,
  342, 337, 333, 328, 325, 321, 318, 316, 314, 313, 312, 311, 311, 311, 311, 311,
  312, 314, 316, 318, 321, 324, 328, 332
]

private def certQuaternaryTroughBandUpperMidSteps : List Nat := [
  336, 341, 346, 352, 359, 366, 373, 381, 389, 398, 407, 417, 428, 439, 450, 463,
  475, 489, 503, 517, 533, 549, 566, 583, 601, 620, 640, 660, 681, 703, 726, 750,
  774, 799, 826, 853, 881, 910, 940, 971, 1002, 1035, 1069, 1104, 1139, 1176, 1213, 1251,
  1291, 1331, 1371, 1413, 1455, 1498, 1542, 1586, 1631, 1676, 1721, 1766, 1811, 1856, 1901, 1946,
  1990, 2033, 2075, 2116, 2156, 2194, 2231, 2266, 2298, 2329, 2357, 2382, 2405, 2424, 2441, 2454,
  2464, 2471, 2473, 2469, 2462, 2451, 2437, 2420, 2400, 2377, 2351, 2323, 2292, 2259, 2224, 2187,
  2148, 2108, 2066, 2024, 1980, 1936, 1891, 1846, 1801, 1755, 1710, 1664, 1619, 1574, 1530, 1486,
  1443, 1401, 1359, 1318, 1278, 1238, 1200, 1162, 1125, 1090, 1055, 1021, 988, 956, 925, 895,
  866, 838, 810, 784, 758, 734, 710, 687, 664, 643, 622, 602, 583, 565, 547, 530,
  514, 498, 483, 468, 454, 441, 428, 416, 405, 394, 383, 373, 364, 355, 346, 338,
  330, 323, 316, 310, 304, 299, 294, 289, 285, 281, 278, 275, 272, 270, 268, 266,
  265, 264, 263, 263, 263, 264, 264, 265, 267, 268, 271, 273, 276, 279, 283, 287,
  291, 296, 301, 307, 313, 320, 327
]

private def certQuaternaryTroughBandUpperSteps : List Nat := [
  334, 342, 350, 359, 368, 378, 388, 399, 411, 422, 435, 448, 461, 475, 490, 506,
  522, 539, 556, 574, 593, 613, 633, 654, 676, 699, 723, 747, 772, 798, 825, 853,
  882, 912, 943, 975, 1007, 1041, 1076, 1111, 1148, 1185, 1223, 1263, 1303, 1344, 1386, 1428,
  1472, 1516, 1560, 1605, 1651, 1697, 1743, 1789, 1835, 1881, 1927, 1972, 2016, 2060, 2103, 2144,
  2184, 2223, 2259, 2294, 2326, 2357, 2384, 2409, 2430, 2449, 2465, 2477, 2485, 2490, 2489, 2484,
  2475, 2463, 2447, 2428, 2406, 2381, 2353, 2323, 2290, 2255, 2218, 2180, 2139, 2098, 2055, 2011,
  1966, 1921, 1875, 1829, 1782, 1736, 1690, 1644, 1598, 1553, 1508, 1464, 1420, 1377, 1335, 1294,
  1254, 1214, 1176, 1138, 1101, 1065, 1031, 997, 964, 932, 901, 871, 842, 814, 786, 760,
  734, 710, 686, 663, 641, 619, 599, 579, 560, 541, 523, 506, 490, 474, 459, 444,
  430, 417, 404, 391, 380, 368, 358, 347, 337, 328, 319, 311, 302, 295, 288, 281,
  275, 268, 263, 257, 252, 248, 244, 240, 236, 233, 230, 227, 225, 223, 221, 220,
  219, 218, 217, 217, 217, 218, 218, 219, 220, 221, 223, 225, 227, 230, 233, 237,
  240, 244, 249, 253, 259, 264, 270, 276
]

private def certQuaternaryTroughBandOuterSteps : List Nat := [
  283, 290, 297, 305, 313, 322, 331, 340, 350, 361, 372, 383, 395, 408, 421, 434,
  448, 463, 479, 495, 511, 529, 547, 565, 585, 605, 626, 648, 670, 694, 718, 743,
  769, 795, 823, 852, 881, 912, 943, 976, 1009, 1043, 1079, 1115, 1152, 1191, 1230, 1270,
  1311, 1353, 1396, 1439, 1483, 1528, 1574, 1620, 1666, 1713, 1760, 1807, 1854, 1900, 1947, 1993,
  2038, 2082, 2125, 2167, 2208, 2247, 2284, 2318, 2351, 2381, 2408, 2432, 2454, 2472, 2487, 2498,
  2506, 2509, 2506, 2500, 2489, 2475, 2458, 2438, 2414, 2388, 2359, 2327, 2293, 2256, 2218, 2178,
  2136, 2093, 2049, 2004, 1958, 1912, 1865, 1818, 1771, 1723, 1676, 1630, 1583, 1538, 1492, 1448,
  1404, 1361, 1318, 1277, 1236, 1196, 1158, 1120, 1083, 1047, 1012, 978, 945, 913, 882, 853,
  823, 795, 768, 742, 716, 691, 668, 645, 622, 601, 580, 560, 541, 523, 505, 488,
  471, 455, 440, 425, 411, 398, 385, 372, 360, 348, 338, 327, 317, 307, 298, 289,
  281, 273, 265, 258, 251, 244, 238, 232, 227, 221, 217, 212, 208, 204, 200, 196,
  193, 190, 187, 185, 183, 181, 180, 178, 177, 176, 176, 176, 176, 176, 176, 176,
  177, 178, 179, 181, 183, 184, 187
]

private def certQuaternaryTroughBandFinalSteps : List Nat := [
  189, 192, 195, 199, 202, 206, 211, 215, 220, 225, 231, 236, 243, 249, 256, 263,
  271, 279, 287, 296, 305, 315, 325, 335, 346, 357, 369, 382, 395, 408, 422, 437,
  452, 468, 484, 501, 519, 537, 556, 576, 597, 618, 640, 663, 687, 711, 737, 763,
  790, 818, 848, 878, 909, 940, 973, 1007, 1042, 1078, 1115, 1153, 1192, 1232, 1272, 1314,
  1357, 1400, 1444, 1489, 1535, 1581, 1628, 1675, 1723, 1771, 1818, 1866, 1914, 1961, 2008, 2054,
  2099, 2143, 2185, 2226, 2266, 2303, 2338, 2371, 2401, 2429, 2453, 2475, 2493, 2507, 2518, 2525,
  2528, 2524, 2517, 2506, 2491, 2473, 2452, 2427, 2399, 2369, 2336, 2301, 2263, 2224, 2182, 2140,
  2096, 2050, 2004, 1957, 1910, 1862, 1814, 1766, 1719, 1671, 1623, 1576, 1530, 1484, 1439, 1395,
  1351, 1308, 1267, 1226, 1186, 1147, 1109, 1072, 1036, 1001, 966, 933, 901, 870, 840, 811,
  783, 756, 729, 703, 679, 655, 632, 610, 588, 567, 548, 528, 510, 492, 475, 458,
  442, 427, 412, 398, 384, 371, 359, 346, 335, 324, 313, 303, 293, 284, 274, 266,
  257, 250, 242, 235, 228, 222, 215, 209, 204, 198, 193, 188, 184, 180, 176, 172,
  168, 165, 162, 160, 157, 155, 153, 151
]
def certQuaternaryTroughBandSteps : List Nat :=
  certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps ++ certQuaternaryTroughBandCentralMidSteps ++ certQuaternaryTroughBandUpperMidSteps ++ certQuaternaryTroughBandUpperSteps ++ certQuaternaryTroughBandOuterSteps ++ certQuaternaryTroughBandFinalSteps

private theorem certQuaternaryTroughBand_entry_valid :
    checkBandChain20D cert20DGlobal 9624598 10168998 certQuaternaryTroughBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 10168998 10638344 certQuaternaryTroughBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_initial_valid :
    checkBandChain20D cert20DGlobal 10638344 11111720 certQuaternaryTroughBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 11111720 11654394 certQuaternaryTroughBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_lower_valid :
    checkBandChain20D cert20DGlobal 11654394 12203028 certQuaternaryTroughBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 12203028 12670590 certQuaternaryTroughBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_central_valid :
    checkBandChain20D cert20DGlobal 12670590 13104252 certQuaternaryTroughBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 13104252 13527468 certQuaternaryTroughBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 13527468 13943698 certQuaternaryTroughBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_upper_valid :
    checkBandChain20D cert20DGlobal 13943698 14354430 certQuaternaryTroughBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_outer_valid :
    checkBandChain20D cert20DGlobal 14354430 14760732 certQuaternaryTroughBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_final_valid :
    checkBandChain20D cert20DGlobal 14760732 15166746 certQuaternaryTroughBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certQuaternaryTroughBand_valid :
    checkBandChain20D cert20DGlobal certQuaternaryTroughBandStart certQuaternaryTroughBandEnd certQuaternaryTroughBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 9624598 14760732 15166746
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps ++ certQuaternaryTroughBandCentralMidSteps ++ certQuaternaryTroughBandUpperMidSteps ++ certQuaternaryTroughBandUpperSteps ++ certQuaternaryTroughBandOuterSteps) certQuaternaryTroughBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 9624598 14354430 14760732
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps ++ certQuaternaryTroughBandCentralMidSteps ++ certQuaternaryTroughBandUpperMidSteps ++ certQuaternaryTroughBandUpperSteps) certQuaternaryTroughBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 9624598 13943698 14354430
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps ++ certQuaternaryTroughBandCentralMidSteps ++ certQuaternaryTroughBandUpperMidSteps) certQuaternaryTroughBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 9624598 13527468 13943698
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps ++ certQuaternaryTroughBandCentralMidSteps) certQuaternaryTroughBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 9624598 13104252 13527468
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps) certQuaternaryTroughBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 9624598 12670590 13104252
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps) certQuaternaryTroughBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 9624598 12203028 12670590
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps ++ certQuaternaryTroughBandLowerSteps) certQuaternaryTroughBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 9624598 11654394 12203028
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandInitialMidSteps) certQuaternaryTroughBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 9624598 11111720 11654394
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps ++ certQuaternaryTroughBandInitialSteps) certQuaternaryTroughBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 9624598 10638344 11111720
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandEntryMidSteps) certQuaternaryTroughBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 9624598 10168998 10638344
    (certQuaternaryTroughBandEntrySteps) certQuaternaryTroughBandEntryMidSteps
    certQuaternaryTroughBand_entry_valid certQuaternaryTroughBand_entrymid_valid) certQuaternaryTroughBand_initial_valid) certQuaternaryTroughBand_initialmid_valid) certQuaternaryTroughBand_lower_valid) certQuaternaryTroughBand_lowermid_valid) certQuaternaryTroughBand_central_valid) certQuaternaryTroughBand_centralmid_valid) certQuaternaryTroughBand_uppermid_valid) certQuaternaryTroughBand_upper_valid) certQuaternaryTroughBand_outer_valid) certQuaternaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity20D
