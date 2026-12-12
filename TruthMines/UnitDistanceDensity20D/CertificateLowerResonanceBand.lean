import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateLowerResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower hypermetric resonance region `[15166746 / 65536, 20751582 / 65536]` (`2393` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certLowerResonanceBandStart : Nat := 15166746

def certLowerResonanceBandEnd : Nat := 20751582

private def certLowerResonanceBandEntrySteps : List Nat := [
  149, 148, 147, 146, 145, 144, 144, 144, 143, 144, 144, 144, 145, 146, 147, 149,
  150, 152, 154, 156, 159, 161, 165, 168, 171, 175, 179, 183, 187, 192, 197, 202,
  208, 214, 220, 227, 233, 240, 248, 256, 264, 273, 282, 291, 301, 311, 322, 333,
  344, 356, 369, 382, 395, 410, 424, 440, 455, 472, 489, 507, 525, 545, 564, 585,
  606, 628, 651, 675, 700, 725, 752, 779, 807, 837, 867, 898, 930, 963, 997, 1032,
  1068, 1105, 1144, 1183, 1223, 1264, 1306, 1349, 1393, 1438, 1483, 1529, 1576, 1624, 1672, 1720,
  1768, 1817, 1866, 1914, 1962, 2010, 2057, 2103, 2148, 2192, 2234, 2274, 2313, 2349, 2383, 2414,
  2443, 2468, 2490, 2509, 2524, 2536, 2544, 2548, 2545, 2537, 2527, 2512, 2494, 2472, 2447, 2420,
  2389, 2356, 2320, 2282, 2242, 2200, 2156, 2111, 2065, 2019, 1971, 1923, 1874, 1826, 1777, 1728,
  1680, 1631, 1584, 1537, 1490, 1444, 1399, 1355, 1312, 1270, 1228, 1188, 1148, 1110, 1072, 1036,
  1000, 966, 933, 900, 869, 838, 809, 780, 753, 726, 700, 676, 651, 628, 606, 584,
  563, 543, 524, 506, 488, 470, 454, 438, 422, 407, 393, 379, 366, 353, 341, 329,
  318, 307, 297, 287, 277, 268, 260
]

private def certLowerResonanceBandEntryMidSteps : List Nat := [
  251, 243, 235, 228, 221, 215, 208, 202, 196, 191, 186, 181, 176, 172, 168, 164,
  160, 157, 153, 150, 147, 145, 142, 140, 139, 137, 135, 134, 133, 132, 131, 131,
  130, 130, 130, 130, 131, 131, 132, 133, 134, 135, 137, 138, 140, 142, 145, 147,
  150, 153, 156, 159, 163, 167, 171, 175, 180, 185, 190, 195, 201, 207, 213, 220,
  227, 234, 242, 250, 258, 267, 276, 285, 295, 306, 316, 327, 339, 351, 364, 377,
  391, 405, 420, 435, 451, 468, 485, 503, 522, 541, 561, 582, 603, 626, 649, 673,
  698, 723, 750, 778, 806, 836, 866, 897, 930, 963, 998, 1033, 1070, 1108, 1146, 1186,
  1227, 1268, 1311, 1355, 1399, 1444, 1491, 1538, 1585, 1633, 1682, 1731, 1780, 1830, 1879, 1928,
  1977, 2026, 2073, 2120, 2166, 2210, 2253, 2294, 2333, 2370, 2404, 2436, 2464, 2490, 2512, 2531,
  2546, 2558, 2565, 2568, 2564, 2556, 2544, 2529, 2510, 2487, 2462, 2433, 2401, 2366, 2329, 2290,
  2249, 2206, 2161, 2116, 2069, 2021, 1972, 1923, 1874, 1824, 1775, 1725, 1676, 1628, 1579, 1532,
  1485, 1438, 1393, 1349, 1305, 1262, 1221, 1180, 1140, 1102, 1064, 1028, 992, 958, 924, 892,
  861, 830, 801, 772, 745, 718, 693
]

private def certLowerResonanceBandInitialSteps : List Nat := [
  668, 644, 621, 599, 578, 557, 537, 518, 500, 482, 464, 448, 432, 417, 402, 388,
  375, 362, 349, 337, 326, 315, 304, 294, 285, 275, 266, 258, 250, 242, 235, 228,
  221, 215, 209, 203, 197, 192, 187, 183, 178, 174, 170, 167, 164, 161, 158, 155,
  153, 151, 149, 147, 146, 145, 144, 143, 142, 142, 142, 142, 142, 142, 143, 144,
  145, 146, 147, 149, 151, 153, 155, 158, 160, 163, 167, 170, 174, 178, 182, 187,
  191, 197, 202, 208, 214, 220, 227, 234, 241, 249, 257, 265, 274, 283, 293, 303,
  314, 325, 336, 348, 361, 374, 387, 401, 416, 431, 447, 463, 480, 498, 516, 536,
  555, 576, 598, 620, 643, 667, 692, 717, 744, 771, 800, 829, 860, 891, 924, 957,
  992, 1027, 1064, 1102, 1141, 1181, 1222, 1263, 1306, 1350, 1395, 1441, 1488, 1535, 1583, 1632,
  1681, 1731, 1781, 1831, 1881, 1932, 1981, 2031, 2079, 2127, 2174, 2219, 2263, 2305, 2345, 2383,
  2418, 2451, 2480, 2507, 2530, 2550, 2565, 2578, 2586, 2590, 2586, 2578, 2566, 2551, 2532, 2509,
  2483, 2454, 2421, 2386, 2349, 2309, 2267, 2223, 2178, 2132, 2084, 2035, 1986, 1936, 1886, 1836,
  1785, 1735, 1686, 1636, 1587, 1539, 1491, 1445
]

private def certLowerResonanceBandInitialMidSteps : List Nat := [
  1399, 1354, 1310, 1267, 1224, 1183, 1143, 1105, 1067, 1030, 994, 959, 926, 894, 862, 832,
  802, 774, 746, 720, 694, 669, 645, 622, 600, 579, 558, 539, 519, 501, 484, 467,
  450, 435, 420, 405, 392, 378, 366, 353, 342, 331, 320, 310, 300, 291, 282, 274,
  266, 258, 251, 244, 237, 231, 225, 220, 214, 210, 205, 201, 197, 194, 190, 187,
  185, 182, 180, 178, 177, 175, 174, 174, 173, 173, 173, 173, 173, 174, 175, 176,
  177, 179, 181, 183, 185, 188, 191, 195, 198, 202, 206, 211, 216, 221, 227, 233,
  239, 245, 252, 260, 267, 276, 284, 293, 302, 312, 323, 333, 345, 356, 369, 382,
  395, 409, 424, 439, 455, 471, 488, 506, 524, 544, 564, 585, 606, 629, 652, 676,
  701, 727, 754, 782, 811, 841, 872, 904, 937, 971, 1006, 1042, 1079, 1118, 1157, 1198,
  1240, 1282, 1326, 1371, 1417, 1463, 1511, 1559, 1608, 1658, 1708, 1758, 1809, 1860, 1911, 1962,
  2013, 2062, 2112, 2160, 2207, 2253, 2297, 2339, 2379, 2416, 2451, 2483, 2512, 2537, 2560, 2578,
  2593, 2603, 2610, 2610, 2605, 2595, 2581, 2564, 2543, 2518, 2490, 2458, 2424, 2387, 2348, 2307,
  2263, 2218, 2171, 2123, 2074, 2024, 1974
]

private def certLowerResonanceBandLowerSteps : List Nat := [
  1923, 1872, 1821, 1770, 1720, 1669, 1619, 1570, 1522, 1474, 1427, 1381, 1336, 1292, 1249, 1208,
  1167, 1127, 1089, 1051, 1015, 979, 945, 912, 880, 849, 819, 790, 762, 735, 709, 684,
  660, 637, 614, 593, 572, 552, 533, 515, 497, 480, 464, 448, 433, 419, 406, 393,
  380, 368, 357, 346, 335, 326, 316, 308, 299, 291, 284, 277, 270, 264, 258, 253,
  248, 243, 239, 235, 231, 228, 225, 222, 220, 218, 217, 216, 215, 215, 215, 215,
  215, 215, 216, 218, 219, 221, 224, 226, 229, 233, 236, 240, 245, 250, 255, 260,
  266, 273, 280, 287, 295, 303, 311, 320, 330, 340, 351, 362, 373, 385, 398, 412,
  426, 440, 455, 471, 488, 505, 523, 542, 561, 582, 603, 625, 648, 671, 696, 722,
  748, 776, 804, 834, 864, 896, 929, 963, 998, 1034, 1071, 1109, 1148, 1189, 1231, 1273,
  1317, 1362, 1408, 1455, 1503, 1551, 1601, 1651, 1701, 1753, 1804, 1856, 1908, 1959, 2011, 2062,
  2112, 2161, 2209, 2256, 2301, 2345, 2386, 2425, 2461, 2495, 2525, 2552, 2576, 2596, 2611, 2623,
  2631, 2634, 2629, 2620, 2607, 2590, 2569, 2545, 2517, 2486, 2452, 2415, 2375, 2333, 2289, 2244,
  2196, 2148, 2098, 2048, 1997, 1945, 1893, 1842
]

private def certLowerResonanceBandLowerMidSteps : List Nat := [
  1790, 1739, 1688, 1637, 1587, 1538, 1490, 1442, 1396, 1350, 1306, 1262, 1220, 1179, 1139, 1100,
  1062, 1025, 989, 955, 922, 889, 858, 828, 799, 771, 744, 718, 693, 669, 646, 624,
  603, 582, 563, 544, 525, 508, 492, 476, 461, 446, 432, 419, 407, 395, 383, 373,
  363, 353, 344, 335, 327, 320, 313, 306, 300, 295, 289, 285, 280, 277, 273, 270,
  268, 266, 264, 263, 262, 262, 262, 262, 262, 263, 264, 266, 268, 271, 274, 277,
  281, 285, 290, 295, 301, 307, 314, 321, 328, 336, 345, 354, 364, 374, 385, 396,
  408, 421, 434, 448, 463, 478, 494, 511, 528, 546, 566, 585, 606, 628, 650, 673,
  698, 723, 749, 776, 805, 834, 864, 896, 928, 962, 997, 1033, 1070, 1108, 1148, 1188,
  1230, 1273, 1317, 1362, 1408, 1455, 1503, 1552, 1602, 1653, 1704, 1756, 1808, 1860, 1913, 1965,
  2018, 2069, 2120, 2171, 2220, 2268, 2314, 2358, 2401, 2441, 2478, 2512, 2544, 2571, 2596, 2616,
  2633, 2646, 2654, 2657, 2652, 2644, 2631, 2614, 2593, 2568, 2540, 2508, 2473, 2436, 2396, 2353,
  2309, 2262, 2214, 2165, 2115, 2063, 2012, 1959, 1907, 1854, 1802, 1750, 1698, 1647, 1597, 1547,
  1499, 1451, 1404, 1358, 1313, 1269, 1226
]

private def certLowerResonanceBandCentralSteps : List Nat := [
  1185, 1145, 1106, 1068, 1031, 995, 961, 928, 895, 864, 834, 806, 778, 751, 725, 701,
  677, 654, 632, 611, 591, 572, 554, 536, 520, 504, 488, 474, 460, 447, 435, 423,
  412, 402, 392, 383, 374, 366, 359, 352, 346, 340, 335, 330, 326, 322, 319, 316,
  314, 313, 312, 311, 311, 311, 311, 312, 313, 315, 318, 321, 324, 328, 333, 338,
  344, 350, 356, 364, 372, 380, 389, 399, 409, 420, 431, 443, 456, 470, 484, 499,
  515, 532, 549, 567, 586, 606, 627, 648, 671, 694, 719, 744, 771, 799, 827, 857,
  888, 920, 953, 987, 1023, 1059, 1097, 1136, 1177, 1218, 1261, 1305, 1350, 1396, 1443, 1491,
  1540, 1590, 1641, 1692, 1745, 1797, 1850, 1903, 1957, 2010, 2062, 2115, 2166, 2217, 2266, 2314,
  2360, 2404, 2445, 2484, 2520, 2554, 2583, 2609, 2632, 2650, 2665, 2675, 2681, 2678, 2671, 2659,
  2643, 2623, 2599, 2572, 2541, 2506, 2469, 2429, 2387, 2342, 2295, 2247, 2197, 2146, 2095, 2042,
  1989, 1936, 1883, 1830, 1777, 1725, 1673, 1622, 1572, 1522, 1473, 1426, 1379, 1334, 1289, 1246,
  1204, 1163, 1124, 1086, 1048, 1012, 978, 944, 912, 881, 851, 822, 794, 767, 742, 717,
  693, 671, 649, 629, 609, 590, 572
]

private def certLowerResonanceBandCentralMidSteps : List Nat := [
  555, 539, 523, 508, 495, 482, 469, 458, 446, 436, 427, 418, 410, 402, 395, 389,
  384, 379, 374, 370, 367, 365, 363, 361, 360, 360, 360, 361, 362, 363, 366, 368,
  372, 376, 380, 385, 391, 398, 405, 413, 421, 430, 440, 450, 461, 473, 486, 499,
  513, 528, 544, 561, 578, 596, 616, 636, 657, 679, 702, 726, 751, 777, 804, 833,
  862, 893, 924, 957, 991, 1027, 1063, 1101, 1140, 1180, 1222, 1265, 1309, 1354, 1400, 1447,
  1496, 1545, 1596, 1647, 1699, 1752, 1805, 1859, 1913, 1967, 2020, 2074, 2127, 2179, 2231, 2281,
  2329, 2376, 2421, 2464, 2503, 2540, 2574, 2605, 2632, 2655, 2673, 2688, 2699, 2705, 2702, 2695,
  2683, 2667, 2646, 2622, 2594, 2562, 2527, 2489, 2449, 2405, 2360, 2312, 2263, 2213, 2161, 2109,
  2055, 2002, 1948, 1894, 1840, 1787, 1734, 1682, 1630, 1579, 1529, 1480, 1432, 1385, 1340, 1295,
  1252, 1210, 1169, 1130, 1091, 1054, 1019, 984, 951, 919, 888, 858, 830, 802, 776, 751,
  727, 704, 682, 661, 641, 622, 603, 586, 570, 555, 540, 526, 513, 501, 490, 480,
  470, 461, 453, 445, 439, 433, 427, 423, 419, 415, 413, 411, 410, 409, 409, 409,
  410, 412, 414, 417, 420, 425, 430, 435
]

private def certLowerResonanceBandUpperMidSteps : List Nat := [
  442, 449, 457, 466, 475, 485, 496, 508, 520, 534, 548, 563, 579, 595, 613, 632,
  651, 672, 694, 716, 740, 765, 790, 817, 846, 875, 905, 937, 970, 1004, 1039, 1076,
  1114, 1153, 1194, 1236, 1279, 1323, 1369, 1415, 1463, 1512, 1562, 1613, 1665, 1718, 1771, 1825,
  1879, 1934, 1989, 2043, 2097, 2151, 2204, 2256, 2307, 2356, 2403, 2448, 2491, 2531, 2568, 2602,
  2633, 2659, 2682, 2700, 2715, 2724, 2729, 2725, 2717, 2704, 2686, 2665, 2639, 2610, 2577, 2541,
  2501, 2459, 2415, 2368, 2319, 2269, 2217, 2165, 2111, 2057, 2003, 1948, 1894, 1839, 1786, 1732,
  1679, 1627, 1576, 1526, 1477, 1429, 1383, 1337, 1293, 1250, 1208, 1167, 1128, 1090, 1054, 1018,
  984, 952, 920, 890, 861, 833, 806, 781, 756, 733, 711, 690, 670, 651, 633, 616,
  600, 584, 570, 557, 545, 533, 522, 512, 503, 495, 488, 481, 475, 470, 466, 463,
  460, 458, 457, 457, 457, 457, 459, 461, 463, 467, 471, 476, 482, 489, 497, 505,
  514, 524, 535, 547, 559, 573, 587, 603, 619, 636, 654, 674, 694, 716, 738, 762,
  786, 812, 839, 867, 897, 927, 959, 992, 1027, 1063, 1100, 1138, 1178, 1219, 1261, 1305,
  1350, 1396, 1444, 1492, 1542, 1593, 1645
]

private def certLowerResonanceBandUpperSteps : List Nat := [
  1697, 1751, 1805, 1860, 1915, 1970, 2026, 2081, 2136, 2190, 2243, 2295, 2346, 2395, 2443, 2488,
  2530, 2569, 2606, 2639, 2668, 2693, 2715, 2732, 2744, 2752, 2753, 2746, 2735, 2720, 2700, 2676,
  2648, 2617, 2582, 2543, 2502, 2458, 2411, 2363, 2313, 2261, 2208, 2154, 2099, 2044, 1989, 1934,
  1879, 1824, 1770, 1716, 1664, 1612, 1561, 1511, 1462, 1414, 1368, 1323, 1279, 1237, 1196, 1156,
  1117, 1080, 1045, 1010, 977, 945, 915, 886, 858, 831, 805, 781, 758, 736, 715, 695,
  676, 659, 642, 626, 611, 598, 585, 574, 563, 553, 544, 536, 529, 523, 517, 513,
  509, 506, 505, 504, 503, 503, 504, 505, 508, 511, 515, 520, 526, 533, 541, 549,
  559, 569, 581, 593, 606, 621, 636, 652, 670, 688, 707, 728, 750, 772, 796, 822,
  848, 876, 904, 935, 966, 999, 1033, 1068, 1105, 1143, 1183, 1224, 1266, 1310, 1355, 1401,
  1449, 1497, 1548, 1599, 1651, 1704, 1758, 1812, 1868, 1923, 1979, 2035, 2091, 2147, 2202, 2256,
  2309, 2361, 2411, 2459, 2505, 2548, 2589, 2626, 2660, 2690, 2716, 2738, 2755, 2768, 2776, 2777,
  2771, 2760, 2745, 2725, 2700, 2672, 2640, 2604, 2565, 2523, 2478, 2431, 2382, 2331, 2278, 2225,
  2170, 2115, 2059, 2003, 1947, 1891, 1836, 1782
]

private def certLowerResonanceBandOuterSteps : List Nat := [
  1727, 1674, 1622, 1571, 1520, 1471, 1424, 1377, 1332, 1288, 1245, 1204, 1165, 1126, 1089, 1054,
  1020, 987, 956, 926, 897, 869, 843, 818, 794, 772, 751, 730, 711, 694, 677, 661,
  646, 633, 620, 609, 599, 589, 581, 573, 567, 561, 557, 553, 550, 549, 548, 548,
  548, 549, 551, 554, 558, 563, 569, 576, 584, 593, 603, 613, 625, 638, 652, 667,
  683, 700, 719, 738, 759, 781, 804, 828, 854, 880, 908, 938, 969, 1001, 1034, 1069,
  1105, 1143, 1182, 1223, 1265, 1308, 1353, 1399, 1446, 1495, 1545, 1596, 1648, 1702, 1756, 1811,
  1866, 1923, 1979, 2036, 2093, 2149, 2205, 2260, 2314, 2367, 2418, 2468, 2515, 2560, 2601, 2640,
  2675, 2706, 2734, 2757, 2776, 2790, 2799, 2802, 2797, 2787, 2772, 2752, 2728, 2700, 2668, 2633,
  2594, 2551, 2506, 2459, 2409, 2358, 2305, 2250, 2195, 2139, 2083, 2026, 1970, 1913, 1857, 1802,
  1747, 1694, 1641, 1589, 1538, 1489, 1441, 1394, 1348, 1304, 1261, 1220, 1180, 1142, 1105, 1070,
  1035, 1003, 972, 942, 913, 886, 860, 836, 812, 790, 770, 750, 732, 715, 699, 684,
  670, 658, 646, 636, 627, 618, 611, 605, 600, 596, 593, 591, 590, 590, 590, 592,
  594, 597, 601, 607, 613, 620, 629
]

private def certLowerResonanceBandFinalSteps : List Nat := [
  639, 649, 661, 674, 688, 703, 719, 737, 755, 775, 796, 819, 842, 867, 893, 921,
  950, 980, 1012, 1045, 1080, 1116, 1154, 1193, 1233, 1275, 1318, 1363, 1409, 1457, 1506, 1556,
  1608, 1660, 1714, 1769, 1824, 1880, 1937, 1994, 2052, 2109, 2166, 2223, 2279, 2334, 2387, 2439,
  2489, 2537, 2582, 2624, 2663, 2699, 2731, 2758, 2782, 2800, 2814, 2824, 2826, 2821, 2810, 2794,
  2774, 2749, 2720, 2688, 2651, 2611, 2568, 2522, 2473, 2423, 2370, 2316, 2261, 2205, 2148, 2091,
  2034, 1977, 1920, 1864, 1808, 1753, 1699, 1645, 1593, 1543, 1493, 1445, 1398, 1353, 1309, 1266,
  1225, 1186, 1148, 1111, 1076, 1042, 1010, 980, 950, 923, 896, 871, 847, 825, 804, 784,
  765, 748, 732, 717, 704, 691, 680, 670, 661, 654, 647, 641, 637, 634, 632, 631,
  631, 631, 632, 634, 638, 642, 648, 655, 663, 672, 683, 694, 707, 720, 736, 752,
  769, 788, 808, 830, 852, 876, 902, 929, 957, 986, 1018, 1050, 1084, 1120, 1157, 1195,
  1235, 1277, 1320, 1365, 1411, 1458, 1507, 1557, 1609, 1662, 1716, 1771, 1826, 1883, 1940, 1998,
  2056, 2114, 2172, 2229, 2286, 2342, 2397, 2449, 2501, 2549, 2596, 2639, 2679, 2716, 2749, 2778,
  2802, 2822, 2837, 2847, 2851, 2845, 2835, 2820
]
def certLowerResonanceBandSteps : List Nat :=
  certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandCentralMidSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps ++ certLowerResonanceBandOuterSteps ++ certLowerResonanceBandFinalSteps

private theorem certLowerResonanceBand_entry_valid :
    checkBandChain20D cert20DGlobal 15166746 15569628 certLowerResonanceBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 15569628 15958230 certLowerResonanceBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_initial_valid :
    checkBandChain20D cert20DGlobal 15958230 16328308 certLowerResonanceBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 16328308 16705598 certLowerResonanceBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lower_valid :
    checkBandChain20D cert20DGlobal 16705598 17128734 certLowerResonanceBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 17128734 17580372 certLowerResonanceBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_central_valid :
    checkBandChain20D cert20DGlobal 17580372 18031360 certLowerResonanceBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 18031360 18473462 certLowerResonanceBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 18473462 18962252 certLowerResonanceBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_upper_valid :
    checkBandChain20D cert20DGlobal 18962252 19613388 certLowerResonanceBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_outer_valid :
    checkBandChain20D cert20DGlobal 19613388 20124760 certLowerResonanceBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_final_valid :
    checkBandChain20D cert20DGlobal 20124760 20751582 certLowerResonanceBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certLowerResonanceBand_valid :
    checkBandChain20D cert20DGlobal certLowerResonanceBandStart certLowerResonanceBandEnd certLowerResonanceBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 15166746 20124760 20751582
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandCentralMidSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps ++ certLowerResonanceBandOuterSteps) certLowerResonanceBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 15166746 19613388 20124760
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandCentralMidSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps) certLowerResonanceBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 15166746 18962252 19613388
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandCentralMidSteps ++ certLowerResonanceBandUpperMidSteps) certLowerResonanceBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 15166746 18473462 18962252
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandCentralMidSteps) certLowerResonanceBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 15166746 18031360 18473462
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps) certLowerResonanceBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 15166746 17580372 18031360
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps) certLowerResonanceBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 15166746 17128734 17580372
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps ++ certLowerResonanceBandLowerSteps) certLowerResonanceBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 15166746 16705598 17128734
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandInitialMidSteps) certLowerResonanceBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 15166746 16328308 16705598
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps ++ certLowerResonanceBandInitialSteps) certLowerResonanceBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 15166746 15958230 16328308
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandEntryMidSteps) certLowerResonanceBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 15166746 15569628 15958230
    (certLowerResonanceBandEntrySteps) certLowerResonanceBandEntryMidSteps
    certLowerResonanceBand_entry_valid certLowerResonanceBand_entrymid_valid) certLowerResonanceBand_initial_valid) certLowerResonanceBand_initialmid_valid) certLowerResonanceBand_lower_valid) certLowerResonanceBand_lowermid_valid) certLowerResonanceBand_central_valid) certLowerResonanceBand_centralmid_valid) certLowerResonanceBand_uppermid_valid) certLowerResonanceBand_upper_valid) certLowerResonanceBand_outer_valid) certLowerResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity20D
