import TruthMines.UnitDistanceDensity20D.CertificateData

/-!
# Twenty-Dimensional Dual Certificate Verification: `CertificateTertiaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
tertiary spectral trough `[4864444 / 65536, 9624598 / 65536]` (`2392` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity20D

def certTertiaryTroughBandStart : Nat := 4864444

def certTertiaryTroughBandEnd : Nat := 9624598

private def certTertiaryTroughBandEntrySteps : List Nat := [
  214, 218, 223, 228, 233, 238, 243, 248, 253, 259, 264, 270, 276, 281, 287, 294,
  300, 306, 313, 319, 326, 333, 340, 348, 355, 363, 370, 378, 386, 394, 403, 411,
  420, 429, 438, 447, 456, 466, 476, 486, 496, 506, 517, 528, 538, 550, 561, 572,
  584, 596, 608, 620, 633, 646, 659, 672, 685, 699, 712, 726, 740, 755, 769, 784,
  799, 814, 829, 844, 860, 876, 892, 908, 924, 940, 956, 973, 989, 1006, 1022, 1039,
  1056, 1073, 1089, 1106, 1123, 1140, 1156, 1173, 1189, 1205, 1221, 1237, 1253, 1268, 1284, 1298,
  1313, 1327, 1341, 1355, 1368, 1380, 1393, 1404, 1415, 1426, 1436, 1446, 1454, 1463, 1470, 1477,
  1483, 1489, 1493, 1497, 1501, 1503, 1505, 1505, 1504, 1503, 1501, 1498, 1494, 1490, 1484, 1478,
  1472, 1464, 1456, 1448, 1439, 1429, 1418, 1407, 1395, 1383, 1371, 1357, 1344, 1330, 1316, 1301,
  1286, 1270, 1255, 1239, 1223, 1206, 1190, 1173, 1157, 1140, 1123, 1106, 1089, 1071, 1054, 1037,
  1020, 1003, 986, 969, 952, 936, 919, 903, 886, 870, 854, 838, 823, 807, 792, 776,
  761, 747, 732, 718, 704, 690, 676, 662, 649, 636, 623, 610, 598, 586, 574, 562,
  550, 539, 528, 517, 506, 496, 486
]

private def certTertiaryTroughBandEntryMidSteps : List Nat := [
  475, 466, 456, 446, 437, 428, 419, 410, 402, 394, 385, 377, 370, 362, 355, 347,
  340, 333, 326, 320, 313, 307, 301, 295, 289, 283, 278, 272, 267, 262, 257, 252,
  247, 242, 238, 233, 229, 225, 221, 217, 213, 209, 206, 202, 199, 196, 192, 189,
  186, 184, 181, 178, 176, 173, 171, 168, 166, 164, 162, 160, 158, 156, 155, 153,
  151, 150, 149, 147, 146, 145, 144, 143, 142, 141, 141, 140, 139, 139, 138, 138,
  138, 137, 137, 137, 137, 137, 137, 138, 138, 138, 139, 139, 140, 140, 141, 142,
  143, 143, 144, 146, 147, 148, 149, 151, 152, 154, 155, 157, 159, 161, 163, 165,
  167, 170, 172, 174, 177, 180, 182, 185, 188, 191, 194, 198, 201, 204, 208, 212,
  216, 219, 224, 228, 232, 236, 241, 246, 250, 255, 260, 266, 271, 276, 282, 288,
  294, 300, 306, 312, 319, 326, 333, 340, 347, 354, 362, 370, 378, 386, 394, 403,
  412, 420, 430, 439, 449, 458, 468, 479, 489, 500, 511, 522, 533, 545, 557, 569,
  581, 594, 607, 620, 633, 647, 660, 674, 689, 703, 718, 733, 749, 764, 780, 796,
  813, 829, 846, 863, 880, 898, 915
]

private def certTertiaryTroughBandInitialSteps : List Nat := [
  933, 951, 969, 988, 1006, 1025, 1044, 1063, 1082, 1101, 1120, 1139, 1158, 1177, 1197, 1216,
  1235, 1254, 1272, 1291, 1309, 1327, 1345, 1363, 1380, 1397, 1414, 1430, 1446, 1461, 1476, 1490,
  1503, 1516, 1528, 1540, 1550, 1560, 1570, 1578, 1586, 1592, 1598, 1603, 1607, 1610, 1612, 1613,
  1612, 1611, 1608, 1604, 1600, 1595, 1588, 1581, 1573, 1564, 1555, 1544, 1533, 1521, 1509, 1495,
  1482, 1467, 1452, 1437, 1420, 1404, 1387, 1370, 1352, 1334, 1316, 1297, 1279, 1260, 1241, 1221,
  1202, 1183, 1163, 1144, 1125, 1105, 1086, 1067, 1048, 1029, 1010, 991, 972, 954, 935, 917,
  900, 882, 864, 847, 830, 814, 797, 781, 765, 749, 734, 719, 704, 689, 675, 661,
  647, 633, 620, 607, 594, 582, 570, 558, 546, 535, 524, 513, 502, 492, 482, 472,
  462, 453, 444, 435, 426, 417, 409, 401, 393, 386, 379, 371, 364, 358, 351, 345,
  339, 333, 327, 321, 316, 311, 306, 301, 296, 292, 287, 283, 279, 276, 272, 268,
  265, 262, 259, 256, 253, 251, 248, 246, 244, 242, 240, 239, 237, 236, 235, 234,
  233, 232, 231, 231, 230, 230, 230, 230, 230, 230, 231, 231, 232, 233, 234, 235,
  236, 237, 239, 240, 242, 244, 246, 249
]

private def certTertiaryTroughBandInitialMidSteps : List Nat := [
  251, 254, 256, 259, 262, 265, 269, 272, 276, 280, 284, 288, 292, 297, 302, 307,
  312, 317, 323, 328, 334, 340, 346, 353, 360, 366, 374, 381, 388, 396, 404, 412,
  421, 429, 438, 448, 457, 467, 477, 487, 497, 508, 519, 530, 542, 554, 566, 578,
  591, 604, 617, 631, 645, 659, 674, 688, 703, 719, 735, 751, 767, 784, 801, 818,
  836, 853, 872, 890, 909, 928, 947, 966, 986, 1006, 1026, 1047, 1067, 1088, 1109, 1130,
  1151, 1172, 1194, 1215, 1236, 1258, 1279, 1300, 1321, 1342, 1363, 1384, 1404, 1424, 1444, 1463,
  1482, 1501, 1519, 1536, 1553, 1569, 1585, 1600, 1614, 1627, 1640, 1651, 1662, 1671, 1680, 1688,
  1694, 1700, 1705, 1708, 1710, 1711, 1710, 1707, 1704, 1700, 1694, 1688, 1680, 1672, 1662, 1651,
  1640, 1628, 1614, 1600, 1586, 1570, 1554, 1537, 1519, 1501, 1483, 1464, 1444, 1425, 1404, 1384,
  1363, 1342, 1321, 1300, 1278, 1257, 1235, 1214, 1192, 1171, 1150, 1128, 1107, 1086, 1065, 1045,
  1024, 1004, 984, 964, 945, 926, 907, 888, 870, 851, 834, 816, 799, 782, 766, 750,
  734, 718, 703, 688, 674, 660, 646, 632, 619, 606, 594, 582, 570, 558, 547, 536,
  525, 515, 505, 495, 486, 476, 468
]

private def certTertiaryTroughBandLowerSteps : List Nat := [
  459, 451, 443, 435, 427, 420, 413, 406, 400, 394, 388, 382, 376, 371, 366, 362,
  357, 353, 349, 345, 341, 338, 335, 332, 329, 327, 325, 323, 321, 319, 318, 317,
  316, 315, 314, 314, 314, 314, 314, 315, 315, 316, 317, 318, 320, 321, 323, 325,
  327, 330, 333, 336, 339, 342, 346, 350, 354, 359, 363, 368, 373, 378, 384, 390,
  396, 402, 409, 416, 423, 430, 438, 446, 454, 463, 472, 481, 490, 500, 510, 521,
  531, 542, 554, 565, 577, 590, 602, 615, 629, 643, 657, 671, 686, 701, 717, 733,
  749, 765, 782, 800, 817, 836, 854, 873, 892, 911, 931, 951, 972, 993, 1014, 1035,
  1057, 1079, 1101, 1123, 1146, 1169, 1192, 1215, 1238, 1262, 1285, 1308, 1332, 1355, 1378, 1401,
  1424, 1447, 1469, 1492, 1513, 1535, 1556, 1576, 1596, 1615, 1634, 1651, 1669, 1685, 1700, 1714,
  1728, 1740, 1752, 1762, 1771, 1779, 1786, 1791, 1795, 1798, 1799, 1799, 1796, 1793, 1788, 1782,
  1775, 1767, 1757, 1746, 1735, 1722, 1708, 1693, 1677, 1661, 1643, 1625, 1606, 1587, 1567, 1546,
  1525, 1503, 1481, 1459, 1436, 1413, 1390, 1367, 1343, 1320, 1296, 1273, 1250, 1226, 1203, 1180,
  1157, 1134, 1112, 1089, 1067, 1046, 1024
]

private def certTertiaryTroughBandLowerMidSteps : List Nat := [
  1003, 982, 961, 941, 921, 902, 883, 864, 846, 828, 810, 793, 776, 759, 743, 728,
  712, 698, 683, 669, 655, 642, 629, 616, 604, 592, 581, 570, 559, 549, 539, 529,
  520, 511, 502, 494, 486, 478, 471, 464, 457, 451, 445, 439, 434, 429, 424, 420,
  415, 412, 408, 405, 402, 399, 397, 395, 393, 391, 390, 389, 388, 388, 388, 388,
  388, 389, 389, 391, 392, 394, 395, 398, 400, 403, 406, 410, 413, 417, 422, 426,
  431, 437, 442, 448, 454, 461, 468, 475, 482, 490, 498, 507, 516, 525, 535, 545,
  555, 566, 577, 589, 600, 613, 625, 638, 652, 666, 680, 695, 710, 725, 741, 758,
  774, 792, 809, 827, 846, 865, 884, 904, 924, 945, 966, 987, 1009, 1031, 1053, 1076,
  1099, 1123, 1147, 1171, 1195, 1219, 1244, 1269, 1294, 1319, 1344, 1370, 1395, 1420, 1445, 1470,
  1495, 1519, 1544, 1567, 1591, 1614, 1636, 1658, 1679, 1699, 1719, 1738, 1756, 1772, 1788, 1803,
  1817, 1829, 1840, 1850, 1859, 1866, 1872, 1876, 1879, 1880, 1878, 1875, 1871, 1866, 1858, 1850,
  1840, 1829, 1817, 1803, 1789, 1773, 1756, 1738, 1720, 1700, 1680, 1658, 1637, 1614, 1591, 1568,
  1544, 1520, 1495, 1470, 1446, 1420, 1395, 1370
]

private def certTertiaryTroughBandCentralSteps : List Nat := [
  1345, 1319, 1294, 1269, 1244, 1219, 1195, 1171, 1147, 1123, 1100, 1076, 1054, 1031, 1009, 988,
  967, 946, 926, 906, 886, 867, 849, 830, 813, 795, 779, 762, 747, 731, 716, 702,
  688, 674, 661, 648, 636, 624, 612, 601, 591, 580, 571, 561, 552, 544, 535, 528,
  520, 513, 507, 500, 495, 489, 484, 479, 475, 471, 467, 464, 461, 459, 457, 455,
  453, 452, 452, 451, 451, 451, 452, 452, 453, 455, 457, 459, 461, 464, 468, 471,
  475, 480, 484, 490, 495, 501, 507, 514, 521, 528, 536, 545, 553, 562, 572, 582,
  592, 603, 614, 626, 638, 651, 664, 677, 691, 706, 720, 736, 752, 768, 785, 802,
  820, 838, 857, 876, 896, 916, 936, 958, 979, 1001, 1024, 1047, 1070, 1094, 1118, 1143,
  1168, 1193, 1218, 1244, 1270, 1297, 1323, 1350, 1377, 1404, 1431, 1458, 1485, 1511, 1538, 1564,
  1590, 1616, 1641, 1666, 1690, 1714, 1737, 1759, 1780, 1801, 1820, 1838, 1855, 1871, 1886, 1899,
  1911, 1922, 1931, 1939, 1945, 1949, 1952, 1952, 1950, 1947, 1941, 1935, 1926, 1917, 1906, 1893,
  1879, 1864, 1847, 1830, 1811, 1791, 1770, 1749, 1726, 1703, 1679, 1654, 1629, 1604, 1578, 1552,
  1525, 1498, 1472, 1445, 1418, 1391, 1364
]

private def certTertiaryTroughBandCentralMidSteps : List Nat := [
  1337, 1310, 1284, 1257, 1231, 1206, 1180, 1155, 1131, 1106, 1083, 1059, 1036, 1014, 991, 970,
  949, 928, 908, 888, 869, 851, 833, 815, 798, 782, 765, 750, 735, 720, 706, 693,
  680, 667, 655, 644, 633, 622, 612, 602, 593, 585, 576, 569, 561, 554, 548, 542,
  536, 531, 527, 522, 519, 515, 512, 510, 508, 506, 505, 504, 504, 504, 504, 504,
  505, 506, 508, 511, 513, 516, 520, 524, 528, 533, 538, 544, 550, 557, 564, 571,
  579, 588, 597, 606, 616, 626, 637, 649, 660, 673, 686, 699, 713, 727, 742, 758,
  774, 790, 807, 825, 843, 862, 881, 901, 921, 942, 963, 985, 1008, 1031, 1054, 1078,
  1103, 1128, 1153, 1179, 1205, 1232, 1259, 1286, 1314, 1342, 1370, 1398, 1426, 1455, 1483, 1512,
  1541, 1569, 1597, 1625, 1652, 1680, 1706, 1732, 1758, 1783, 1806, 1829, 1852, 1873, 1893, 1911,
  1929, 1945, 1959, 1972, 1984, 1994, 2002, 2009, 2014, 2017, 2017, 2015, 2011, 2006, 1998, 1990,
  1979, 1967, 1953, 1938, 1921, 1903, 1884, 1864, 1842, 1820, 1796, 1772, 1747, 1721, 1695, 1668,
  1641, 1613, 1585, 1557, 1528, 1500, 1471, 1442, 1414, 1386, 1357, 1329, 1301, 1274, 1247, 1220,
  1194, 1168, 1142, 1117, 1092, 1068, 1045
]

private def certTertiaryTroughBandUpperMidSteps : List Nat := [
  1022, 999, 977, 956, 935, 914, 895, 875, 857, 839, 821, 804, 788, 772, 757, 742,
  728, 714, 702, 689, 677, 666, 655, 645, 635, 626, 617, 609, 601, 594, 587, 581,
  575, 570, 565, 561, 557, 554, 552, 549, 548, 546, 546, 545, 545, 546, 546, 548,
  549, 552, 554, 557, 561, 565, 570, 575, 581, 587, 594, 601, 609, 617, 626, 635,
  645, 655, 666, 678, 690, 702, 716, 729, 744, 759, 774, 790, 807, 824, 842, 860,
  879, 899, 919, 940, 961, 983, 1006, 1029, 1053, 1077, 1102, 1127, 1153, 1180, 1207, 1234,
  1262, 1290, 1319, 1348, 1377, 1406, 1436, 1466, 1496, 1526, 1556, 1586, 1616, 1646, 1675, 1704,
  1732, 1760, 1788, 1814, 1840, 1865, 1889, 1912, 1934, 1955, 1974, 1992, 2008, 2023, 2036, 2047,
  2057, 2065, 2071, 2075, 2076, 2074, 2071, 2065, 2058, 2049, 2038, 2025, 2011, 1995, 1978, 1959,
  1939, 1917, 1894, 1871, 1846, 1820, 1794, 1766, 1738, 1710, 1681, 1652, 1622, 1592, 1562, 1532,
  1502, 1472, 1442, 1412, 1382, 1353, 1324, 1295, 1267, 1239, 1212, 1185, 1158, 1132, 1107, 1082,
  1058, 1034, 1011, 988, 966, 945, 924, 904, 885, 866, 848, 830, 813, 797, 781, 766,
  751, 738, 724, 712, 699, 688, 677, 667
]

private def certTertiaryTroughBandUpperSteps : List Nat := [
  657, 648, 639, 631, 624, 617, 610, 605, 599, 595, 591, 587, 584, 581, 579, 578,
  577, 577, 577, 577, 578, 579, 581, 583, 586, 590, 594, 599, 604, 609, 616, 623,
  630, 638, 646, 656, 665, 676, 687, 698, 710, 723, 736, 750, 765, 780, 796, 812,
  829, 847, 865, 884, 904, 924, 945, 967, 989, 1012, 1036, 1060, 1085, 1110, 1136, 1163,
  1190, 1218, 1246, 1275, 1304, 1333, 1363, 1394, 1425, 1455, 1487, 1518, 1549, 1581, 1612, 1644,
  1675, 1706, 1736, 1766, 1796, 1825, 1853, 1880, 1907, 1932, 1956, 1979, 2001, 2021, 2040, 2057,
  2073, 2087, 2099, 2109, 2117, 2123, 2127, 2128, 2126, 2122, 2115, 2107, 2097, 2085, 2072, 2056,
  2039, 2020, 1999, 1978, 1954, 1930, 1905, 1878, 1851, 1822, 1793, 1764, 1734, 1703, 1672, 1641,
  1609, 1578, 1546, 1515, 1483, 1452, 1421, 1390, 1360, 1330, 1300, 1271, 1242, 1214, 1186, 1159,
  1132, 1107, 1081, 1057, 1032, 1009, 986, 964, 943, 922, 902, 883, 864, 846, 828, 812,
  796, 780, 765, 751, 738, 725, 713, 701, 691, 680, 671, 662, 653, 645, 638, 632,
  626, 620, 615, 611, 608, 605, 602, 600, 599, 598, 598, 598, 599, 600, 602, 604,
  607, 610, 615, 619, 625, 630, 637
]

private def certTertiaryTroughBandOuterSteps : List Nat := [
  644, 652, 660, 669, 679, 689, 700, 711, 723, 736, 749, 764, 778, 794, 810, 827,
  844, 862, 881, 901, 921, 942, 964, 986, 1009, 1033, 1057, 1082, 1108, 1134, 1161, 1189,
  1217, 1246, 1276, 1306, 1336, 1367, 1398, 1430, 1462, 1494, 1527, 1560, 1592, 1625, 1658, 1690,
  1723, 1755, 1787, 1818, 1848, 1878, 1907, 1935, 1962, 1988, 2013, 2036, 2058, 2078, 2096, 2113,
  2128, 2141, 2152, 2161, 2168, 2172, 2174, 2172, 2168, 2162, 2154, 2143, 2131, 2116, 2100, 2082,
  2062, 2041, 2018, 1994, 1968, 1941, 1913, 1885, 1855, 1824, 1793, 1762, 1730, 1697, 1664, 1632,
  1599, 1566, 1533, 1500, 1468, 1435, 1403, 1372, 1341, 1310, 1280, 1250, 1221, 1193, 1165, 1138,
  1111, 1085, 1060, 1035, 1012, 988, 966, 944, 923, 903, 883, 864, 846, 829, 812, 796,
  781, 766, 752, 739, 726, 714, 703, 692, 682, 673, 664, 656, 649, 643, 636, 631,
  626, 622, 619, 616, 613, 612, 611, 610, 610, 611, 611, 613, 615, 618, 621, 625,
  630, 635, 641, 648, 655, 663, 671, 680, 690, 701, 712, 724, 736, 750, 763, 778,
  793, 809, 826, 844, 862, 881, 901, 921, 942, 964, 987, 1010, 1034, 1059, 1084, 1111,
  1138, 1165, 1194, 1223, 1252, 1282, 1313
]

private def certTertiaryTroughBandFinalSteps : List Nat := [
  1345, 1376, 1409, 1441, 1475, 1508, 1542, 1576, 1610, 1644, 1678, 1712, 1745, 1779, 1812, 1844,
  1876, 1907, 1937, 1967, 1995, 2022, 2048, 2072, 2095, 2116, 2135, 2153, 2168, 2182, 2193, 2202,
  2209, 2214, 2215, 2212, 2208, 2201, 2192, 2180, 2167, 2152, 2134, 2115, 2094, 2071, 2046, 2021,
  1994, 1965, 1936, 1905, 1874, 1842, 1810, 1776, 1743, 1709, 1675, 1641, 1606, 1572, 1538, 1504,
  1471, 1437, 1405, 1372, 1340, 1309, 1278, 1247, 1218, 1188, 1160, 1132, 1105, 1079, 1053, 1028,
  1004, 981, 958, 937, 915, 895, 875, 856, 838, 821, 804, 788, 773, 759, 745, 732,
  720, 708, 697, 687, 677, 668, 660, 653, 646, 640, 634, 629, 625, 621, 618, 616,
  615, 614, 613, 613, 614, 615, 617, 619, 622, 626, 630, 635, 640, 647, 654, 661,
  670, 679, 688, 699, 710, 722, 734, 747, 761, 776, 792, 808, 825, 842, 861, 880,
  900, 921, 942, 964, 987, 1011, 1036, 1061, 1087, 1114, 1142, 1170, 1199, 1229, 1259, 1290,
  1322, 1354, 1387, 1421, 1454, 1488, 1523, 1558, 1593, 1628, 1663, 1699, 1734, 1769, 1803, 1838,
  1871, 1904, 1936, 1968, 1998, 2027, 2055, 2082, 2107, 2130, 2152, 2172, 2190, 2205, 2219, 2230,
  2239, 2246, 2250, 2251, 2248, 2242, 2234, 2224
]
def certTertiaryTroughBandSteps : List Nat :=
  certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandCentralMidSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps ++ certTertiaryTroughBandOuterSteps ++ certTertiaryTroughBandFinalSteps

private theorem certTertiaryTroughBand_entry_valid :
    checkBandChain20D cert20DGlobal 4864444 5220082 certTertiaryTroughBandEntrySteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_entrymid_valid :
    checkBandChain20D cert20DGlobal 5220082 5343298 certTertiaryTroughBandEntryMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_initial_valid :
    checkBandChain20D cert20DGlobal 5343298 5683378 certTertiaryTroughBandInitialSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_initialmid_valid :
    checkBandChain20D cert20DGlobal 5683378 6062960 certTertiaryTroughBandInitialMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lower_valid :
    checkBandChain20D cert20DGlobal 6062960 6429938 certTertiaryTroughBandLowerSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lowermid_valid :
    checkBandChain20D cert20DGlobal 6429938 6815158 certTertiaryTroughBandLowerMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_central_valid :
    checkBandChain20D cert20DGlobal 6815158 7235242 certTertiaryTroughBandCentralSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_centralmid_valid :
    checkBandChain20D cert20DGlobal 7235242 7682398 certTertiaryTroughBandCentralMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_uppermid_valid :
    checkBandChain20D cert20DGlobal 7682398 8135622 certTertiaryTroughBandUpperMidSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_upper_valid :
    checkBandChain20D cert20DGlobal 8135622 8585706 certTertiaryTroughBandUpperSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_outer_valid :
    checkBandChain20D cert20DGlobal 8585706 9062514 certTertiaryTroughBandOuterSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_final_valid :
    checkBandChain20D cert20DGlobal 9062514 9624598 certTertiaryTroughBandFinalSteps = true :=
  checkBandChain20D_of_fast (by decide +kernel)
theorem certTertiaryTroughBand_valid :
    checkBandChain20D cert20DGlobal certTertiaryTroughBandStart certTertiaryTroughBandEnd certTertiaryTroughBandSteps = true :=
  (checkBandChain20D_append cert20DGlobal 4864444 9062514 9624598
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandCentralMidSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps ++ certTertiaryTroughBandOuterSteps) certTertiaryTroughBandFinalSteps
    (checkBandChain20D_append cert20DGlobal 4864444 8585706 9062514
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandCentralMidSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps) certTertiaryTroughBandOuterSteps
    (checkBandChain20D_append cert20DGlobal 4864444 8135622 8585706
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandCentralMidSteps ++ certTertiaryTroughBandUpperMidSteps) certTertiaryTroughBandUpperSteps
    (checkBandChain20D_append cert20DGlobal 4864444 7682398 8135622
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandCentralMidSteps) certTertiaryTroughBandUpperMidSteps
    (checkBandChain20D_append cert20DGlobal 4864444 7235242 7682398
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps) certTertiaryTroughBandCentralMidSteps
    (checkBandChain20D_append cert20DGlobal 4864444 6815158 7235242
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps) certTertiaryTroughBandCentralSteps
    (checkBandChain20D_append cert20DGlobal 4864444 6429938 6815158
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps ++ certTertiaryTroughBandLowerSteps) certTertiaryTroughBandLowerMidSteps
    (checkBandChain20D_append cert20DGlobal 4864444 6062960 6429938
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandInitialMidSteps) certTertiaryTroughBandLowerSteps
    (checkBandChain20D_append cert20DGlobal 4864444 5683378 6062960
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps ++ certTertiaryTroughBandInitialSteps) certTertiaryTroughBandInitialMidSteps
    (checkBandChain20D_append cert20DGlobal 4864444 5343298 5683378
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandEntryMidSteps) certTertiaryTroughBandInitialSteps
    (checkBandChain20D_append cert20DGlobal 4864444 5220082 5343298
    (certTertiaryTroughBandEntrySteps) certTertiaryTroughBandEntryMidSteps
    certTertiaryTroughBand_entry_valid certTertiaryTroughBand_entrymid_valid) certTertiaryTroughBand_initial_valid) certTertiaryTroughBand_initialmid_valid) certTertiaryTroughBand_lower_valid) certTertiaryTroughBand_lowermid_valid) certTertiaryTroughBand_central_valid) certTertiaryTroughBand_centralmid_valid) certTertiaryTroughBand_uppermid_valid) certTertiaryTroughBand_upper_valid) certTertiaryTroughBand_outer_valid) certTertiaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity20D
