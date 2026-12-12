import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateQuaternaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
quaternary spectral trough `[2663632 / 65536, 5430566 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certQuaternaryTroughBandStart : Nat := 2663632

def certQuaternaryTroughBandEnd : Nat := 5430566

private def certQuaternaryTroughBandEntrySteps : List Nat := [
  1682, 1683, 1682, 1681, 1679, 1676, 1673, 1668, 1663, 1657, 1650, 1643, 1635, 1626, 1617, 1607,
  1597, 1586, 1575, 1563, 1551, 1538, 1525, 1512, 1498, 1485, 1471, 1457, 1442, 1428, 1414, 1399,
  1385, 1370, 1356, 1341, 1327, 1313, 1298, 1285, 1271, 1257, 1244, 1231, 1218, 1205, 1193, 1181,
  1169, 1157, 1146, 1135, 1125, 1115, 1105, 1095, 1086, 1078, 1069, 1061, 1054, 1047, 1040, 1034,
  1028, 1022, 1017, 1013, 1008, 1005, 1001, 998, 996, 994, 992, 991, 990, 989, 989, 990,
  991, 991, 993, 994, 997, 999, 1002, 1005, 1009, 1013, 1018, 1023, 1028, 1034, 1040, 1047
]

private def certQuaternaryTroughBandInitialSteps : List Nat := [
  1054, 1061, 1069, 1077, 1085, 1094, 1103, 1112, 1122, 1132, 1142, 1153, 1163, 1175, 1186, 1198,
  1210, 1222, 1234, 1246, 1259, 1272, 1285, 1298, 1311, 1325, 1338, 1352, 1365, 1378, 1392, 1405,
  1419, 1432, 1445, 1459, 1472, 1484, 1497, 1509, 1522, 1534, 1545, 1557, 1568, 1578, 1589, 1599,
  1608, 1618, 1626, 1635, 1643, 1650, 1657, 1663, 1669, 1675, 1680, 1684, 1688, 1692, 1694, 1697,
  1698, 1699, 1700, 1700, 1699, 1698, 1697, 1695, 1693, 1691, 1688, 1685, 1682, 1678, 1674, 1670,
  1665, 1660, 1656, 1651, 1645, 1640, 1635, 1629, 1624, 1618, 1613, 1607, 1602, 1596, 1591, 1586,
  1580
]

private def certQuaternaryTroughBandLowerSteps : List Nat := [
  1575, 1570, 1565, 1560, 1556, 1551, 1547, 1543, 1539, 1536, 1532, 1529, 1526, 1523, 1521, 1519,
  1516, 1515, 1513, 1512, 1511, 1510, 1509, 1509, 1509, 1509, 1509, 1509, 1510, 1511, 1512, 1514,
  1515, 1517, 1518, 1520, 1522, 1524, 1527, 1529, 1532, 1534, 1537, 1540, 1543, 1546, 1549, 1552,
  1556, 1559, 1562, 1565, 1569, 1572, 1575, 1578, 1581, 1584, 1587, 1590, 1593, 1596, 1599, 1601,
  1604, 1606, 1609, 1611, 1613, 1615, 1617, 1619, 1621, 1622, 1624, 1625, 1626, 1627, 1628, 1629,
  1630, 1631, 1632, 1633, 1633, 1634, 1635, 1635, 1636, 1637, 1638, 1638, 1639, 1640, 1641, 1643,
  1644
]

private def certQuaternaryTroughBandLowerMidSteps : List Nat := [
  1645, 1647, 1648, 1650, 1652, 1654, 1656, 1658, 1661, 1664, 1667, 1670, 1674, 1677, 1681, 1685,
  1690, 1695, 1700, 1705, 1710, 1716, 1722, 1728, 1735, 1742, 1749, 1756, 1763, 1771, 1779, 1787,
  1795, 1803, 1812, 1820, 1829, 1837, 1846, 1855, 1864, 1872, 1881, 1890, 1898, 1906, 1914, 1922,
  1930, 1937, 1944, 1951, 1957, 1963, 1968, 1973, 1977, 1981, 1985, 1987, 1989, 1990, 1990, 1989,
  1988, 1986, 1984, 1981, 1977, 1972, 1967, 1961, 1955, 1948, 1940, 1932, 1923, 1913, 1903, 1893,
  1882, 1871, 1860, 1848, 1836, 1824, 1811, 1799, 1786, 1773, 1760, 1748, 1735, 1723, 1710, 1698,
  1686
]

private def certQuaternaryTroughBandCentralSteps : List Nat := [
  1675, 1663, 1653, 1642, 1632, 1622, 1613, 1605, 1597, 1590, 1583, 1577, 1571, 1567, 1563, 1560,
  1557, 1556, 1555, 1555, 1556, 1557, 1559, 1562, 1565, 1570, 1575, 1581, 1588, 1597, 1606, 1616,
  1626, 1638, 1651, 1665, 1679, 1694, 1711, 1728, 1746, 1764, 1784, 1804, 1825, 1847, 1869, 1892,
  1915, 1938, 1963, 1987, 2012, 2036, 2061, 2086, 2111, 2135, 2160, 2184, 2207, 2230, 2252, 2273,
  2293, 2312, 2330, 2347, 2362, 2376, 2388, 2399, 2408, 2414, 2419, 2421, 2420, 2417, 2412, 2405,
  2396, 2385, 2372, 2357, 2341, 2323, 2303, 2282, 2260, 2236, 2211, 2186, 2159, 2131, 2103, 2074
]

private def certQuaternaryTroughBandUpperMidSteps : List Nat := [
  2045, 2016, 1986, 1957, 1927, 1898, 1869, 1840, 1812, 1784, 1757, 1731, 1705, 1681, 1657, 1635,
  1613, 1592, 1573, 1555, 1538, 1522, 1508, 1495, 1483, 1473, 1464, 1457, 1451, 1447, 1444, 1443,
  1443, 1444, 1446, 1449, 1454, 1461, 1470, 1480, 1491, 1504, 1519, 1536, 1554, 1574, 1595, 1618,
  1643, 1669, 1697, 1726, 1757, 1789, 1822, 1857, 1893, 1931, 1969, 2009, 2049, 2091, 2132, 2175,
  2218, 2261, 2304, 2347, 2390, 2431, 2473, 2513, 2552, 2589, 2624, 2658, 2689, 2717, 2743, 2765,
  2785, 2801, 2813, 2822, 2824, 2821, 2814, 2803, 2788, 2770, 2748, 2722, 2694, 2662, 2627, 2590,
  2551
]

private def certQuaternaryTroughBandUpperSteps : List Nat := [
  2510, 2467, 2422, 2377, 2330, 2283, 2235, 2187, 2139, 2091, 2043, 1996, 1950, 1905, 1861, 1818,
  1776, 1736, 1697, 1660, 1625, 1591, 1559, 1529, 1500, 1474, 1449, 1427, 1406, 1388, 1371, 1357,
  1345, 1335, 1327, 1321, 1317, 1316, 1316, 1317, 1320, 1325, 1333, 1342, 1354, 1369, 1385, 1404,
  1425, 1448, 1474, 1502, 1532, 1565, 1600, 1637, 1677, 1719, 1763, 1809, 1857, 1907, 1960, 2014,
  2070, 2127, 2186, 2246, 2307, 2369, 2432, 2495, 2557, 2619, 2681, 2741, 2799, 2856, 2909, 2960,
  3007, 3051, 3090, 3124, 3152, 3175, 3193, 3204, 3203, 3195, 3181, 3160, 3133, 3101, 3064, 3021,
  2974
]

private def certQuaternaryTroughBandFinalSteps : List Nat := [
  2922, 2867, 2809, 2748, 2685, 2620, 2553, 2486, 2418, 2351, 2283, 2216, 2150, 2085, 2022, 1960,
  1899, 1841, 1785, 1731, 1679, 1630, 1583, 1538, 1496, 1457, 1420, 1386, 1354, 1325, 1299, 1275,
  1254, 1235, 1219, 1206, 1195, 1187, 1182, 1180, 1180, 1180, 1183, 1189, 1198, 1209, 1223, 1240,
  1259, 1281, 1307, 1335, 1366, 1400, 1437, 1477, 1520, 1566, 1615, 1667, 1722, 1780, 1841, 1905,
  1971, 2041, 2113, 2187, 2264, 2343, 2423, 2505, 2587, 2671, 2754, 2837, 2919, 2999, 3077, 3152,
  3224, 3290, 3351, 3406, 3455, 3495, 3528, 3552, 3567, 3564, 3551, 3529, 3498, 3458, 3410, 3355,
  3293
]
def certQuaternaryTroughBandSteps : List Nat :=
  certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps ++ certQuaternaryTroughBandUpperMidSteps ++ certQuaternaryTroughBandUpperSteps ++ certQuaternaryTroughBandFinalSteps

private theorem certQuaternaryTroughBand_entry_valid :
    checkBandChain18D cert18DGlobal 2663632 2905154 certQuaternaryTroughBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_initial_valid :
    checkBandChain18D cert18DGlobal 2905154 3193656 certQuaternaryTroughBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_lower_valid :
    checkBandChain18D cert18DGlobal 3193656 3498370 certQuaternaryTroughBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 3498370 3852700 certQuaternaryTroughBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_central_valid :
    checkBandChain18D cert18DGlobal 3852700 4225866 certQuaternaryTroughBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 4225866 4614894 certQuaternaryTroughBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_upper_valid :
    checkBandChain18D cert18DGlobal 4614894 5016606 certQuaternaryTroughBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certQuaternaryTroughBand_final_valid :
    checkBandChain18D cert18DGlobal 5016606 5430566 certQuaternaryTroughBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certQuaternaryTroughBand_valid :
    checkBandChain18D cert18DGlobal certQuaternaryTroughBandStart certQuaternaryTroughBandEnd certQuaternaryTroughBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 2663632 5016606 5430566
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps ++ certQuaternaryTroughBandUpperMidSteps ++ certQuaternaryTroughBandUpperSteps) certQuaternaryTroughBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 2663632 4614894 5016606
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps ++ certQuaternaryTroughBandUpperMidSteps) certQuaternaryTroughBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 2663632 4225866 4614894
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps ++ certQuaternaryTroughBandCentralSteps) certQuaternaryTroughBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 2663632 3852700 4225866
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandLowerSteps ++ certQuaternaryTroughBandLowerMidSteps) certQuaternaryTroughBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 2663632 3498370 3852700
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandInitialSteps ++ certQuaternaryTroughBandLowerSteps) certQuaternaryTroughBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 2663632 3193656 3498370
    (certQuaternaryTroughBandEntrySteps ++ certQuaternaryTroughBandInitialSteps) certQuaternaryTroughBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 2663632 2905154 3193656
    (certQuaternaryTroughBandEntrySteps) certQuaternaryTroughBandInitialSteps
    certQuaternaryTroughBand_entry_valid certQuaternaryTroughBand_initial_valid) certQuaternaryTroughBand_lower_valid) certQuaternaryTroughBand_lowermid_valid) certQuaternaryTroughBand_central_valid) certQuaternaryTroughBand_uppermid_valid) certQuaternaryTroughBand_upper_valid) certQuaternaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity18D
