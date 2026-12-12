import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateCentralResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
central hypermetric resonance region `[12986196 / 65536, 20023660 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certCentralResonanceBandStart : Nat := 12986196

def certCentralResonanceBandEnd : Nat := 20023660

private def certCentralResonanceBandEntrySteps : List Nat := [
  1732, 1581, 1454, 1350, 1268, 1207, 1166, 1146, 1146, 1146, 1167, 1207, 1269, 1351, 1456, 1583,
  1736, 1916, 2125, 2365, 2640, 2952, 3303, 3695, 4129, 4605, 5121, 5670, 6244, 6826, 7397, 7930,
  8393, 8752, 8977, 8932, 8679, 8296, 7816, 7271, 6693, 6108, 5536, 4989, 4479, 4009, 3582, 3199,
  2857, 2554, 2289, 2058, 1860, 1691, 1549, 1433, 1342, 1274, 1228, 1205, 1204, 1204, 1226, 1271,
  1338, 1429, 1544, 1685, 1854, 2052, 2284, 2551, 2856, 3202, 3592, 4027, 4507, 5032, 5596, 6191,
  6803, 7410, 7986, 8498, 8907, 9179, 9197, 8954, 8566, 8068, 7499, 6893, 6277, 5675, 5102, 4567
]

private def certCentralResonanceBandInitialSteps : List Nat := [
  4077, 3633, 3235, 2883, 2572, 2302, 2068, 1868, 1699, 1560, 1447, 1361, 1301, 1264, 1252, 1252,
  1265, 1303, 1366, 1453, 1567, 1709, 1880, 2084, 2322, 2598, 2915, 3276, 3684, 4141, 4647, 5200,
  5795, 6422, 7065, 7700, 8296, 8814, 9215, 9458, 9370, 9060, 8608, 8053, 7435, 6791, 6148, 5529,
  4947, 4410, 3922, 3485, 3096, 2754, 2455, 2198, 1977, 1792, 1638, 1514, 1419, 1351, 1310, 1295,
  1295, 1308, 1347, 1413, 1506, 1628, 1780, 1964, 2183, 2440, 2739, 3082, 3474, 3916, 4411, 4959,
  5555, 6194, 6861, 7534, 8185, 8776, 9262, 9598, 9678, 9422, 8998, 8448, 7817, 7147, 6471, 5814,
  5194
]

private def certCentralResonanceBandLowerSteps : List Nat := [
  4622, 4101, 3634, 3220, 2856, 2540, 2267, 2035, 1839, 1679, 1550, 1452, 1382, 1342, 1330, 1331,
  1348, 1394, 1469, 1574, 1709, 1878, 2082, 2324, 2608, 2938, 3317, 3749, 4237, 4781, 5380, 6028,
  6717, 7423, 8119, 8767, 9322, 9733, 9946, 9732, 9327, 8776, 8129, 7431, 6723, 6031, 5378, 4774,
  4225, 3734, 3300, 2919, 2589, 2305, 2065, 1864, 1699, 1568, 1470, 1403, 1366, 1360, 1360, 1385,
  1441, 1528, 1646, 1799, 1987, 2214, 2483, 2799, 3165, 3585, 4064, 4602, 5200, 5855, 6556, 7288,
  8023, 8725, 9346, 9833, 10133, 10030, 9654, 9109, 8449, 7727, 6986, 6260, 5571, 4935, 4357, 3841,
  3384
]

private def certCentralResonanceBandLowerMidSteps : List Nat := [
  2986, 2641, 2345, 2095, 1887, 1718, 1584, 1485, 1418, 1384, 1382, 1382, 1414, 1477, 1574, 1705,
  1872, 2077, 2325, 2619, 2963, 3362, 3820, 4340, 4925, 5573, 6277, 7025, 7794, 8551, 9248, 9832,
  10241, 10346, 10037, 9528, 8876, 8138, 7367, 6602, 5872, 5193, 4576, 4024, 3536, 3109, 2741, 2426,
  2159, 1938, 1757, 1614, 1508, 1436, 1398, 1395, 1395, 1426, 1492, 1592, 1728, 1902, 2117, 2376,
  2685, 3047, 3467, 3951, 4501, 5119, 5803, 6546, 7332, 8134, 8913, 9615, 10179, 10541, 10479, 10076,
  9481, 8759, 7970, 7165, 6382, 5645, 4970, 4361, 3823, 3350, 2941, 2591, 2293, 2045, 1841, 1678,
  1554
]

private def certCentralResonanceBandCentralSteps : List Nat := [
  1466, 1414, 1398, 1398, 1419, 1475, 1567, 1696, 1864, 2074, 2330, 2635, 2996, 3418, 3905, 4461,
  5090, 5790, 6553, 7366, 8200, 9015, 9756, 10356, 10745, 10692, 10269, 9646, 8889, 8065, 7229, 6418,
  5659, 4966, 4345, 3797, 3319, 2907, 2555, 2258, 2011, 1810, 1652, 1532, 1451, 1407, 1400, 1400,
  1431, 1499, 1604, 1749, 1935, 2166, 2446, 2781, 3175, 3634, 4165, 4770, 5454, 6209, 7027, 7886,
  8751, 9571, 10279, 10800, 11015, 10685, 10114, 9372, 8534, 7663, 6807, 5999, 5257, 4590, 4000, 3486,
  3041, 2662, 2342, 2075, 1857, 1684, 1553, 1461, 1407, 1392, 1393, 1417, 1479, 1580, 1722, 1906
]

private def certCentralResonanceBandUpperMidSteps : List Nat := [
  2136, 2417, 2753, 3151, 3617, 4157, 4775, 5474, 6251, 7095, 7985, 8884, 9738, 10474, 11013, 11213,
  10852, 10241, 9457, 8579, 7675, 6792, 5964, 5209, 4533, 3939, 3422, 2979, 2602, 2285, 2022, 1810,
  1643, 1518, 1433, 1388, 1383, 1383, 1418, 1492, 1607, 1763, 1964, 2214, 2518, 2882, 3312, 3815,
  4397, 5063, 5813, 6643, 7538, 8470, 9392, 10239, 10929, 11375, 11281, 10771, 10035, 9162, 8229, 7299,
  6413, 5598, 4864, 4216, 3652, 3166, 2752, 2404, 2114, 1878, 1690, 1546, 1444, 1383, 1362, 1363,
  1383, 1444, 1546, 1690, 1878, 2116, 2407, 2758, 3175, 3666, 4238, 4896, 5643, 6477, 7385, 8344,
  9308
]

private def certCentralResonanceBandUpperSteps : List Nat := [
  10214, 10977, 11504, 11548, 11068, 10337, 9446, 8484, 7518, 6595, 5744, 4979, 4304, 3717, 3212, 2783,
  2422, 2123, 1878, 1683, 1534, 1428, 1363, 1340, 1340, 1359, 1418, 1519, 1663, 1853, 2093, 2387,
  2743, 3167, 3668, 4252, 4927, 5695, 6554, 7493, 8484, 9482, 10418, 11200, 11730, 11714, 11185, 10402,
  9464, 8463, 7468, 6525, 5662, 4891, 4215, 3629, 3128, 2703, 2348, 2054, 1816, 1627, 1485, 1386,
  1329, 1313, 1313, 1340, 1409, 1520, 1675, 1877, 2131, 2443, 2819, 3268, 3797, 4415, 5128, 5940,
  6846, 7830, 8862, 9886, 10823, 11577, 12031, 11773, 11123, 10243, 9237, 8196, 7184, 6242, 5390, 4636,
  3981
]

private def certCentralResonanceBandFinalSteps : List Nat := [
  3417, 2939, 2536, 2201, 1927, 1707, 1536, 1410, 1327, 1287, 1287, 1289, 1333, 1420, 1550, 1726,
  1952, 2233, 2576, 2988, 3479, 4057, 4731, 5506, 6383, 7355, 8399, 9471, 10502, 11396, 12037, 12172,
  11651, 10836, 9841, 8771, 7707, 6701, 5784, 4968, 4255, 3641, 3119, 2678, 2311, 2008, 1764, 1571,
  1425, 1323, 1264, 1247, 1248, 1274, 1343, 1454, 1611, 1816, 2074, 2392, 2778, 3240, 3788, 4431,
  5178, 6032, 6990, 8037, 9138, 10232, 11228, 12011, 12458, 12061, 11308, 10328, 9237, 8130, 7071, 6098,
  5229, 4469, 3813, 3255, 2783, 2390, 2065, 1801, 1591, 1430, 1314, 1241, 1210, 1210, 1222, 1277,
  1375
]
def certCentralResonanceBandSteps : List Nat :=
  certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps ++ certCentralResonanceBandFinalSteps

private theorem certCentralResonanceBand_entry_valid :
    checkBandChain18D cert18DGlobal 12986196 13768516 certCentralResonanceBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_initial_valid :
    checkBandChain18D cert18DGlobal 13768516 14586326 certCentralResonanceBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lower_valid :
    checkBandChain18D cert18DGlobal 14586326 15441348 certCentralResonanceBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 15441348 16297672 certCentralResonanceBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_central_valid :
    checkBandChain18D cert18DGlobal 16297672 17149450 certCentralResonanceBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 17149450 18093574 certCentralResonanceBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_upper_valid :
    checkBandChain18D cert18DGlobal 18093574 19148350 certCentralResonanceBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_final_valid :
    checkBandChain18D cert18DGlobal 19148350 20023660 certCentralResonanceBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certCentralResonanceBand_valid :
    checkBandChain18D cert18DGlobal certCentralResonanceBandStart certCentralResonanceBandEnd certCentralResonanceBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 12986196 19148350 20023660
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps) certCentralResonanceBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 12986196 18093574 19148350
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps) certCentralResonanceBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 12986196 17149450 18093574
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps) certCentralResonanceBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 12986196 16297672 17149450
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps) certCentralResonanceBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 12986196 15441348 16297672
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps) certCentralResonanceBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 12986196 14586326 15441348
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps) certCentralResonanceBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 12986196 13768516 14586326
    (certCentralResonanceBandEntrySteps) certCentralResonanceBandInitialSteps
    certCentralResonanceBand_entry_valid certCentralResonanceBand_initial_valid) certCentralResonanceBand_lower_valid) certCentralResonanceBand_lowermid_valid) certCentralResonanceBand_central_valid) certCentralResonanceBand_uppermid_valid) certCentralResonanceBand_upper_valid) certCentralResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity18D
