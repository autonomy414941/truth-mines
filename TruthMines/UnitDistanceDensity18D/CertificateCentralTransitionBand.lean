import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateCentralTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
central Hankel asymptotic transition region `[46776318 / 65536, 58727862 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certCentralTransitionBandStart : Nat := 46776318

def certCentralTransitionBandEnd : Nat := 58727862

private def certCentralTransitionBandEntrySteps : List Nat := [
  1429, 1206, 1113, 1113, 1153, 1324, 1628, 2087, 2739, 3642, 4872, 6527, 8719, 11552, 15041, 18943,
  22448, 22773, 19420, 15510, 11944, 9024, 6753, 5036, 3759, 2820, 2142, 1663, 1342, 1158, 1102, 1103,
  1183, 1393, 1741, 2255, 2979, 3977, 5334, 7155, 9557, 12629, 16335, 20282, 23405, 21923, 18184, 14283,
  10892, 8181, 6102, 4542, 3388, 2547, 1943, 1523, 1253, 1114, 1109, 1109, 1238, 1499, 1907, 2496,
  3320, 4450, 5982, 8029, 10707, 14078, 18000, 21840, 23676, 20602, 16611, 12831, 9691, 7238, 5380, 3999,
  2985, 2250, 1731, 1379, 1167, 1086, 1086, 1141, 1328, 1651, 2135, 2824, 3779, 5085, 6847, 9188
]

private def certCentralTransitionBandInitialSteps : List Nat := [
  12213, 15920, 19983, 23404, 22580, 18834, 14806, 11274, 8447, 6280, 4657, 3461, 2589, 1965, 1531, 1250,
  1101, 1087, 1087, 1210, 1463, 1864, 2447, 3265, 4391, 5924, 7980, 10684, 14107, 18117, 22072, 23955,
  20785, 16693, 12844, 9664, 7192, 5328, 3947, 2937, 2208, 1694, 1348, 1142, 1067, 1067, 1130, 1324,
  1656, 2153, 2860, 3843, 5188, 7009, 9432, 12566, 16399, 20554, 23923, 22465, 18520, 14438, 10928, 8148,
  6034, 4460, 3305, 2468, 1872, 1461, 1200, 1072, 1072, 1080, 1223, 1500, 1929, 2550, 3420, 4619,
  6252, 8445, 11323, 14943, 19105, 23002, 23733, 20138, 15934, 12142, 9077, 6722, 4962, 3666, 2723, 2048,
  1577
]

private def certCentralTransitionBandLowerSteps : List Nat := [
  1267, 1092, 1051, 1051, 1148, 1376, 1748, 2296, 3072, 4149, 5623, 7617, 10264, 13661, 17730, 21912,
  24614, 21529, 17314, 13294, 9967, 7385, 5445, 4013, 2970, 2220, 1691, 1336, 1122, 1039, 1040, 1096,
  1285, 1612, 2105, 2809, 3792, 5145, 6985, 9447, 12651, 16595, 20896, 24381, 22709, 18585, 14389, 10824,
  8026, 5913, 4350, 3209, 2386, 1804, 1405, 1156, 1039, 1039, 1060, 1216, 1507, 1955, 2603, 3512,
  4769, 6487, 8800, 11841, 15657, 19990, 23871, 23631, 19671, 15355, 11587, 8598, 6331, 4649, 3421, 2534,
  1903, 1469, 1190, 1045, 1037, 1037, 1166, 1429, 1844, 2449, 3304, 4490, 6117, 8318, 11235, 14944,
  19272
]

private def certCentralTransitionBandLowerMidSteps : List Nat := [
  23402, 24293, 20511, 16118, 12194, 9052, 6660, 4884, 3586, 2648, 1980, 1518, 1216, 1051, 1022, 1021,
  1130, 1373, 1764, 2339, 3154, 4290, 5853, 7976, 10805, 14453, 18778, 23076, 24780, 21132, 16677, 12631,
  9372, 6886, 5041, 3693, 2720, 2027, 1547, 1231, 1055, 1014, 1014, 1113, 1346, 1727, 2290, 3092,
  4212, 5757, 7862, 10675, 14304, 18649, 23028, 25009, 21379, 16875, 12771, 9464, 6944, 5076, 3712, 2730,
  2031, 1546, 1228, 1050, 1008, 1008, 1107, 1340, 1722, 2287, 3093, 4220, 5777, 7901, 10744, 14416,
  18813, 23229, 25081, 21354, 16800, 12682, 9378, 6868, 5013, 3661, 2689, 1999, 1522, 1212, 1040, 1007,
  1007
]

private def certCentralTransitionBandCentralSteps : List Nat := [
  1115, 1359, 1754, 2337, 3168, 4331, 5938, 8131, 11066, 14845, 19332, 23726, 24939, 20991, 16395, 12319,
  9083, 6638, 4836, 3528, 2590, 1927, 1472, 1179, 1026, 1012, 1012, 1141, 1407, 1830, 2451, 3334,
  4568, 6273, 8597, 11697, 15657, 20260, 24518, 24471, 20208, 15609, 11654, 8559, 6239, 4539, 3310, 2431,
  1814, 1395, 1133, 1009, 1009, 1029, 1190, 1492, 1960, 2642, 3607, 4954, 6812, 9339, 12686, 16895,
  21596, 25491, 23525, 18951, 14436, 10697, 7821, 5687, 4133, 3014, 2219, 1666, 1298, 1080, 1001, 1001,
  1069, 1276, 1632, 2169, 2943, 4035, 5555, 7646, 10472, 14169, 18678, 23351, 25779, 21968, 17219, 12927
]

private def certCentralTransitionBandUpperMidSteps : List Nat := [
  9503, 6918, 5019, 3645, 2663, 1971, 1497, 1193, 1033, 1018, 1018, 1150, 1425, 1862, 2507, 3426,
  4716, 6504, 8950, 12218, 16383, 21163, 25378, 24249, 19663, 15001, 11104, 8102, 5876, 4257, 3095, 2272,
  1700, 1319, 1094, 1011, 1011, 1080, 1293, 1658, 2212, 3010, 4139, 5715, 7887, 10827, 14669, 19325,
  24036, 25733, 21605, 16765, 12501, 9146, 6634, 4800, 3479, 2539, 1882, 1438, 1162, 1031, 1032, 1054,
  1227, 1549, 2050, 2782, 3822, 5281, 7302, 10057, 13703, 18260, 23148, 26471, 22729, 17826, 13348, 9774,
  7086, 5118, 3701, 2693, 1988, 1508, 1205, 1053, 1053, 1058, 1217, 1529, 2019, 2739, 3767, 5212,
  7219
]

private def certCentralTransitionBandUpperSteps : List Nat := [
  9963, 13608, 18167, 23114, 26662, 22929, 17979, 13448, 9835, 7120, 5136, 3710, 2697, 1990, 1511, 1210,
  1064, 1064, 1078, 1250, 1579, 2093, 2847, 3924, 5438, 7540, 10412, 14212, 18914, 23866, 26460, 22366,
  17359, 12909, 9408, 6795, 4895, 3534, 2572, 1904, 1456, 1185, 1071, 1071, 1122, 1332, 1707, 2283,
  3122, 4316, 5992, 8314, 11469, 15590, 20528, 25296, 25597, 20935, 15958, 11756, 8524, 6141, 4419, 3193,
  2333, 1742, 1358, 1143, 1092, 1092, 1212, 1493, 1955, 2647, 3645, 5057, 7032, 9751, 13394, 18006,
  23116, 27052, 23440, 18344, 13672, 9958, 7180, 5160, 3715, 2696, 1990, 1519, 1234, 1116, 1116, 1174,
  1400
]

private def certCentralTransitionBandFinalSteps : List Nat := [
  1802, 2419, 3319, 4602, 6406, 8906, 12295, 16684, 21806, 26371, 24882, 19870, 14940, 10917, 7876, 5656,
  4064, 2939, 2158, 1632, 1305, 1152, 1152, 1181, 1385, 1768, 2365, 3241, 4495, 6262, 8720, 12063,
  16420, 21566, 26283, 25250, 20233, 15225, 11120, 8015, 5749, 4127, 2982, 2188, 1656, 1328, 1180, 1180,
  1220, 1442, 1849, 2482, 3410, 4737, 6609, 9209, 12734, 17288, 22535, 26997, 24535, 19338, 14423, 10484,
  7536, 5398, 3875, 2805, 2070, 1586, 1303, 1205, 1205, 1304, 1588, 2074, 2812, 3885, 5414, 7563,
  10529, 14498, 19460, 24709, 27064, 22530, 17241, 12670, 9143, 6550, 4688, 3373, 2459, 1843, 1456, 1265,
  1265
]
def certCentralTransitionBandSteps : List Nat :=
  certCentralTransitionBandEntrySteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps ++ certCentralTransitionBandUpperMidSteps ++ certCentralTransitionBandUpperSteps ++ certCentralTransitionBandFinalSteps

private theorem certCentralTransitionBand_entry_valid :
    checkBandChain18D cert18DGlobal 46776318 48089596 certCentralTransitionBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_initial_valid :
    checkBandChain18D cert18DGlobal 48089596 49660510 certCentralTransitionBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_lower_valid :
    checkBandChain18D cert18DGlobal 49660510 51054436 certCentralTransitionBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 51054436 52552066 certCentralTransitionBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_central_valid :
    checkBandChain18D cert18DGlobal 52552066 54128610 certCentralTransitionBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 54128610 55482730 certCentralTransitionBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_upper_valid :
    checkBandChain18D cert18DGlobal 55482730 57086276 certCentralTransitionBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certCentralTransitionBand_final_valid :
    checkBandChain18D cert18DGlobal 57086276 58727862 certCentralTransitionBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certCentralTransitionBand_valid :
    checkBandChain18D cert18DGlobal certCentralTransitionBandStart certCentralTransitionBandEnd certCentralTransitionBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 46776318 57086276 58727862
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps ++ certCentralTransitionBandUpperMidSteps ++ certCentralTransitionBandUpperSteps) certCentralTransitionBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 46776318 55482730 57086276
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps ++ certCentralTransitionBandUpperMidSteps) certCentralTransitionBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 46776318 54128610 55482730
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps ++ certCentralTransitionBandCentralSteps) certCentralTransitionBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 46776318 52552066 54128610
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandLowerSteps ++ certCentralTransitionBandLowerMidSteps) certCentralTransitionBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 46776318 51054436 52552066
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandInitialSteps ++ certCentralTransitionBandLowerSteps) certCentralTransitionBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 46776318 49660510 51054436
    (certCentralTransitionBandEntrySteps ++ certCentralTransitionBandInitialSteps) certCentralTransitionBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 46776318 48089596 49660510
    (certCentralTransitionBandEntrySteps) certCentralTransitionBandInitialSteps
    certCentralTransitionBand_entry_valid certCentralTransitionBand_initial_valid) certCentralTransitionBand_lower_valid) certCentralTransitionBand_lowermid_valid) certCentralTransitionBand_central_valid) certCentralTransitionBand_uppermid_valid) certCentralTransitionBand_upper_valid) certCentralTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity18D
