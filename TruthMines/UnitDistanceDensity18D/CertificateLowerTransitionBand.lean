import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateLowerTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower Hankel asymptotic transition region `[36021562 / 65536, 46776318 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certLowerTransitionBandStart : Nat := 36021562

def certLowerTransitionBandEnd : Nat := 46776318

private def certLowerTransitionBandEntrySteps : List Nat := [
  6291, 4917, 3838, 3001, 2358, 1871, 1507, 1246, 1072, 977, 962, 963, 1029, 1173, 1401, 1725,
  2165, 2749, 3513, 4501, 5767, 7368, 9349, 11716, 14374, 17028, 19104, 18906, 16731, 14054, 11417, 9088,
  7149, 5588, 4356, 3397, 2658, 2096, 1674, 1366, 1155, 1027, 981, 981, 1020, 1141, 1346, 1645,
  2057, 2608, 3333, 4276, 5489, 7031, 8954, 11278, 13933, 16668, 18949, 19337, 17286, 14602, 11893, 9474,
  7449, 5816, 4527, 3524, 2752, 2165, 1725, 1405, 1184, 1051, 1003, 1003, 1043, 1167, 1379, 1689,
  2116, 2688, 3442, 4423, 5687, 7294, 9295, 11704, 14432, 17186, 19371, 19227, 16976, 14208, 11496, 9113
]

private def certLowerTransitionBandInitialSteps : List Nat := [
  7140, 5561, 4320, 3359, 2623, 2066, 1652, 1356, 1157, 1047, 1026, 1026, 1096, 1254, 1505, 1863,
  2352, 3003, 3858, 4969, 6395, 8198, 10417, 13032, 15869, 18490, 20075, 18347, 15700, 12866, 10268, 8069,
  6287, 4880, 3785, 2944, 2306, 1829, 1481, 1242, 1096, 1042, 1042, 1081, 1212, 1435, 1764, 2218,
  2829, 3635, 4692, 6053, 7784, 9936, 12509, 15371, 18141, 20106, 18949, 16367, 13477, 10776, 8469, 6593,
  5110, 3956, 3070, 2398, 1896, 1530, 1276, 1121, 1060, 1060, 1096, 1226, 1452, 1786, 2250, 2874,
  3700, 4780, 6177, 7955, 10165, 12802, 15718, 18496, 20377, 18851, 16156, 13225, 10528, 8247, 6404, 4952,
  3828
]

private def certLowerTransitionBandLowerSteps : List Nat := [
  2969, 2319, 1837, 1489, 1252, 1115, 1075, 1075, 1135, 1291, 1548, 1921, 2434, 3123, 4033, 5221,
  6753, 8695, 11086, 13885, 16863, 19467, 20244, 18066, 15162, 12240, 9656, 7520, 5817, 4488, 3467, 2691,
  2110, 1684, 1384, 1191, 1098, 1098, 1106, 1217, 1427, 1747, 2198, 2810, 3626, 4699, 6093, 7878,
  10110, 12793, 15788, 18675, 20666, 19148, 16366, 13347, 10584, 8258, 6388, 4923, 3794, 2934, 2288, 1812,
  1473, 1247, 1125, 1106, 1106, 1192, 1380, 1677, 2101, 2683, 3462, 4491, 5834, 7562, 9739, 12383,
  15388, 18382, 20613, 19637, 16910, 13842, 10990, 8573, 6626, 5098, 3922, 3027, 2355, 1859, 1505, 1270,
  1140
]

private def certLowerTransitionBandLowerMidSteps : List Nat := [
  1116, 1116, 1199, 1387, 1686, 2115, 2704, 3495, 4541, 5909, 7671, 9893, 12592, 15650, 18671, 20861,
  19606, 16779, 13669, 10812, 8410, 6484, 4980, 3825, 2950, 2294, 1814, 1475, 1253, 1138, 1133, 1132,
  1237, 1448, 1776, 2242, 2879, 3733, 4862, 6335, 8229, 10604, 13453, 16599, 19535, 21105, 18992, 15956,
  12840, 10077, 7798, 5992, 4592, 3524, 2720, 2122, 1690, 1390, 1206, 1130, 1130, 1167, 1314, 1572,
  1955, 2492, 3220, 4192, 5473, 7137, 9261, 11886, 14946, 18131, 20723, 20457, 17744, 14545, 11525, 8959,
  6897, 5280, 4040, 3102, 2401, 1888, 1524, 1285, 1159, 1145, 1145, 1247, 1459, 1793, 2270, 2925,
  3806
]

private def certLowerTransitionBandCentralSteps : List Nat := [
  4975, 6506, 8479, 10955, 13923, 17173, 20128, 21240, 18855, 15664, 12497, 9741, 7497, 5735, 4380, 3352,
  2584, 2018, 1613, 1341, 1185, 1143, 1143, 1218, 1406, 1714, 2161, 2781, 3619, 4735, 6204, 8107,
  10516, 13438, 16712, 19825, 21619, 19416, 16234, 12988, 10130, 7793, 5954, 4540, 3467, 2665, 2074, 1652,
  1365, 1198, 1145, 1145, 1213, 1395, 1698, 2141, 2757, 3592, 4708, 6179, 8089, 10513, 13463, 16778,
  19942, 21769, 19522, 16290, 13004, 10122, 7771, 5927, 4511, 3440, 2641, 2054, 1635, 1354, 1193, 1149,
  1149, 1227, 1421, 1738, 2201, 2843, 3714, 4877, 6411, 8403, 10924, 13974, 17355, 20472, 21696, 19187
]

private def certLowerTransitionBandUpperMidSteps : List Nat := [
  15850, 12567, 9737, 7452, 5669, 4308, 3283, 2521, 1964, 1572, 1314, 1175, 1158, 1158, 1263, 1486,
  1839, 2346, 3046, 3992, 5255, 6917, 9067, 11768, 14981, 18416, 21319, 21264, 18347, 14912, 11703, 9010,
  6866, 5211, 3955, 3014, 2320, 1818, 1471, 1253, 1155, 1155, 1182, 1330, 1600, 2009, 2586, 3378,
  4445, 5863, 7723, 10110, 13062, 16463, 19852, 22237, 20269, 16954, 13514, 10483, 8012, 6081, 4605, 3494,
  2668, 2065, 1637, 1351, 1190, 1151, 1151, 1239, 1447, 1785, 2277, 2961, 3891, 5138, 6787, 8933,
  11646, 14905, 18435, 21485, 21629, 18658, 15132, 11839, 9083, 6899, 5218, 3946, 2998, 2301, 1800, 1455,
  1241
]

private def certLowerTransitionBandUpperSteps : List Nat := [
  1150, 1150, 1186, 1347, 1632, 2062, 2669, 3502, 4626, 6123, 8088, 10609, 13714, 17246, 20641, 22448,
  19911, 16407, 12941, 9963, 7573, 5722, 4319, 3269, 2495, 1934, 1544, 1291, 1162, 1162, 1162, 1290,
  1543, 1935, 2497, 3273, 4327, 5738, 7601, 10011, 13023, 16536, 20095, 22663, 20700, 17236, 13662, 10535,
  8006, 6042, 4551, 3435, 2612, 2014, 1595, 1319, 1170, 1149, 1149, 1258, 1492, 1864, 2401, 3147,
  4164, 5530, 7341, 9696, 12662, 16168, 19812, 22609, 21170, 17732, 14088, 10868, 8254, 6221, 4678, 3524,
  2672, 2054, 1619, 1331, 1172, 1141, 1141, 1241, 1468, 1831, 2359, 3095, 4100, 5454, 7253, 9600,
  12567
]

private def certLowerTransitionBandFinalSteps : List Nat := [
  16096, 19797, 22689, 21382, 17916, 14223, 10957, 8309, 6252, 4694, 3529, 2672, 2050, 1613, 1325, 1166,
  1136, 1136, 1239, 1468, 1836, 2370, 3116, 4136, 5511, 7341, 9731, 12752, 16340, 20078, 22936, 21328,
  17769, 14046, 10786, 8159, 6127, 4591, 3448, 2608, 2001, 1576, 1299, 1152, 1134, 1134, 1250, 1494,
  1879, 2436, 3213, 4275, 5707, 7612, 10098, 13228, 16911, 20656, 23322, 20971, 17271, 13552, 10357, 7808,
  5850, 4376, 3284, 2484, 1909, 1511, 1257, 1131, 1131, 1139, 1279, 1549, 1966, 2564, 3395, 4529,
  6057, 8088, 10727, 14022, 17822, 21504, 23237, 20322, 16490, 12820, 9742, 7318, 5469, 4086, 3065, 2321,
  1791
]
def certLowerTransitionBandSteps : List Nat :=
  certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps ++ certLowerTransitionBandFinalSteps

private theorem certLowerTransitionBand_entry_valid :
    checkBandChain18D cert18DGlobal 36021562 37250460 certLowerTransitionBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_initial_valid :
    checkBandChain18D cert18DGlobal 37250460 38524084 certLowerTransitionBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lower_valid :
    checkBandChain18D cert18DGlobal 38524084 39781834 certLowerTransitionBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 39781834 41049076 certLowerTransitionBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_central_valid :
    checkBandChain18D cert18DGlobal 41049076 42529856 certLowerTransitionBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 42529856 43898796 certLowerTransitionBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_upper_valid :
    checkBandChain18D cert18DGlobal 43898796 45237860 certLowerTransitionBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_final_valid :
    checkBandChain18D cert18DGlobal 45237860 46776318 certLowerTransitionBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certLowerTransitionBand_valid :
    checkBandChain18D cert18DGlobal certLowerTransitionBandStart certLowerTransitionBandEnd certLowerTransitionBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 36021562 45237860 46776318
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps) certLowerTransitionBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 36021562 43898796 45237860
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps) certLowerTransitionBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 36021562 42529856 43898796
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps) certLowerTransitionBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 36021562 41049076 42529856
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps) certLowerTransitionBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 36021562 39781834 41049076
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps) certLowerTransitionBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 36021562 38524084 39781834
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps) certLowerTransitionBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 36021562 37250460 38524084
    (certLowerTransitionBandEntrySteps) certLowerTransitionBandInitialSteps
    certLowerTransitionBand_entry_valid certLowerTransitionBand_initial_valid) certLowerTransitionBand_lower_valid) certLowerTransitionBand_lowermid_valid) certLowerTransitionBand_central_valid) certLowerTransitionBand_uppermid_valid) certLowerTransitionBand_upper_valid) certLowerTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity18D
