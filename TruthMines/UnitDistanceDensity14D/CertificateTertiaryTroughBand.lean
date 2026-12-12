import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateTertiaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
tertiary spectral trough `[670190 / 16384, 2734286 / 16384]` (`411` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certTertiaryTroughBandStart : Nat := 670190

def certTertiaryTroughBandEnd : Nat := 2734286

private def certTertiaryTroughBandEntrySteps : List Nat := [
  1492, 1499, 1524, 1569, 1636, 1723, 1830, 1955, 2095, 2243, 2392, 2531, 2648, 2727, 2713, 2636,
  2513, 2358, 2186, 2009, 1838, 1681, 1545, 1434, 1350, 1296, 1273, 1277, 1289, 1335, 1417, 1535,
  1688, 1876, 2097, 2344, 2616, 2879, 3111, 3280, 3281, 3130, 2898, 2621, 2330, 2048, 1791, 1568,
  1383, 1238, 1133
]

private def certTertiaryTroughBandInitialSteps : List Nat := [
  1068, 1045, 1047, 1068, 1134, 1244, 1400, 1604, 1859, 2165, 2516, 2898, 3281, 3616, 3837, 3709,
  3414, 3032, 2624, 2232, 1879, 1578, 1330, 1133, 985, 881, 822, 808, 809, 842, 920, 1046,
  1222, 1455, 1751, 2115, 2548, 3037, 3548, 4011, 4324, 4125, 3702, 3197, 2671, 2191, 1778, 1438,
  1166, 953, 793
]

private def certTertiaryTroughBandLowerSteps : List Nat := [
  679, 606, 574, 575, 585, 637, 730, 869, 1060, 1313, 1638, 2048, 2550, 3138, 3778, 4383,
  4804, 4519, 3954, 3301, 2674, 2126, 1672, 1308, 1023, 803, 637, 514, 428, 372, 347, 347,
  353, 389, 455, 555, 695, 884, 1135, 1462, 1884, 2417, 3067, 3814, 4574, 5168, 4981, 4311,
  3533, 2798, 2172, 1667
]

private def certTertiaryTroughBandLowerMidSteps : List Nat := [
  1270, 965, 732, 557, 425, 328, 257, 208, 176, 159, 160, 161, 178, 211, 262, 335,
  435, 572, 755, 999, 1323, 1748, 2299, 2995, 3830, 4730, 5522, 5434, 4642, 3729, 2889, 2193,
  1647, 1230, 916, 684, 512, 388, 299, 238, 202, 186, 186, 193, 222, 274, 351, 462,
  616, 828, 1116
]

private def certTertiaryTroughBandCentralSteps : List Nat := [
  1505, 2025, 2708, 3572, 4587, 5591, 6019, 5212, 4173, 3198, 2395, 1774, 1309, 969, 725, 555,
  443, 381, 367, 367, 403, 488, 626, 830, 1120, 1524, 2077, 2820, 3781, 4925, 6048, 6280,
  5263, 4092, 3061, 2251, 1648, 1212, 908, 706, 589, 553, 553, 601, 730, 948, 1274, 1743,
  2400, 3291, 4438
]

private def certTertiaryTroughBandUpperMidSteps : List Nat := [
  5747, 6867, 6076, 4766, 3547, 2582, 1871, 1369, 1031, 825, 735, 736, 771, 927, 1207, 1640,
  2272, 3160, 4351, 5789, 7102, 6502, 5061, 3722, 2679, 1927, 1413, 1087, 919, 914, 914, 1074,
  1394, 1905, 2664, 3738, 5159, 6757, 7399, 5960, 4407, 3152, 2245, 1630, 1246, 1057, 1058, 1077,
  1299, 1725, 2401, 3400
]

private def certTertiaryTroughBandUpperSteps : List Nat := [
  4790, 6504, 7971, 6559, 4867, 3447, 2429, 1752, 1344, 1174, 1175, 1260, 1587, 2174, 3090, 4426,
  6200, 8017, 7282, 5395, 3795, 2648, 1893, 1447, 1277, 1278, 1407, 1816, 2535, 3652, 5264, 7286,
  8411, 6520, 4611, 3184, 2228, 1647, 1380, 1382, 1451, 1844, 2575, 3738, 5445, 7607, 8580, 6498,
  4519, 3091, 2161
]

private def certTertiaryTroughBandFinalSteps : List Nat := [
  1622, 1429, 1431, 1614, 2148, 3083, 4542, 6611, 8936, 7764, 5464, 3695, 2523, 1821, 1503, 1504,
  1601, 2093, 3007, 4476, 6623, 9087, 8037, 5598, 3747, 2537, 1825, 1522, 1524, 1666, 2226, 3251,
  4894, 7272, 9761, 7519, 5083, 3365, 2286, 1691, 1529, 1531, 1838, 2584, 3873, 5894, 8624, 9256,
  6504, 4280, 2823, 1957
]
def certTertiaryTroughBandSteps : List Nat :=
  certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps ++ certTertiaryTroughBandFinalSteps

private theorem certTertiaryTroughBand_entry_valid :
    checkBandChain14D cert14DGlobal 670190 875912 certTertiaryTroughBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_initial_valid :
    checkBandChain14D cert14DGlobal 875912 1083614 certTertiaryTroughBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lower_valid :
    checkBandChain14D cert14DGlobal 1083614 1284226 certTertiaryTroughBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 1284226 1406284 certTertiaryTroughBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_central_valid :
    checkBandChain14D cert14DGlobal 1406284 1636400 certTertiaryTroughBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 1636400 1934912 certTertiaryTroughBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_upper_valid :
    checkBandChain14D cert14DGlobal 1934912 2320138 certTertiaryTroughBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_final_valid :
    checkBandChain14D cert14DGlobal 2320138 2734286 certTertiaryTroughBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certTertiaryTroughBand_valid :
    checkBandChain14D cert14DGlobal certTertiaryTroughBandStart certTertiaryTroughBandEnd certTertiaryTroughBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 670190 2320138 2734286
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps) certTertiaryTroughBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 670190 1934912 2320138
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps) certTertiaryTroughBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 670190 1636400 1934912
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps) certTertiaryTroughBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 670190 1406284 1636400
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps) certTertiaryTroughBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 670190 1284226 1406284
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps) certTertiaryTroughBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 670190 1083614 1284226
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps) certTertiaryTroughBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 670190 875912 1083614
    (certTertiaryTroughBandEntrySteps) certTertiaryTroughBandInitialSteps
    certTertiaryTroughBand_entry_valid certTertiaryTroughBand_initial_valid) certTertiaryTroughBand_lower_valid) certTertiaryTroughBand_lowermid_valid) certTertiaryTroughBand_central_valid) certTertiaryTroughBand_uppermid_valid) certTertiaryTroughBand_upper_valid) certTertiaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity14D
