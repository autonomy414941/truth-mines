import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateLowerResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower hypermetric resonance region `[2734286 / 16384, 5859576 / 16384]` (`412` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certLowerResonanceBandStart : Nat := 2734286

def certLowerResonanceBandEnd : Nat := 5859576

private def certLowerResonanceBandEntrySteps : List Nat := [
  1550, 1550, 1625, 2164, 3198, 4905, 7459, 10332, 7691, 5052, 3271, 2189, 1621, 1532, 1533, 1949,
  2851, 4400, 6835, 9932, 8660, 5716, 3658, 2392, 1691, 1461, 1462, 1746, 2506, 3866, 6083, 9233,
  9702, 6502, 4125, 2643, 1794, 1424, 1424, 1564, 2183, 3353, 5318, 8329, 10679, 7359, 4645, 2927,
  1922, 1421, 1411
]

private def certLowerResonanceBandInitialSteps : List Nat := [
  1413, 1901, 2896, 4615, 7377, 10873, 8420, 5344, 3312, 2109, 1465, 1282, 1283, 1601, 2389, 3810,
  6193, 9748, 10105, 6490, 3981, 2470, 1615, 1224, 1225, 1313, 1858, 2921, 4766, 7787, 11596, 8173,
  5012, 3051, 1908, 1297, 1107, 1108, 1378, 2076, 3355, 5549, 9054, 11154, 7202, 4346, 2631, 1647,
  1138, 1030, 1031, 1353
]

private def certLowerResonanceBandLowerSteps : List Nat := [
  2091, 3424, 5715, 9385, 11091, 7029, 4202, 2523, 1562, 1059, 926, 926, 1194, 1841, 3024, 5081,
  8580, 12029, 7736, 4577, 2709, 1640, 1061, 834, 834, 984, 1481, 2428, 4104, 6995, 11378, 9676,
  5763, 3373, 1996, 1223, 831, 760, 760, 1031, 1637, 2745, 4695, 8048, 12634, 8291, 4838, 2816,
  1662, 1022, 708
]

private def certLowerResonanceBandLowerMidSteps : List Nat := [
  698, 698, 994, 1612, 2731, 4706, 8127, 12844, 8249, 4776, 2761, 1616, 979, 656, 595, 595,
  814, 1306, 2213, 3823, 6660, 11260, 10422, 6091, 3491, 2016, 1185, 733, 531, 531, 581, 870,
  1443, 2481, 4325, 7654, 12716, 9098, 5183, 2946, 1690, 991, 619, 472, 472, 564, 875, 1479,
  2573, 4532, 8031, 13251
]

private def certLowerResonanceBandCentralSteps : List Nat := [
  8612, 4864, 2752, 1572, 918, 573, 439, 439, 532, 834, 1418, 2479, 4387, 7822, 13149, 8973,
  5039, 2836, 1611, 934, 575, 426, 426, 500, 779, 1327, 2326, 4131, 7406, 12756, 9658, 5402,
  3024, 1709, 983, 598, 432, 432, 493, 764, 1303, 2293, 4088, 7366, 12808, 9779, 5437, 3030,
  1706, 981, 598
]

private def certLowerResonanceBandUpperMidSteps : List Nat := [
  442, 442, 524, 825, 1418, 2509, 4500, 8157, 13875, 8675, 4760, 2637, 1481, 857, 544, 471,
  471, 657, 1094, 1926, 3459, 6300, 11461, 11693, 6449, 3537, 1966, 1116, 673, 494, 494, 594,
  950, 1656, 2970, 5409, 9964, 13221, 7394, 4027, 2225, 1253, 745, 528, 529, 609, 966, 1684,
  3028, 5538, 10255, 13103
]

private def certLowerResonanceBandUpperSteps : List Nat := [
  7247, 3931, 2168, 1223, 735, 546, 547, 677, 1100, 1937, 3507, 6466, 11961, 11615, 6273, 3404,
  1881, 1071, 671, 582, 583, 830, 1410, 2525, 4622, 8627, 14699, 8307, 4455, 2435, 1361, 815,
  598, 599, 744, 1224, 2181, 4001, 7503, 13894, 9982, 5280, 2850, 1573, 915, 632, 632, 727,
  1175, 2088, 3833
]

private def certLowerResonanceBandFinalSteps : List Nat := [
  7203, 13516, 10538, 5545, 2978, 1638, 948, 652, 651, 748, 1211, 2159, 3979, 7515, 14092, 10026,
  5256, 2820, 1553, 908, 651, 652, 802, 1328, 2388, 4431, 8439, 15458, 8514, 4469, 2406, 1336,
  808, 666, 666, 942, 1623, 2964, 5563, 10726, 13666, 7163, 3775, 2042, 1149, 733, 733, 745,
  1180, 2104, 3902, 7438
]
def certLowerResonanceBandSteps : List Nat :=
  certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps ++ certLowerResonanceBandFinalSteps

private theorem certLowerResonanceBand_entry_valid :
    checkBandChain14D cert14DGlobal 2734286 3151962 certLowerResonanceBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_initial_valid :
    checkBandChain14D cert14DGlobal 3151962 3567926 certLowerResonanceBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lower_valid :
    checkBandChain14D cert14DGlobal 3567926 3973830 certLowerResonanceBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 3973830 4346948 certLowerResonanceBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_central_valid :
    checkBandChain14D cert14DGlobal 4346948 4694386 certLowerResonanceBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 4694386 5075496 certLowerResonanceBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_upper_valid :
    checkBandChain14D cert14DGlobal 5075496 5432780 certLowerResonanceBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_final_valid :
    checkBandChain14D cert14DGlobal 5432780 5859576 certLowerResonanceBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certLowerResonanceBand_valid :
    checkBandChain14D cert14DGlobal certLowerResonanceBandStart certLowerResonanceBandEnd certLowerResonanceBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 2734286 5432780 5859576
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps) certLowerResonanceBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 2734286 5075496 5432780
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps) certLowerResonanceBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 2734286 4694386 5075496
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps) certLowerResonanceBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 2734286 4346948 4694386
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps) certLowerResonanceBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 2734286 3973830 4346948
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps) certLowerResonanceBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 2734286 3567926 3973830
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps) certLowerResonanceBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 2734286 3151962 3567926
    (certLowerResonanceBandEntrySteps) certLowerResonanceBandInitialSteps
    certLowerResonanceBand_entry_valid certLowerResonanceBand_initial_valid) certLowerResonanceBand_lower_valid) certLowerResonanceBand_lowermid_valid) certLowerResonanceBand_central_valid) certLowerResonanceBand_uppermid_valid) certLowerResonanceBand_upper_valid) certLowerResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity14D
