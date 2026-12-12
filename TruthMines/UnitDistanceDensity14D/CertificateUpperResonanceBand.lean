import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateUpperResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper hypermetric resonance region `[10002360 / 16384, 14686510 / 16384]` (`411` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certUpperResonanceBandStart : Nat := 10002360

def certUpperResonanceBandEnd : Nat := 14686510

private def certUpperResonanceBandEntrySteps : List Nat := [
  12657, 5688, 2898, 1839, 1838, 2365, 4415, 9361, 18691, 8009, 3870, 2152, 2030, 2035, 3553, 7250,
  16907, 11176, 5120, 2672, 1831, 1831, 2627, 5065, 11135, 17162, 7264, 3542, 2035, 2031, 2214, 4038,
  8491, 19848, 8362, 3988, 2195, 2061, 2067, 3638, 7509, 17889, 10481, 4812, 2520, 1843, 1844, 2818,
  5536, 12453, 15894
]

private def certUpperResonanceBandInitialSteps : List Nat := [
  6768, 3330, 1962, 1959, 2270, 4195, 8910, 19515, 8160, 3896, 2154, 2103, 2109, 3776, 7870, 18891,
  9564, 4448, 2364, 1866, 1869, 3025, 6052, 13948, 14445, 6231, 3098, 1880, 1878, 2313, 4330, 9283,
  19206, 7985, 3814, 2110, 2123, 2132, 3879, 8200, 20058, 8680, 4068, 2198, 1967, 1972, 3443, 7125,
  17268, 11411, 5094
]

private def certUpperResonanceBandLowerSteps : List Nat := [
  2603, 1776, 1776, 2587, 5057, 11326, 17367, 7156, 3449, 1957, 1954, 2138, 3948, 8407, 20376, 8306,
  3907, 2115, 1926, 1931, 3400, 7053, 17138, 11580, 5139, 2605, 1718, 1718, 2420, 4691, 10371, 18396,
  7498, 3573, 1972, 1967, 2006, 3665, 7732, 19072, 9737, 4447, 2306, 1672, 1674, 2585, 5124, 11585,
  17164, 7042, 3377, 1879
]

private def certUpperResonanceBandLowerMidSteps : List Nat := [
  1876, 1958, 3591, 7574, 18699, 10172, 4574, 2337, 1620, 1621, 2432, 4807, 10821, 18172, 7292, 3452,
  1882, 1878, 1885, 3461, 7319, 18292, 10720, 4765, 2400, 1561, 1562, 2193, 4267, 9391, 19684, 7813,
  3650, 1935, 1614, 1617, 2757, 5639, 13255, 15681, 6442, 3087, 1709, 1706, 1790, 3306, 6981, 17354,
  11641, 5078, 2509
]

private def certUpperResonanceBandCentralSteps : List Nat := [
  1508, 1506, 1890, 3593, 7704, 19480, 9617, 4335, 2187, 1418, 1419, 1986, 3855, 8377, 20765, 8196,
  3781, 1946, 1377, 1378, 2109, 4171, 9207, 19914, 7854, 3640, 1877, 1339, 1340, 2064, 4087, 9000,
  20301, 7875, 3624, 1856, 1309, 1310, 2017, 4010, 8870, 20491, 7936, 3644, 1854, 1264, 1265, 1889,
  3727, 8154, 21105
]

private def certUpperResonanceBandUpperMidSteps : List Nat := [
  8296, 3780, 1902, 1228, 1229, 1730, 3371, 7274, 18637, 10642, 4657, 2269, 1292, 1291, 1476, 2774,
  5842, 14149, 15004, 6118, 2886, 1508, 1177, 1178, 1951, 3935, 8725, 20666, 7970, 3638, 1815, 1120,
  1120, 1485, 2857, 6065, 14875, 14286, 5879, 2775, 1440, 1074, 1075, 1729, 3457, 7534, 19490, 9854,
  4353, 2112, 1166, 1166
]

private def certUpperResonanceBandUpperSteps : List Nat := [
  1234, 2291, 4766, 11004, 18271, 7132, 3288, 1640, 1002, 1002, 1308, 2507, 5278, 12496, 16824, 6602,
  3050, 1525, 956, 957, 1313, 2551, 5416, 13042, 16335, 6448, 2983, 1489, 922, 923, 1246, 2413,
  5105, 12112, 17305, 6741, 3100, 1533, 909, 909, 1145, 2192, 4605, 10670, 18835, 7208, 3288, 1610,
  914, 914, 1055
]

private def certUpperResonanceBandFinalSteps : List Nat := [
  1992, 4158, 9448, 20145, 7627, 3455, 1678, 924, 923, 985, 1840, 3822, 8567, 21088, 7948, 3580,
  1730, 932, 927, 927, 1716, 3550, 7877, 20921, 8736, 3884, 1862, 976, 792, 793, 1352, 2738,
  5902, 14624, 14747, 5944, 2754, 1356, 782, 783, 934, 1772, 3690, 8243, 21443, 8066, 3621, 1739,
  915, 758, 759, 1308
]
def certUpperResonanceBandSteps : List Nat :=
  certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps ++ certUpperResonanceBandFinalSteps

private theorem certUpperResonanceBand_entry_valid :
    checkBandChain14D cert14DGlobal 10002360 10641460 certUpperResonanceBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_initial_valid :
    checkBandChain14D cert14DGlobal 10641460 11275850 certUpperResonanceBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lower_valid :
    checkBandChain14D cert14DGlobal 11275850 11900586 certUpperResonanceBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 11900586 12516230 certUpperResonanceBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_central_valid :
    checkBandChain14D cert14DGlobal 12516230 13107072 certUpperResonanceBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 13107072 13653716 certUpperResonanceBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_upper_valid :
    checkBandChain14D cert14DGlobal 13653716 14170444 certUpperResonanceBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_final_valid :
    checkBandChain14D cert14DGlobal 14170444 14686510 certUpperResonanceBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certUpperResonanceBand_valid :
    checkBandChain14D cert14DGlobal certUpperResonanceBandStart certUpperResonanceBandEnd certUpperResonanceBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 10002360 14170444 14686510
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps) certUpperResonanceBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 10002360 13653716 14170444
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps) certUpperResonanceBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 10002360 13107072 13653716
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps) certUpperResonanceBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 10002360 12516230 13107072
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps) certUpperResonanceBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 10002360 11900586 12516230
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps) certUpperResonanceBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 10002360 11275850 11900586
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps) certUpperResonanceBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 10002360 10641460 11275850
    (certUpperResonanceBandEntrySteps) certUpperResonanceBandInitialSteps
    certUpperResonanceBand_entry_valid certUpperResonanceBand_initial_valid) certUpperResonanceBand_lower_valid) certUpperResonanceBand_lowermid_valid) certUpperResonanceBand_central_valid) certUpperResonanceBand_uppermid_valid) certUpperResonanceBand_upper_valid) certUpperResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity14D
