import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateSecondaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
secondary spectral trough `[1832648 / 16384, 4513192 / 16384]` (`349` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certSecondaryTroughBandStart : Nat := 1832648

def certSecondaryTroughBandEnd : Nat := 4513192

private def certSecondaryTroughBandEntrySteps : List Nat := [
  1126, 787, 656, 656, 750, 1052, 1606, 2533, 4036, 6380, 9502, 9082, 6065, 3859, 2458, 1616,
  1165, 1052, 1053, 1307, 1905, 2959, 4693, 7369, 10526, 8105, 5236, 3325, 2171, 1552, 1395, 1397,
  1741, 2557, 3998, 6345, 9631, 9503, 6295, 4001, 2605, 1856, 1668
]

private def certSecondaryTroughBandInitialSteps : List Nat := [
  1671, 2094, 3092, 4850, 7655, 10997, 8055, 5161, 3310, 2266, 1857, 1860, 2147, 3079, 4793, 7579,
  11016, 8265, 5288, 3394, 2342, 1978, 1982, 2373, 3485, 5483, 8652, 10933, 7417, 4685, 3039, 2199,
  2121, 2126, 2843, 4347, 6928, 10557, 9303, 5950, 3761, 2527, 2030, 2033
]

private def certSecondaryTroughBandLowerSteps : List Nat := [
  2337, 3383, 5331, 8494, 11233, 7611, 4764, 3047, 2149, 1972, 1976, 2573, 3914, 6274, 9856, 10184,
  6565, 4082, 2630, 1908, 1890, 1894, 2609, 4060, 6581, 10332, 9860, 6237, 3841, 2449, 1745, 1673,
  1677, 2265, 3514, 5714, 9212, 10927, 7093, 4335, 2685, 1771, 1393
]

private def certSecondaryTroughBandLowerMidSteps : List Nat := [
  1395, 1592, 2322, 3708, 6095, 9788, 10460, 6646, 4036, 2473, 1593, 1182, 1183, 1247, 1769, 2802,
  4614, 7630, 11615, 8469, 5159, 3106, 1902, 1228, 921, 922, 993, 1423, 2264, 3741, 6244, 10079,
  10349, 6445, 3849, 2304, 1406, 909, 691, 691, 766, 1114, 1787, 2971
]

private def certSecondaryTroughBandCentralSteps : List Nat := [
  4998, 8336, 11858, 7793, 4665, 2770, 1655, 1010, 656, 506, 507, 576, 846, 1365, 2275, 3837,
  6481, 10510, 10091, 6195, 3671, 2174, 1297, 792, 514, 403, 402, 465, 689, 1115, 1864, 3150,
  5342, 8923, 11565, 7394, 4391, 2592, 1538, 926, 582, 414, 414, 415
]

private def certSecondaryTroughBandUpperMidSteps : List Nat := [
  584, 930, 1546, 2611, 4436, 7505, 11773, 8775, 5250, 3095, 1831, 1102, 684, 474, 449, 451,
  618, 979, 1630, 2762, 4712, 7999, 12343, 8186, 4844, 2845, 1682, 1014, 649, 493, 493, 555,
  822, 1338, 2252, 3837, 6556, 10785, 10195, 6153, 3609, 2124, 1269
]

private def certSecondaryTroughBandUpperSteps : List Nat := [
  791, 560, 562, 569, 811, 1304, 2189, 3730, 6384, 10582, 10468, 6330, 3706, 2178, 1301, 813,
  581, 583, 602, 866, 1400, 2356, 4023, 6893, 11279, 9795, 5842, 3414, 2007, 1203, 764, 573,
  575, 645, 956, 1563, 2644, 4529, 7758, 12282, 8620, 5070, 2960, 1750
]

private def certSecondaryTroughBandFinalSteps : List Nat := [
  1058, 694, 576, 577, 730, 1134, 1890, 3227, 5564, 9486, 11733, 7208, 4191, 2443, 1446, 893,
  627, 629, 638, 919, 1494, 2531, 4355, 7517, 12165, 9045, 5292, 3073, 1803, 1091, 721, 622,
  623, 814, 1283, 2153, 3694, 6391, 10768, 10674, 6352, 3680, 2149, 1286
]
def certSecondaryTroughBandSteps : List Nat :=
  certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps ++ certSecondaryTroughBandFinalSteps

private theorem certSecondaryTroughBand_entry_valid :
    checkBandChain12D cert12DGlobal 1832648 2147796 certSecondaryTroughBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_initial_valid :
    checkBandChain12D cert12DGlobal 2147796 2562842 certSecondaryTroughBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lower_valid :
    checkBandChain12D cert12DGlobal 2562842 2970922 certSecondaryTroughBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 2970922 3294688 certSecondaryTroughBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_central_valid :
    checkBandChain12D cert12DGlobal 3294688 3590612 certSecondaryTroughBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 3590612 3895092 certSecondaryTroughBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_upper_valid :
    checkBandChain12D cert12DGlobal 3895092 4202714 certSecondaryTroughBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_final_valid :
    checkBandChain12D cert12DGlobal 4202714 4513192 certSecondaryTroughBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certSecondaryTroughBand_valid :
    checkBandChain12D cert12DGlobal certSecondaryTroughBandStart certSecondaryTroughBandEnd certSecondaryTroughBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 1832648 4202714 4513192
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps) certSecondaryTroughBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 1832648 3895092 4202714
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps) certSecondaryTroughBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 1832648 3590612 3895092
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps) certSecondaryTroughBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 1832648 3294688 3590612
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps) certSecondaryTroughBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 1832648 2970922 3294688
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps) certSecondaryTroughBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 1832648 2562842 2970922
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps) certSecondaryTroughBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 1832648 2147796 2562842
    (certSecondaryTroughBandEntrySteps) certSecondaryTroughBandInitialSteps
    certSecondaryTroughBand_entry_valid certSecondaryTroughBand_initial_valid) certSecondaryTroughBand_lower_valid) certSecondaryTroughBand_lowermid_valid) certSecondaryTroughBand_central_valid) certSecondaryTroughBand_uppermid_valid) certSecondaryTroughBand_upper_valid) certSecondaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity12D
