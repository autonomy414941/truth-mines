import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateLowerTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower Hankel asymptotic transition region `[14686510 / 16384, 19619204 / 16384]` (`412` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certLowerTransitionBandStart : Nat := 14686510

def certLowerTransitionBandEnd : Nat := 19619204

private def certLowerTransitionBandEntrySteps : List Nat := [
  2653, 5711, 14026, 15356, 6154, 2827, 1378, 775, 776, 888, 1685, 3518, 7860, 21263, 8633, 3818,
  1817, 939, 716, 717, 1189, 2401, 5155, 12428, 17191, 6613, 3016, 1460, 798, 799, 851, 1600,
  3331, 7391, 19828, 9969, 4313, 2034, 1030, 696, 696, 1051, 2084, 4427, 10294, 19475, 7287, 3290,
  1583, 847, 839
]

private def certLowerTransitionBandInitialSteps : List Nat := [
  840, 1563, 3245, 7178, 19140, 10614, 4542, 2137, 1077, 716, 716, 1064, 2104, 4469, 10413, 19356,
  7248, 3276, 1580, 857, 857, 893, 1675, 3491, 7793, 21107, 8806, 3884, 1851, 969, 809, 810,
  1413, 2891, 6307, 16184, 13424, 5476, 2544, 1266, 789, 790, 1090, 2131, 4517, 10545, 19228, 7208,
  3263, 1585, 890, 891
]

private def certLowerTransitionBandLowerSteps : List Nat := [
  1021, 1941, 4075, 9316, 20721, 7564, 3390, 1640, 924, 924, 1086, 2083, 4413, 10319, 19679, 7253,
  3269, 1593, 929, 929, 1171, 2271, 4840, 11567, 18335, 6867, 3118, 1534, 940, 940, 1283, 2520,
  5419, 13371, 16439, 6331, 2903, 1452, 966, 966, 1456, 2913, 6356, 16547, 13275, 5396, 2520, 1305,
  1079, 1080, 1894
]

private def certLowerTransitionBandLowerMidSteps : List Nat := [
  3924, 8939, 21214, 7717, 3465, 1706, 1064, 1064, 1490, 2946, 6418, 16755, 13086, 5342, 2508, 1329,
  1328, 1330, 2510, 5349, 13119, 16724, 6418, 2957, 1518, 1201, 1202, 2064, 4271, 9868, 20217, 7416,
  3359, 1694, 1206, 1207, 1935, 3944, 8955, 21225, 7725, 3485, 1756, 1258, 1258, 2027, 4141, 9484,
  20652, 7583, 3419, 1739
]

private def certLowerTransitionBandCentralSteps : List Nat := [
  1366, 1367, 2358, 4937, 11886, 18235, 6781, 3112, 1637, 1634, 1653, 3153, 6888, 18648, 11514, 4827,
  2332, 1428, 1427, 1984, 3967, 9023, 21392, 7673, 3471, 1806, 1700, 1704, 3192, 6953, 18866, 11328,
  4775, 2332, 1515, 1515, 2265, 4608, 10831, 19411, 7114, 3270, 1772, 1770, 1968, 3813, 8555, 21938,
  7847, 3558, 1893
]

private def certLowerTransitionBandUpperMidSteps : List Nat := [
  1888, 2003, 3861, 8667, 21823, 7815, 3553, 1912, 1908, 2093, 4057, 9191, 21250, 7645, 3497, 1916,
  1913, 2199, 4295, 9847, 20531, 7440, 3428, 1920, 1917, 2316, 4563, 10613, 19694, 7241, 3348, 1931,
  1929, 2500, 5022, 12096, 18272, 6759, 3176, 1932, 1930, 2713, 5545, 13817, 16463, 6287, 3008, 1963,
  1963, 2997, 6258, 16366
]

private def certLowerTransitionBandUpperSteps : List Nat := [
  13921, 5590, 2758, 2083, 2086, 3580, 7790, 22065, 8715, 3925, 2205, 2201, 2741, 5503, 13610, 16705,
  6369, 3077, 2144, 2146, 3484, 7472, 20905, 9763, 4307, 2371, 2365, 2839, 5684, 14192, 16124, 6226,
  3052, 2318, 2323, 4016, 8895, 21898, 7771, 3628, 2299, 2299, 3424, 7209, 19864, 10723, 4654, 2553,
  2545, 3057, 6154
]

private def certLowerTransitionBandFinalSteps : List Nat := [
  15816, 14523, 5809, 2953, 2898, 2917, 5705, 14164, 16285, 6247, 3119, 2863, 2880, 5541, 13687, 16869,
  6405, 3191, 2926, 2944, 5672, 14124, 16426, 6299, 3173, 3148, 3193, 6358, 16670, 13901, 5629, 2976,
  2960, 3391, 6888, 18740, 11973, 5078, 2846, 2837, 3651, 7599, 21506, 9521, 4313, 2760, 2760, 4241,
  9305, 21758, 7684, 3712
]
def certLowerTransitionBandSteps : List Nat :=
  certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps ++ certLowerTransitionBandFinalSteps

private theorem certLowerTransitionBand_entry_valid :
    checkBandChain14D cert14DGlobal 14686510 15197462 certLowerTransitionBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_initial_valid :
    checkBandChain14D cert14DGlobal 15197462 15712486 certLowerTransitionBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lower_valid :
    checkBandChain14D cert14DGlobal 15712486 16232732 certLowerTransitionBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 16232732 16841754 certLowerTransitionBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_central_valid :
    checkBandChain14D cert14DGlobal 16841754 17459738 certLowerTransitionBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 17459738 18134280 certLowerTransitionBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_upper_valid :
    checkBandChain14D cert14DGlobal 18134280 18821536 certLowerTransitionBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_final_valid :
    checkBandChain14D cert14DGlobal 18821536 19619204 certLowerTransitionBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certLowerTransitionBand_valid :
    checkBandChain14D cert14DGlobal certLowerTransitionBandStart certLowerTransitionBandEnd certLowerTransitionBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 14686510 18821536 19619204
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps) certLowerTransitionBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 14686510 18134280 18821536
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps) certLowerTransitionBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 14686510 17459738 18134280
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps) certLowerTransitionBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 14686510 16841754 17459738
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps) certLowerTransitionBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 14686510 16232732 16841754
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps) certLowerTransitionBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 14686510 15712486 16232732
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps) certLowerTransitionBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 14686510 15197462 15712486
    (certLowerTransitionBandEntrySteps) certLowerTransitionBandInitialSteps
    certLowerTransitionBand_entry_valid certLowerTransitionBand_initial_valid) certLowerTransitionBand_lower_valid) certLowerTransitionBand_lowermid_valid) certLowerTransitionBand_central_valid) certLowerTransitionBand_uppermid_valid) certLowerTransitionBand_upper_valid) certLowerTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity14D
