import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateCentralResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
central hypermetric resonance region `[5859576 / 16384, 10002360 / 16384]` (`412` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certCentralResonanceBandStart : Nat := 5859576

def certCentralResonanceBandEnd : Nat := 10002360

private def certCentralResonanceBandEntrySteps : List Nat := [
  14218, 10244, 5301, 2835, 1547, 905, 681, 682, 906, 1550, 2844, 5382, 10524, 14219, 7328, 3815,
  2045, 1146, 739, 739, 791, 1284, 2323, 4366, 8476, 16060, 8515, 4386, 2331, 1287, 794, 753,
  754, 1181, 2120, 3976, 7700, 15019, 9866, 5026, 2650, 1445, 861, 718, 719, 1051, 1855, 3462,
  6670, 13252, 11848
]

private def certCentralResonanceBandInitialSteps : List Nat := [
  5970, 3115, 1678, 967, 712, 712, 941, 1622, 3007, 5763, 11479, 13691, 6879, 3555, 1897, 1072,
  733, 734, 890, 1505, 2779, 5316, 10583, 14620, 7350, 3776, 2006, 1124, 753, 753, 888, 1494,
  2785, 5365, 10798, 14675, 7265, 3707, 1961, 1101, 760, 760, 950, 1633, 3052, 5922, 12033, 13571,
  6666, 3412, 1812, 1034
]

private def certCentralResonanceBandLowerSteps : List Nat := [
  767, 768, 1047, 1842, 3476, 6813, 13943, 11736, 5770, 2973, 1594, 942, 820, 821, 1264, 2298,
  4400, 8797, 16713, 8341, 4190, 2194, 1218, 823, 823, 1012, 1743, 3278, 6424, 13238, 12603, 6135,
  3140, 1677, 991, 879, 879, 1375, 2518, 4859, 9843, 15946, 7781, 3914, 2057, 1164, 861, 862,
  1188, 2112, 4029
]

private def certCentralResonanceBandLowerMidSteps : List Nat := [
  8048, 16500, 9377, 4613, 2388, 1319, 907, 907, 1168, 2055, 3929, 7891, 16481, 9631, 4718, 2438,
  1348, 938, 938, 1230, 2178, 4182, 8461, 17509, 8557, 4228, 2203, 1250, 980, 980, 1443, 2633,
  5131, 10619, 15681, 7421, 3707, 1955, 1159, 1122, 1123, 1862, 3513, 7013, 14911, 11492, 5505, 2813,
  1541, 1055, 1056, 1371
]

private def certCentralResonanceBandCentralSteps : List Nat := [
  2437, 4717, 9709, 16665, 7871, 3904, 2056, 1228, 1227, 1247, 2107, 4015, 8134, 17234, 9174, 4480,
  2331, 1351, 1206, 1207, 1942, 3655, 7340, 15746, 10883, 5181, 2652, 1495, 1214, 1215, 1871, 3500,
  7040, 15309, 11514, 5438, 2773, 1558, 1255, 1256, 1929, 3613, 7296, 15921, 10948, 5194, 2662, 1524,
  1358, 1360, 2215
]

private def certCentralResonanceBandUpperMidSteps : List Nat := [
  4227, 8697, 18095, 8381, 4094, 2161, 1366, 1366, 1626, 2881, 5673, 12157, 14832, 6792, 3391, 1855,
  1356, 1357, 1947, 3604, 7280, 16016, 11017, 5202, 2675, 1573, 1571, 1617, 2794, 5470, 11698, 15388,
  6999, 3484, 1912, 1442, 1443, 2135, 3997, 8184, 17990, 9121, 4378, 2305, 1507, 1507, 1940, 3538,
  7168, 16057, 11314, 5272
]

private def certCentralResonanceBandUpperSteps : List Nat := [
  2706, 1634, 1632, 1840, 3270, 6554, 14586, 12833, 5868, 2973, 1739, 1737, 1828, 3213, 6420, 14275,
  13187, 6000, 3033, 1773, 1771, 1869, 3292, 6599, 14754, 12751, 5822, 2957, 1760, 1757, 1942, 3455,
  6973, 15720, 11829, 5454, 2798, 1724, 1723, 2048, 3702, 7550, 17139, 10447, 4902, 2561, 1687, 1686,
  2227, 4122, 8550
]

private def certCentralResonanceBandFinalSteps : List Nat := [
  19002, 8426, 4074, 2213, 1722, 1724, 2676, 5217, 11361, 16487, 7178, 3531, 2002, 1997, 2018, 3575,
  7291, 16828, 11066, 5103, 2647, 1758, 1759, 2388, 4491, 9526, 18393, 7944, 3851, 2133, 1927, 1931,
  3295, 6628, 15164, 12782, 5746, 2923, 1831, 1830, 2300, 4264, 8971, 19008, 8189, 3948, 2178, 1945,
  1949, 3316, 6680, 15351
]
def certCentralResonanceBandSteps : List Nat :=
  certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps ++ certCentralResonanceBandFinalSteps

private theorem certCentralResonanceBand_entry_valid :
    checkBandChain14D cert14DGlobal 5859576 6317954 certCentralResonanceBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_initial_valid :
    checkBandChain14D cert14DGlobal 6317954 6753206 certCentralResonanceBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lower_valid :
    checkBandChain14D cert14DGlobal 6753206 7182968 certCentralResonanceBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 7182968 7685924 certCentralResonanceBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_central_valid :
    checkBandChain14D cert14DGlobal 7685924 8204238 certCentralResonanceBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 8204238 8803942 certCentralResonanceBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_upper_valid :
    checkBandChain14D cert14DGlobal 8803942 9361286 certCentralResonanceBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_final_valid :
    checkBandChain14D cert14DGlobal 9361286 10002360 certCentralResonanceBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certCentralResonanceBand_valid :
    checkBandChain14D cert14DGlobal certCentralResonanceBandStart certCentralResonanceBandEnd certCentralResonanceBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 5859576 9361286 10002360
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps) certCentralResonanceBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 5859576 8803942 9361286
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps) certCentralResonanceBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 5859576 8204238 8803942
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps) certCentralResonanceBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 5859576 7685924 8204238
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps) certCentralResonanceBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 5859576 7182968 7685924
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps) certCentralResonanceBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 5859576 6753206 7182968
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps) certCentralResonanceBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 5859576 6317954 6753206
    (certCentralResonanceBandEntrySteps) certCentralResonanceBandInitialSteps
    certCentralResonanceBand_entry_valid certCentralResonanceBand_initial_valid) certCentralResonanceBand_lower_valid) certCentralResonanceBand_lowermid_valid) certCentralResonanceBand_central_valid) certCentralResonanceBand_uppermid_valid) certCentralResonanceBand_upper_valid) certCentralResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity14D
