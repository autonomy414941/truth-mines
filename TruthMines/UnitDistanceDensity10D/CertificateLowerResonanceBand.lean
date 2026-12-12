import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateLowerResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower hypermetric resonance regime `[6569988 / 16384, 10467050 / 16384]` (`342` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certLowerResonanceBandStart : Nat := 6569988

def certLowerResonanceBandEnd : Nat := 10467050

private def certLowerResonanceBandEntrySteps : List Nat := [
  16814, 14759, 5376, 2380, 1165, 937, 937, 1740, 3799, 9243, 22992, 7072, 3041, 1440, 910, 910,
  1431, 3020, 7020, 22677, 9481, 3895, 1797, 1000, 1000, 1321, 2716, 6200, 18363, 13197, 5012, 2256,
  1162, 1161, 1279, 2577, 5824, 16532, 14893, 5455, 2439, 1241
]

private def certLowerResonanceBandInitialSteps : List Nat := [
  1240, 1311, 2629, 5941, 16997, 14409, 5347, 2403, 1240, 1239, 1366, 2748, 6231, 18281, 13289, 5001,
  2255, 1205, 1205, 1493, 3071, 7138, 23648, 8827, 3675, 1735, 1134, 1134, 1854, 3975, 9740, 22480,
  6957, 3017, 1487, 1354, 1356, 2654, 6000, 17492, 14110, 5239, 2364
]

private def certLowerResonanceBandLowerSteps : List Nat := [
  1269, 1268, 1573, 3228, 7524, 25097, 7520, 3232, 1579, 1291, 1292, 2420, 5373, 14614, 16889, 5907,
  2632, 1365, 1364, 1547, 3138, 7252, 23608, 8674, 3649, 1746, 1209, 1209, 2053, 4426, 11082, 20689,
  6759, 2939, 1474, 1472, 1553, 3157, 7356, 24933, 7849, 3337, 1621
]

private def certLowerResonanceBandLowerMidSteps : List Nat := [
  1327, 1328, 2506, 5611, 15797, 15846, 5631, 2516, 1329, 1329, 1606, 3298, 7733, 24966, 7425, 3191,
  1564, 1359, 1361, 2624, 5910, 17079, 14522, 5337, 2403, 1286, 1285, 1586, 3257, 7606, 25026, 7487,
  3217, 1568, 1261, 1262, 2348, 5199, 13941, 17616, 6052, 2680, 1364
]

private def certLowerResonanceBandCentralSteps : List Nat := [
  1363, 1465, 2957, 6783, 21283, 10715, 4263, 1962, 1150, 1150, 1683, 3553, 8516, 24146, 7179, 3082,
  1496, 1215, 1216, 2289, 5096, 13714, 18049, 6073, 2667, 1335, 1333, 1384, 2801, 6427, 19876, 12032,
  4658, 2112, 1138, 1138, 1435, 2954, 6835, 22018, 10162, 4103
]

private def certLowerResonanceBandUpperMidSteps : List Nat := [
  1886, 1063, 1063, 1451, 3012, 6991, 22774, 9499, 3891, 1798, 1024, 1024, 1419, 2947, 6818, 21757,
  10312, 4155, 1901, 1033, 1033, 1312, 2690, 6142, 18189, 13419, 5052, 2260, 1141, 1140, 1184, 2377,
  5425, 15204, 16559, 5730, 2510, 1223, 1001, 1001, 1890, 4174, 10489
]

private def certLowerResonanceBandUpperSteps : List Nat := [
  21747, 6727, 2891, 1365, 876, 876, 1414, 3011, 7053, 23537, 8985, 3695, 1688, 908, 909, 1141,
  2342, 5311, 14641, 17039, 5855, 2555, 1217, 808, 809, 1339, 2856, 6638, 21073, 10969, 4331, 1944,
  969, 969, 973, 1952, 4354, 11046, 20939, 6635, 2855, 1328, 756
]

private def certLowerResonanceBandFinalSteps : List Nat := [
  756, 1044, 2158, 4864, 12824, 18886, 6256, 2710, 1263, 720, 720, 993, 2050, 4603, 11871, 19918,
  6467, 2807, 1293, 710, 710, 936, 1934, 4356, 11164, 20999, 6558, 2805, 1288, 692, 692, 869,
  1784, 3995, 9974, 22377, 6814, 2902, 1325, 690, 689, 800, 1627
]

def certLowerResonanceBandSteps : List Nat :=
  certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps ++ certLowerResonanceBandFinalSteps

private theorem certLowerResonanceBand_entry_valid :
    checkBandChain10D cert10DGlobal 6569988 7062916 certLowerResonanceBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_initial_valid :
    checkBandChain10D cert10DGlobal 7062916 7575458 certLowerResonanceBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lower_valid :
    checkBandChain10D cert10DGlobal 7575458 8091796 certLowerResonanceBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 8091796 8607074 certLowerResonanceBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_central_valid :
    checkBandChain10D cert10DGlobal 8607074 9116686 certLowerResonanceBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 9116686 9570612 certLowerResonanceBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_upper_valid :
    checkBandChain10D cert10DGlobal 9570612 10049264 certLowerResonanceBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_final_valid :
    checkBandChain10D cert10DGlobal 10049264 10467050 certLowerResonanceBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certLowerResonanceBand_valid :
    checkBandChain10D cert10DGlobal certLowerResonanceBandStart certLowerResonanceBandEnd certLowerResonanceBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 6569988 10049264 10467050
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps) certLowerResonanceBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 6569988 9570612 10049264
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps) certLowerResonanceBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 6569988 9116686 9570612
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps) certLowerResonanceBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 6569988 8607074 9116686
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps) certLowerResonanceBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 6569988 8091796 8607074
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps) certLowerResonanceBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 6569988 7575458 8091796
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps) certLowerResonanceBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 6569988 7062916 7575458
    (certLowerResonanceBandEntrySteps) certLowerResonanceBandInitialSteps
    certLowerResonanceBand_entry_valid certLowerResonanceBand_initial_valid) certLowerResonanceBand_lower_valid) certLowerResonanceBand_lowermid_valid) certLowerResonanceBand_central_valid) certLowerResonanceBand_uppermid_valid) certLowerResonanceBand_upper_valid) certLowerResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity10D
