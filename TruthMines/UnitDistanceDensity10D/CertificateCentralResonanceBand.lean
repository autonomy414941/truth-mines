import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateCentralResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
central hypermetric resonance regime `[10467050 / 16384, 14070792 / 16384]` (`343` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certCentralResonanceBandStart : Nat := 10467050

def certCentralResonanceBandEnd : Nat := 14070792

private def certCentralResonanceBandEntrySteps : List Nat := [
  3623, 8832, 23732, 7071, 2999, 1363, 691, 692, 741, 1496, 3315, 7941, 24796, 7286, 3080, 1394,
  695, 682, 682, 1362, 3003, 7080, 23643, 8850, 3636, 1628, 780, 521, 521, 865, 1835, 4129,
  10363, 21768, 6763, 2886, 1309, 647, 559, 559, 1069, 2326
]

private def certCentralResonanceBandInitialSteps : List Nat := [
  5328, 14710, 16895, 5829, 2526, 1153, 581, 582, 596, 1194, 2621, 6071, 18052, 13589, 5060, 2219,
  1020, 530, 531, 596, 1211, 2681, 6272, 19547, 12453, 4713, 2064, 946, 495, 496, 585, 1192,
  2638, 6158, 18876, 13029, 4872, 2129, 974, 501, 501, 563, 1141
]

private def certCentralResonanceBandLowerSteps : List Nat := [
  2519, 5848, 17249, 14514, 5251, 2284, 1040, 524, 524, 547, 1102, 2427, 5610, 16085, 15620, 5514,
  2391, 1087, 543, 543, 546, 1096, 2411, 5565, 15846, 15832, 5568, 2415, 1100, 550, 550, 557,
  1117, 2457, 5675, 16311, 15345, 5466, 2377, 1085, 549, 550, 579
]

private def certCentralResonanceBandLowerMidSteps : List Nat := [
  1164, 2561, 5933, 17492, 14181, 5195, 2271, 1042, 541, 542, 615, 1243, 2739, 6383, 19733, 12110,
  4654, 2052, 954, 524, 524, 679, 1390, 3076, 7267, 24403, 8210, 3395, 1520, 736, 553, 553,
  1003, 2170, 4969, 13447, 18458, 6075, 2612, 1194, 625, 625, 741
]

private def certCentralResonanceBandCentralSteps : List Nat := [
  1513, 3369, 8125, 24705, 7197, 3039, 1379, 702, 702, 765, 1550, 3447, 8337, 24409, 7162, 3031,
  1380, 716, 716, 824, 1677, 3739, 9183, 23334, 6986, 2970, 1361, 726, 727, 897, 1836, 4112,
  10327, 21921, 6752, 2887, 1333, 739, 739, 985, 2033, 4580, 11883
]

private def certCentralResonanceBandUpperMidSteps : List Nat := [
  20078, 6433, 2771, 1293, 758, 758, 1101, 2299, 5226, 14311, 17390, 5923, 2580, 1224, 792, 792,
  1284, 2727, 6305, 19316, 12519, 4777, 2131, 1059, 1047, 1048, 2099, 4699, 12491, 19580, 6280, 2711,
  1293, 912, 912, 1597, 3469, 8371, 24482, 7140, 3038, 1434, 943
]

private def certCentralResonanceBandUpperSteps : List Nat := [
  943, 1567, 3372, 8073, 24829, 7219, 3074, 1459, 1001, 1001, 1717, 3722, 9083, 23546, 7010, 3003,
  1444, 1092, 1092, 1990, 4382, 11174, 21005, 6583, 2852, 1401, 1311, 1313, 2611, 5946, 17582, 14228,
  5215, 2337, 1242, 1242, 1539, 3179, 7454, 25502, 7423, 3176, 1553
]

private def certCentralResonanceBandFinalSteps : List Nat := [
  1388, 1390, 2722, 6196, 18745, 13116, 4952, 2253, 1280, 1279, 1789, 3758, 9083, 23431, 7073, 3066,
  1549, 1546, 1680, 3429, 8092, 24890, 7201, 3103, 1582, 1579, 1808, 3743, 9067, 23704, 7016, 3045,
  1588, 1586, 1921, 4003, 9851, 22720, 6866, 3002, 1603, 1601, 2044
]

def certCentralResonanceBandSteps : List Nat :=
  certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps ++ certCentralResonanceBandFinalSteps

private theorem certCentralResonanceBand_entry_valid :
    checkBandChain10D cert10DGlobal 10467050 10881476 certCentralResonanceBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_initial_valid :
    checkBandChain10D cert10DGlobal 10881476 11288916 certCentralResonanceBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lower_valid :
    checkBandChain10D cert10DGlobal 11288916 11698454 certCentralResonanceBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 11698454 12110762 certCentralResonanceBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_central_valid :
    checkBandChain10D cert10DGlobal 12110762 12560352 certCentralResonanceBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 12560352 13035138 certCentralResonanceBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_upper_valid :
    checkBandChain10D cert10DGlobal 13035138 13548112 certCentralResonanceBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certCentralResonanceBand_final_valid :
    checkBandChain10D cert10DGlobal 13548112 14070792 certCentralResonanceBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certCentralResonanceBand_valid :
    checkBandChain10D cert10DGlobal certCentralResonanceBandStart certCentralResonanceBandEnd certCentralResonanceBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 10467050 13548112 14070792
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandUpperSteps) certCentralResonanceBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 10467050 13035138 13548112
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps) certCentralResonanceBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 10467050 12560352 13035138
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps) certCentralResonanceBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 10467050 12110762 12560352
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps ++ certCentralResonanceBandLowerMidSteps) certCentralResonanceBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 10467050 11698454 12110762
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerSteps) certCentralResonanceBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 10467050 11288916 11698454
    (certCentralResonanceBandEntrySteps ++ certCentralResonanceBandInitialSteps) certCentralResonanceBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 10467050 10881476 11288916
    (certCentralResonanceBandEntrySteps) certCentralResonanceBandInitialSteps
    certCentralResonanceBand_entry_valid certCentralResonanceBand_initial_valid) certCentralResonanceBand_lower_valid) certCentralResonanceBand_lowermid_valid) certCentralResonanceBand_central_valid) certCentralResonanceBand_uppermid_valid) certCentralResonanceBand_upper_valid) certCentralResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity10D
