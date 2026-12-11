import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateSecondaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
secondary Bessel trough oscillation `[3461956 / 16384, 6569988 / 16384]` (`343` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certSecondaryTroughBandStart : Nat := 3461956

def certSecondaryTroughBandEnd : Nat := 6569988

private def certSecondaryTroughBandEntrySteps : List Nat := [
  890, 1900, 4192, 10129, 20858, 7104, 3105, 1431, 690, 403, 403, 540, 1077, 2308, 5141, 13141,
  17495, 6314, 2797, 1298, 637, 412, 412, 627, 1274, 2745, 6191, 17918, 13128, 5072, 2261, 1050,
  534, 489, 489, 931, 1989, 4427, 10984, 20223, 6810, 2964
]

private def certSecondaryTroughBandInitialSteps : List Nat := [
  1359, 656, 403, 403, 590, 1202, 2608, 5917, 16350, 14526, 5473, 2431, 1123, 551, 373, 373,
  601, 1241, 2699, 6137, 17204, 13659, 5248, 2340, 1082, 529, 345, 344, 535, 1096, 2373, 5331,
  13975, 16817, 6078, 2683, 1235, 592, 342, 342, 453, 906, 1946
]

private def certSecondaryTroughBandLowerSteps : List Nat := [
  4313, 10863, 20604, 6786, 2934, 1334, 631, 356, 356, 465, 938, 2034, 4565, 11528, 19797, 6636,
  2880, 1313, 627, 366, 367, 507, 1029, 2235, 5038, 13124, 17992, 6261, 2737, 1254, 607, 384,
  384, 587, 1207, 2631, 5999, 16855, 14158, 5345, 2371, 1097, 548
]

private def certSecondaryTroughBandLowerMidSteps : List Nat := [
  434, 434, 779, 1646, 3630, 8621, 22994, 7417, 3195, 1461, 703, 427, 427, 618, 1258, 2732,
  6230, 17705, 13413, 5080, 2245, 1037, 530, 530, 550, 1089, 2366, 5379, 14575, 16669, 5895, 2578,
  1183, 585, 454, 454, 815, 1732, 3853, 9347, 22445, 7139, 3066
]

private def certSecondaryTroughBandCentralSteps : List Nat := [
  1395, 670, 414, 414, 622, 1281, 2806, 6468, 19213, 12120, 4743, 2112, 977, 495, 470, 470,
  910, 1959, 4382, 10933, 20488, 6775, 2933, 1337, 638, 377, 377, 530, 1078, 2344, 5303, 14112,
  16960, 6019, 2638, 1217, 582, 361, 361, 552, 1146, 2522, 5798
]

private def certSecondaryTroughBandUpperMidSteps : List Nat := [
  16499, 14874, 5431, 2379, 1084, 526, 357, 357, 592, 1244, 2745, 6355, 19034, 12459, 4805, 2125,
  975, 484, 393, 393, 724, 1547, 3440, 8200, 23937, 7393, 3152, 1426, 676, 392, 393, 545,
  1113, 2433, 5551, 15278, 15955, 5727, 2509, 1151, 569, 437, 437
]

private def certSecondaryTroughBandUpperSteps : List Nat := [
  781, 1658, 3682, 8852, 23045, 7260, 3113, 1418, 687, 455, 456, 734, 1529, 3372, 7964, 24053,
  7514, 3238, 1465, 714, 525, 525, 926, 1977, 4454, 11352, 20424, 6595, 2841, 1302, 666, 665,
  709, 1417, 3112, 7317, 24080, 8252, 3460, 1572, 783, 696, 696
]

private def certSecondaryTroughBandFinalSteps : List Nat := [
  1335, 2902, 6742, 21048, 10746, 4297, 1931, 939, 669, 669, 1152, 2447, 5564, 15402, 15936, 5703,
  2510, 1188, 712, 712, 1040, 2150, 4814, 12465, 18999, 6387, 2786, 1313, 769, 769, 1087, 2236,
  5008, 13127, 18234, 6244, 2737, 1303, 806, 806, 1219, 2532, 5830
]

def certSecondaryTroughBandSteps : List Nat :=
  certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps ++ certSecondaryTroughBandFinalSteps

private theorem certSecondaryTroughBand_entry_valid :
    checkBandChain10D cert10DGlobal 3461956 3867522 certSecondaryTroughBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_initial_valid :
    checkBandChain10D cert10DGlobal 3867522 4188464 certSecondaryTroughBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lower_valid :
    checkBandChain10D cert10DGlobal 4188464 4592550 certSecondaryTroughBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 4592550 4999990 certSecondaryTroughBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_central_valid :
    checkBandChain10D cert10DGlobal 4999990 5334594 certSecondaryTroughBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 5334594 5726786 certSecondaryTroughBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_upper_valid :
    checkBandChain10D cert10DGlobal 5726786 6139458 certSecondaryTroughBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certSecondaryTroughBand_final_valid :
    checkBandChain10D cert10DGlobal 6139458 6569988 certSecondaryTroughBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certSecondaryTroughBand_valid :
    checkBandChain10D cert10DGlobal certSecondaryTroughBandStart certSecondaryTroughBandEnd certSecondaryTroughBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 3461956 6139458 6569988
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandUpperSteps) certSecondaryTroughBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 3461956 5726786 6139458
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps) certSecondaryTroughBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 3461956 5334594 5726786
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps) certSecondaryTroughBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 3461956 4999990 5334594
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps ++ certSecondaryTroughBandLowerMidSteps) certSecondaryTroughBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 3461956 4592550 4999990
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerSteps) certSecondaryTroughBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 3461956 4188464 4592550
    (certSecondaryTroughBandEntrySteps ++ certSecondaryTroughBandInitialSteps) certSecondaryTroughBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 3461956 3867522 4188464
    (certSecondaryTroughBandEntrySteps) certSecondaryTroughBandInitialSteps
    certSecondaryTroughBand_entry_valid certSecondaryTroughBand_initial_valid) certSecondaryTroughBand_lower_valid) certSecondaryTroughBand_lowermid_valid) certSecondaryTroughBand_central_valid) certSecondaryTroughBand_uppermid_valid) certSecondaryTroughBand_upper_valid) certSecondaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity10D
