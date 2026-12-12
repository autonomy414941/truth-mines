import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
primary Bessel trough and recovery `[243776 / 16384, 3461956 / 16384]` (`343` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certPrimaryTroughBandStart : Nat := 243776

def certPrimaryTroughBandEnd : Nat := 3461956

private def certPrimaryTroughBandEntrySteps : List Nat := [
  738, 746, 754, 760, 765, 769, 772, 775, 776, 776, 775, 773, 771, 4834, 4888, 5032,
  5221, 5506, 5485, 5095, 4514, 3960, 3618, 3646, 3699, 4215, 5229, 6702, 8239, 7411, 5488, 3890,
  2837, 2327, 2339, 2466, 3240, 4723, 7121, 10209, 8588, 5600
]

private def certPrimaryTroughBandInitialSteps : List Nat := [
  3500, 2195, 1440, 1080, 1082, 1131, 1582, 2480, 4063, 7015, 11482, 9892, 5842, 3350, 1915, 1095,
  628, 365, 223, 159, 159, 172, 259, 434, 753, 1321, 2333, 4148, 7454, 12979, 9802, 5441,
  3028, 1728, 1066, 856, 857, 1140, 1892, 3364, 6176, 12084, 12475
]

private def certPrimaryTroughBandLowerSteps : List Nat := [
  6549, 3523, 2043, 1512, 1514, 1995, 3439, 6475, 12851, 12554, 6373, 3431, 2124, 2124, 2204, 3657,
  6936, 14129, 11870, 6024, 3239, 2229, 2231, 2978, 5452, 11332, 15683, 7323, 3775, 2367, 2367, 2831,
  5105, 10615, 16689, 7628, 3857, 2328, 2326, 2637, 4731, 9817, 18136
]

private def certPrimaryTroughBandLowerMidSteps : List Nat := [
  7825, 3825, 2213, 2210, 2430, 4438, 9426, 18847, 8002, 3832, 2086, 1803, 1807, 3063, 6192, 14344,
  13976, 6062, 2954, 1610, 1395, 1397, 2370, 4740, 10494, 18332, 7322, 3392, 1686, 983, 983, 1158,
  2169, 4490, 10175, 18892, 7466, 3422, 1648, 836, 523, 524, 697
]

private def certPrimaryTroughBandCentralSteps : List Nat := [
  1329, 2732, 5858, 14195, 14793, 6077, 2822, 1352, 661, 346, 255, 255, 403, 791, 1630, 3426,
  7536, 19365, 9971, 4314, 2016, 975, 516, 458, 458, 819, 1674, 3557, 8004, 21735, 8228, 3665,
  1747, 906, 705, 706, 1187, 2406, 5176, 12524, 17119, 6613, 3032
]

private def certPrimaryTroughBandUpperMidSteps : List Nat := [
  1500, 917, 917, 1233, 2404, 5126, 12338, 17324, 6679, 3072, 1548, 1045, 1046, 1584, 3163, 6916,
  18219, 11680, 4849, 2291, 1263, 1262, 1458, 2830, 6170, 16212, 13904, 5539, 2578, 1364, 1363, 1401,
  2679, 5794, 14840, 15233, 5923, 2730, 1402, 1160, 1161, 2060, 4320
]

private def certPrimaryTroughBandUpperSteps : List Nat := [
  10134, 20171, 7286, 3269, 1599, 979, 979, 1356, 2690, 5858, 15041, 15189, 5782, 2617, 1284, 837,
  838, 1282, 2614, 5783, 15252, 15180, 5779, 2605, 1249, 709, 710, 891, 1756, 3776, 8812, 22066,
  7568, 3313, 1541, 764, 507, 507, 785, 1592, 3432, 7893, 23052
]

private def certPrimaryTroughBandFinalSteps : List Nat := [
  7871, 3428, 1584, 759, 416, 416, 478, 927, 1961, 4291, 10278, 20311, 7222, 3136, 1435, 677,
  359, 359, 392, 766, 1635, 3595, 8458, 22878, 7553, 3267, 1494, 704, 370, 370, 390, 758,
  1615, 3545, 8308, 23000, 7612, 3295, 1510, 718, 390, 390, 454
]

def certPrimaryTroughBandSteps : List Nat :=
  certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps ++ certPrimaryTroughBandFinalSteps

private theorem certPrimaryTroughBand_entry_valid :
    checkBandChain10D cert10DGlobal 243776 555920 certPrimaryTroughBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_initial_valid :
    checkBandChain10D cert10DGlobal 555920 856800 certPrimaryTroughBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lower_valid :
    checkBandChain10D cert10DGlobal 856800 1370806 certPrimaryTroughBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 1370806 1814884 certPrimaryTroughBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_central_valid :
    checkBandChain10D cert10DGlobal 1814884 2219558 certPrimaryTroughBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 2219558 2652552 certPrimaryTroughBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_upper_valid :
    checkBandChain10D cert10DGlobal 2652552 3123206 certPrimaryTroughBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_final_valid :
    checkBandChain10D cert10DGlobal 3123206 3461956 certPrimaryTroughBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certPrimaryTroughBand_valid :
    checkBandChain10D cert10DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 243776 3123206 3461956
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps) certPrimaryTroughBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 243776 2652552 3123206
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps) certPrimaryTroughBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 243776 2219558 2652552
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps) certPrimaryTroughBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 243776 1814884 2219558
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps) certPrimaryTroughBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 243776 1370806 1814884
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps) certPrimaryTroughBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 243776 856800 1370806
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps) certPrimaryTroughBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 243776 555920 856800
    (certPrimaryTroughBandEntrySteps) certPrimaryTroughBandInitialSteps
    certPrimaryTroughBand_entry_valid certPrimaryTroughBand_initial_valid) certPrimaryTroughBand_lower_valid) certPrimaryTroughBand_lowermid_valid) certPrimaryTroughBand_central_valid) certPrimaryTroughBand_uppermid_valid) certPrimaryTroughBand_upper_valid) certPrimaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity10D
