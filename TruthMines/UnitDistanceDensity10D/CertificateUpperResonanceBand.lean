import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateUpperResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper hypermetric resonance regime `[14070792 / 16384, 20038478 / 16384]` (`343` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certUpperResonanceBandStart : Nat := 14070792

def certUpperResonanceBandEnd : Nat := 20038478

private def certUpperResonanceBandEntrySteps : List Nat := [
  4291, 10763, 21604, 6691, 2950, 1622, 1620, 2185, 4628, 11901, 20257, 6472, 2882, 1646, 1645, 2357,
  5049, 13451, 18508, 6164, 2783, 1681, 1680, 2587, 5630, 15877, 15960, 5659, 2613, 1756, 1757, 2991,
  6703, 21381, 10907, 4386, 2178, 2169, 2334, 4837, 12510, 19511
]

private def certUpperResonanceBandInitialSteps : List Nat := [
  6394, 2910, 1876, 1876, 3087, 6892, 22270, 10200, 4170, 2162, 2156, 2660, 5668, 16097, 15920, 5643,
  2672, 2364, 2374, 4759, 12226, 20046, 6448, 2969, 2198, 2203, 4058, 9748, 22982, 6961, 3164, 2224,
  2227, 3975, 9433, 23362, 7043, 3211, 2323, 2328, 4237, 10242, 22361
]

private def certUpperResonanceBandLowerSteps : List Nat := [
  6893, 3180, 2495, 2504, 4777, 12089, 20171, 6535, 3083, 2915, 2937, 6091, 17757, 14271, 5358, 2737,
  2725, 3315, 7175, 23752, 9107, 3955, 2536, 2538, 4232, 10013, 22614, 7012, 3308, 3276, 3335, 7096,
  23070, 9701, 4154, 2724, 2728, 4709, 11659, 20891, 6659, 3246, 3221
]

private def certUpperResonanceBandLowerMidSteps : List Nat := [
  3689, 8106, 25285, 7402, 3499, 3462, 3722, 8136, 25245, 7418, 3530, 3495, 3840, 8448, 24843, 7372,
  3545, 3510, 3970, 8801, 24392, 7317, 3558, 3526, 4104, 9178, 23914, 7259, 3573, 3542, 4245, 9583,
  23406, 7195, 3589, 3560, 4393, 10023, 22861, 7126, 3605, 3578, 4550
]

private def certUpperResonanceBandCentralSteps : List Nat := [
  10503, 22274, 7049, 3623, 3598, 4717, 11035, 21810, 6899, 3636, 3616, 5049, 12323, 20363, 6687, 3641,
  3626, 5316, 13339, 19213, 6514, 3666, 3657, 5605, 14519, 17931, 6308, 3706, 3702, 5972, 16170, 16231,
  6004, 3780, 3787, 6552, 19176, 13389, 5415, 4107, 4146, 8272, 25422
]

private def certUpperResonanceBandUpperMidSteps : List Nat := [
  7616, 4047, 4023, 5793, 14993, 17450, 6304, 4000, 4010, 7034, 21679, 11251, 4975, 4874, 5348, 12802,
  19857, 6774, 4126, 4129, 7006, 21236, 11633, 5151, 5040, 5654, 14059, 18693, 6560, 4382, 4408, 8277,
  25774, 7693, 4388, 4380, 7121, 22040, 11193, 5093, 5001, 6090, 15845
]

private def certUpperResonanceBandUpperSteps : List Nat := [
  16831, 6300, 4935, 5014, 10701, 22657, 7282, 4600, 4618, 8361, 25719, 7785, 4642, 4646, 7995, 26235,
  7897, 4708, 4712, 8129, 26067, 7893, 4776, 4785, 8395, 25720, 7860, 4849, 4864, 8714, 25303, 7817,
  4930, 4953, 9080, 24828, 7804, 5089, 5128, 9883, 24049, 7571, 5271
]

private def certUpperResonanceBandFinalSteps : List Nat := [
  5337, 10907, 22746, 7406, 5496, 5592, 12092, 21301, 7219, 5848, 5997, 14039, 19066, 6902, 6614, 6976,
  19524, 13645, 5980, 5846, 7514, 22960, 10793, 5514, 5466, 8417, 26147, 8038, 5708, 5800, 12324, 21086,
  7308, 6878, 7201, 20357, 12960, 5977, 5871, 8151, 26488, 8241, 5931
]

def certUpperResonanceBandSteps : List Nat :=
  certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps ++ certUpperResonanceBandFinalSteps

private theorem certUpperResonanceBand_entry_valid :
    checkBandChain10D cert10DGlobal 14070792 14659944 certUpperResonanceBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_initial_valid :
    checkBandChain10D cert10DGlobal 14659944 15276182 certUpperResonanceBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lower_valid :
    checkBandChain10D cert10DGlobal 15276182 15921270 certUpperResonanceBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 15921270 16652060 certUpperResonanceBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_central_valid :
    checkBandChain10D cert10DGlobal 16652060 17436756 certUpperResonanceBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 17436756 18232360 certUpperResonanceBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_upper_valid :
    checkBandChain10D cert10DGlobal 18232360 19111152 certUpperResonanceBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certUpperResonanceBand_final_valid :
    checkBandChain10D cert10DGlobal 19111152 20038478 certUpperResonanceBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certUpperResonanceBand_valid :
    checkBandChain10D cert10DGlobal certUpperResonanceBandStart certUpperResonanceBandEnd certUpperResonanceBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 14070792 19111152 20038478
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandUpperSteps) certUpperResonanceBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 14070792 18232360 19111152
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps) certUpperResonanceBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 14070792 17436756 18232360
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps) certUpperResonanceBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 14070792 16652060 17436756
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps ++ certUpperResonanceBandLowerMidSteps) certUpperResonanceBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 14070792 15921270 16652060
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerSteps) certUpperResonanceBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 14070792 15276182 15921270
    (certUpperResonanceBandEntrySteps ++ certUpperResonanceBandInitialSteps) certUpperResonanceBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 14070792 14659944 15276182
    (certUpperResonanceBandEntrySteps) certUpperResonanceBandInitialSteps
    certUpperResonanceBand_entry_valid certUpperResonanceBand_initial_valid) certUpperResonanceBand_lower_valid) certUpperResonanceBand_lowermid_valid) certUpperResonanceBand_central_valid) certUpperResonanceBand_uppermid_valid) certUpperResonanceBand_upper_valid) certUpperResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity10D
