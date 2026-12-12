import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateLowerTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower Hankel asymptotic transition region `[17516974 / 16384, 23444082 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certLowerTransitionBandStart : Nat := 17516974

def certLowerTransitionBandEnd : Nat := 23444082

private def certLowerTransitionBandEntrySteps : List Nat := [
  13470, 11983, 6131, 3437, 2453, 2448, 3165, 5513, 10683, 14735, 7533, 4088, 2652, 2646, 2990, 5030,
  9609, 15737, 8128, 4374, 2788, 2781, 3048, 5093, 9721, 15671, 8110, 4374, 2841, 2835, 3244, 5503,
  10630, 14971, 7634, 4182, 2854, 2850, 3526, 6119, 11950, 13749, 6998
]

private def certLowerTransitionBandInitialSteps : List Nat := [
  3927, 2906, 2906, 3957, 7074, 13924, 11812, 6086, 3575, 3130, 3141, 4863, 9102, 16444, 8535, 4638,
  3145, 3140, 3876, 6754, 13240, 12585, 6464, 3793, 3338, 3352, 5220, 9837, 15883, 8177, 4527, 3288,
  3288, 4422, 7935, 15503, 10316, 5472, 3533, 3520, 4059, 6975, 13641, 12305
]

private def certLowerTransitionBandLowerSteps : List Nat := [
  6371, 3871, 3845, 3950, 6593, 12807, 13185, 6790, 4063, 3947, 3978, 6557, 12702, 13333, 6872, 4133,
  4100, 4150, 6958, 13591, 12581, 6519, 4061, 4037, 4449, 7631, 14953, 11235, 5949, 3966, 3955, 4884,
  8668, 16768, 9323, 5178, 4011, 4020, 5840, 10946, 15315, 7859, 4649
]

private def certLowerTransitionBandLowerMidSteps : List Nat := [
  4528, 4576, 7658, 14951, 11390, 6076, 4210, 4203, 5493, 9984, 16312, 8421, 4929, 4679, 4728, 7850,
  15293, 11143, 6018, 4383, 4385, 6077, 11301, 15183, 7831, 4816, 4775, 5276, 9181, 17189, 8979, 5244,
  5044, 5106, 8591, 16608, 9918, 5623, 4894, 4936, 7892, 15289, 11373, 6212
]

private def certLowerTransitionBandCentralSteps : List Nat := [
  4808, 4825, 7160, 13720, 13115, 6932, 4901, 4898, 6703, 12579, 14307, 7462, 5040, 5025, 6546, 12124,
  14813, 7706, 5152, 5133, 6624, 12256, 14742, 7690, 5225, 5211, 6878, 12834, 14231, 7485, 5289, 5287,
  7310, 13838, 13291, 7118, 5406, 5425, 8047, 15475, 11702, 6537, 5800
]

private def certLowerTransitionBandUpperMidSteps : List Nat := [
  5875, 9725, 17410, 9097, 5763, 5716, 6971, 12801, 14506, 7685, 5675, 5688, 8300, 15915, 11445, 6552,
  6423, 6605, 11612, 15804, 8293, 5858, 5856, 8236, 15707, 11824, 6753, 6613, 6910, 12305, 15344, 8102,
  6098, 6127, 9239, 17714, 9966, 6324, 6270, 7899, 14820, 12969, 7247, 6910
]

private def certLowerTransitionBandUpperSteps : List Nat := [
  7078, 12482, 15365, 8176, 6446, 6507, 10264, 17615, 9242, 6440, 6440, 9153, 17483, 10497, 6676, 6619,
  8489, 16032, 12026, 7105, 6980, 8044, 14860, 13260, 7521, 7338, 7874, 14315, 13869, 7758, 7544, 7896,
  14287, 13964, 7825, 7609, 8032, 14586, 13734, 7785, 7586, 8285, 15240
]

private def certLowerTransitionBandFinalSteps : List Nat := [
  13248, 7675, 7513, 8642, 16118, 12450, 7508, 7395, 9117, 17210, 11448, 7362, 7310, 9863, 18685, 10067,
  7383, 7436, 11499, 17284, 9224, 7785, 7957, 13653, 15173, 8458, 8202, 8951, 16583, 12344, 7758, 7682,
  10222, 18812, 10012, 7848, 7971, 13137, 15904, 8801, 8508, 9245, 17141, 12015
]
def certLowerTransitionBandSteps : List Nat :=
  certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps ++ certLowerTransitionBandFinalSteps

private theorem certLowerTransitionBand_entry_valid :
    checkBandChain12D cert12DGlobal 17516974 18093528 certLowerTransitionBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_initial_valid :
    checkBandChain12D cert12DGlobal 18093528 18700744 certLowerTransitionBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lower_valid :
    checkBandChain12D cert12DGlobal 18700744 19337930 certLowerTransitionBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 19337930 20055026 certLowerTransitionBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_central_valid :
    checkBandChain12D cert12DGlobal 20055026 20788326 certLowerTransitionBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 20788326 21614230 certLowerTransitionBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_upper_valid :
    checkBandChain12D cert12DGlobal 21614230 22486884 certLowerTransitionBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerTransitionBand_final_valid :
    checkBandChain12D cert12DGlobal 22486884 23444082 certLowerTransitionBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certLowerTransitionBand_valid :
    checkBandChain12D cert12DGlobal certLowerTransitionBandStart certLowerTransitionBandEnd certLowerTransitionBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 17516974 22486884 23444082
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandUpperSteps) certLowerTransitionBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 17516974 21614230 22486884
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps) certLowerTransitionBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 17516974 20788326 21614230
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps) certLowerTransitionBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 17516974 20055026 20788326
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps ++ certLowerTransitionBandLowerMidSteps) certLowerTransitionBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 17516974 19337930 20055026
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerSteps) certLowerTransitionBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 17516974 18700744 19337930
    (certLowerTransitionBandEntrySteps ++ certLowerTransitionBandInitialSteps) certLowerTransitionBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 17516974 18093528 18700744
    (certLowerTransitionBandEntrySteps) certLowerTransitionBandInitialSteps
    certLowerTransitionBand_entry_valid certLowerTransitionBand_initial_valid) certLowerTransitionBand_lower_valid) certLowerTransitionBand_lowermid_valid) certLowerTransitionBand_central_valid) certLowerTransitionBand_uppermid_valid) certLowerTransitionBand_upper_valid) certLowerTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity12D
