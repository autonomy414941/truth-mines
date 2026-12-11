import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
far-asymptotic tail approach up to `tTail = 4096` `[52275562 / 16384, 67108864 / 16384]` (`343` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certFarAsymptoticBandStart : Nat := 52275562

def certFarAsymptoticBandEnd : Nat := 67108864

private def certFarAsymptoticBandEntrySteps : List Nat := [
  28662, 13925, 14140, 27668, 16003, 21074, 18209, 15092, 29909, 14002, 14959, 25734, 17239, 26060, 14809, 13986,
  29700, 15220, 18529, 20745, 15936, 27991, 14120, 14072, 28217, 16102, 21252, 18247, 15166, 31314, 15010, 17775,
  21821, 16279, 28612, 14150, 14376, 27597, 16977, 24464, 15882, 14395
]

private def certFarAsymptoticBandInitialSteps : List Nat := [
  30432, 15538, 19284, 20158, 15818, 29738, 14212, 15125, 25847, 17334, 27281, 14531, 14200, 28751, 16356, 21928,
  17744, 15057, 31166, 15379, 18691, 20836, 16058, 29428, 14248, 14999, 26204, 17459, 27299, 14577, 14364, 28691,
  17211, 25163, 15681, 14476, 30039, 16420, 21976, 17896, 15182, 31153, 15946
]

private def certFarAsymptoticBandLowerSteps : List Nat := [
  20290, 19400, 15678, 31518, 15830, 19876, 19816, 15817, 31571, 15820, 19812, 19891, 15850, 31546, 15822, 19787,
  19927, 15871, 31552, 15874, 19924, 19801, 15842, 31516, 15924, 20055, 19683, 15815, 31473, 15965, 20158, 19593,
  15797, 31435, 16206, 20891, 19064, 15663, 31348, 16602, 22289, 17881, 15299
]

private def certFarAsymptoticBandLowerMidSteps : List Nat := [
  30972, 16821, 23091, 17279, 15119, 30703, 16998, 23755, 16822, 14990, 30445, 17179, 24457, 16377, 14876, 30136,
  17407, 25384, 15852, 14766, 29663, 17784, 27015, 15128, 14752, 28569, 18133, 29278, 14756, 15582, 25966, 17573,
  30010, 14923, 16373, 24539, 17252, 30528, 15319, 17568, 22989, 16881, 31876
]

private def certFarAsymptoticBandCentralSteps : List Nat := [
  17181, 24193, 16746, 15101, 30189, 18440, 29915, 15030, 16411, 24754, 17335, 31685, 16613, 21849, 18509, 15647,
  30947, 17872, 27092, 15322, 15004, 28372, 18156, 30609, 15435, 17743, 22840, 16903, 31762, 17382, 24779, 16451,
  15104, 29788, 18489, 30302, 15319, 17251, 23554, 17108, 31804, 17692, 26068
]

private def certFarAsymptoticBandUpperMidSteps : List Nat := [
  15919, 15134, 29081, 18334, 31671, 16808, 22265, 18385, 15719, 30765, 18704, 31289, 16273, 20251, 20213, 16268,
  31269, 18765, 30949, 15945, 19071, 21487, 16636, 31491, 18594, 30056, 15420, 17154, 24002, 17289, 31802, 18362,
  28863, 15255, 15974, 26136, 17793, 31973, 18256, 28274, 15326, 15691, 26872
]

private def certFarAsymptoticBandUpperSteps : List Nat := [
  17968, 32167, 19053, 32218, 18501, 29487, 15439, 16657, 25110, 17598, 31891, 19020, 32290, 18892, 31258, 16533,
  20757, 19977, 16322, 31062, 18868, 32260, 19106, 32117, 18392, 28692, 15481, 16149, 26221, 17886, 31928, 19088,
  32278, 19131, 32076, 18385, 28519, 15532, 16112, 26376, 17946, 31907, 19118
]

private def certFarAsymptoticBandFinalSteps : List Nat := [
  32250, 19201, 32422, 19184, 32315, 19168, 32304, 19172, 32298, 19178, 32293, 19183, 32287, 19189, 32282, 19194,
  32276, 19200, 32271, 19205, 32265, 19211, 32260, 19216, 32254, 19222, 32249, 19227, 32243, 19233, 32238, 19238,
  32232, 19243, 32228, 19248, 32222, 19254, 32217, 19259, 32211, 19265, 4292
]

def certFarAsymptoticBandSteps : List Nat :=
  certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps ++ certFarAsymptoticBandFinalSteps

private theorem certFarAsymptoticBand_entry_valid :
    checkBandChain10D cert10DGlobal 52275562 53926402 certFarAsymptoticBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_initial_valid :
    checkBandChain10D cert10DGlobal 53926402 55666154 certFarAsymptoticBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lower_valid :
    checkBandChain10D cert10DGlobal 55666154 57425698 certFarAsymptoticBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 57425698 59237470 certFarAsymptoticBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_central_valid :
    checkBandChain10D cert10DGlobal 59237470 61074962 certFarAsymptoticBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 61074962 62946530 certFarAsymptoticBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_upper_valid :
    checkBandChain10D cert10DGlobal 62946530 64938066 certFarAsymptoticBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_final_valid :
    checkBandChain10D cert10DGlobal 64938066 67108864 certFarAsymptoticBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certFarAsymptoticBand_valid :
    checkBandChain10D cert10DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 52275562 64938066 67108864
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps) certFarAsymptoticBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 52275562 62946530 64938066
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps) certFarAsymptoticBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 52275562 61074962 62946530
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps) certFarAsymptoticBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 52275562 59237470 61074962
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps) certFarAsymptoticBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 52275562 57425698 59237470
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps) certFarAsymptoticBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 52275562 55666154 57425698
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps) certFarAsymptoticBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 52275562 53926402 55666154
    (certFarAsymptoticBandEntrySteps) certFarAsymptoticBandInitialSteps
    certFarAsymptoticBand_entry_valid certFarAsymptoticBand_initial_valid) certFarAsymptoticBand_lower_valid) certFarAsymptoticBand_lowermid_valid) certFarAsymptoticBand_central_valid) certFarAsymptoticBand_uppermid_valid) certFarAsymptoticBand_upper_valid) certFarAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity10D
