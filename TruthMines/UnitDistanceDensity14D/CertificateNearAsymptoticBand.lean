import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-asymptotic oscillatory decay region `[27558840 / 16384, 38374800 / 16384]` (`412` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certNearAsymptoticBandStart : Nat := 27558840

def certNearAsymptoticBandEnd : Nat := 38374800

private def certNearAsymptoticBandEntrySteps : List Nat := [
  8951, 25252, 8741, 8040, 8518, 24087, 9818, 6953, 7112, 15597, 17266, 7398, 7183, 9551, 24477, 8630,
  8139, 8892, 25427, 8829, 8292, 8889, 25454, 8847, 8310, 8942, 25399, 8849, 8315, 9001, 25336, 8849,
  8320, 9060, 25273, 8849, 8324, 9119, 25209, 8850, 8328, 9178, 25146, 8850, 8332, 9237, 25082, 8850,
  8337, 9296, 25018
]

private def certNearAsymptoticBandInitialSteps : List Nat := [
  8851, 8341, 9354, 25120, 8814, 8320, 9597, 24850, 8778, 8298, 9674, 24760, 8775, 8301, 9738, 24689,
  8776, 8305, 9800, 24621, 8777, 8310, 9862, 24552, 8778, 8315, 9923, 24485, 8780, 8320, 9985, 24417,
  8781, 8326, 10048, 24347, 8782, 8331, 10109, 24279, 8784, 8336, 10171, 24210, 8785, 8342, 10233, 24142,
  8787, 8347, 10296, 24071
]

private def certNearAsymptoticBandLowerSteps : List Nat := [
  8789, 8352, 10358, 24003, 8829, 8393, 10597, 23897, 8740, 8332, 10726, 23736, 8729, 8328, 10802, 23648,
  8729, 8333, 10871, 23571, 8731, 8339, 10939, 23494, 8733, 8345, 11007, 23418, 8735, 8352, 11075, 23342,
  8737, 8358, 11144, 23264, 8739, 8364, 11212, 23189, 8741, 8371, 11282, 23110, 8743, 8377, 11351, 23033,
  8745, 8383, 11420
]

private def certNearAsymptoticBandLowerMidSteps : List Nat := [
  22956, 8748, 8390, 11492, 22875, 8749, 8396, 11561, 22798, 8792, 8441, 11842, 22635, 8719, 8394, 12015,
  22424, 8705, 8390, 12117, 22306, 8703, 8394, 12200, 22213, 8705, 8401, 12282, 22121, 8707, 8409, 12365,
  22029, 8709, 8416, 12447, 21937, 8712, 8423, 12530, 21845, 8714, 8431, 12615, 21751, 8716, 8438, 12700,
  21656, 8719, 8446, 12787
]

private def certNearAsymptoticBandCentralSteps : List Nat := [
  21560, 8721, 8454, 12875, 21463, 8723, 8462, 12966, 21363, 8725, 8469, 13057, 21262, 8771, 8520, 13413,
  21016, 8712, 8490, 13672, 20716, 8695, 8487, 13842, 20525, 8690, 8492, 13981, 20372, 8689, 8500, 14109,
  20233, 8691, 8508, 14238, 20094, 8692, 8518, 14368, 19954, 8694, 8528, 14504, 19809, 8695, 8538, 14643,
  19661, 8697, 8549
]

private def certNearAsymptoticBandUpperMidSteps : List Nat := [
  14791, 19504, 8699, 8560, 14947, 19339, 8700, 8571, 15110, 19167, 8702, 8584, 15286, 18983, 8704, 8596,
  15474, 18788, 8705, 8610, 15874, 18526, 8735, 8676, 16544, 17830, 8718, 8701, 17216, 17157, 8719, 8746,
  18022, 16379, 8743, 8829, 19198, 15295, 8841, 9032, 21504, 13342, 9496, 10062, 26208, 9581, 9189, 14045,
  20663, 9003, 8858, 15913
]

private def certNearAsymptoticBandUpperSteps : List Nat := [
  18561, 8878, 8841, 17349, 17090, 8860, 8920, 19024, 15506, 8971, 9177, 22123, 12909, 10187, 11084, 24664,
  9468, 9155, 14802, 19840, 9035, 8945, 16904, 17582, 8960, 9065, 19487, 15279, 9253, 9568, 25336, 10839,
  10063, 13592, 21497, 9239, 9101, 16935, 17741, 9098, 9177, 20326, 14582, 9595, 10084, 26702, 9793, 9422,
  15202, 19629, 9190
]

private def certNearAsymptoticBandFinalSteps : List Nat := [
  9159, 18589, 16159, 9288, 9537, 24125, 11699, 10631, 13412, 21800, 9367, 9232, 17377, 17357, 9253, 9396,
  21986, 13289, 10985, 12270, 23353, 9534, 9332, 16847, 17921, 9294, 9405, 21472, 13721, 10617, 11733, 24365,
  9669, 9452, 17266, 17672, 9442, 9626, 23655, 12245, 11002, 13825, 21554, 9515, 9442, 19123, 15914, 9781,
  10219, 27033, 9999, 9663
]
def certNearAsymptoticBandSteps : List Nat :=
  certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps ++ certNearAsymptoticBandFinalSteps

private theorem certNearAsymptoticBand_entry_valid :
    checkBandChain14D cert14DGlobal 27558840 28862844 certNearAsymptoticBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_initial_valid :
    checkBandChain14D cert14DGlobal 28862844 30202390 certNearAsymptoticBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lower_valid :
    checkBandChain14D cert14DGlobal 30202390 31496062 certNearAsymptoticBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 31496062 32838594 certNearAsymptoticBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_central_valid :
    checkBandChain14D cert14DGlobal 32838594 34153406 certNearAsymptoticBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 34153406 35524336 certNearAsymptoticBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_upper_valid :
    checkBandChain14D cert14DGlobal 35524336 36917596 certNearAsymptoticBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_final_valid :
    checkBandChain14D cert14DGlobal 36917596 38374800 certNearAsymptoticBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certNearAsymptoticBand_valid :
    checkBandChain14D cert14DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 27558840 36917596 38374800
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps) certNearAsymptoticBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 27558840 35524336 36917596
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps) certNearAsymptoticBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 27558840 34153406 35524336
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps) certNearAsymptoticBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 27558840 32838594 34153406
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps) certNearAsymptoticBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 27558840 31496062 32838594
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps) certNearAsymptoticBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 27558840 30202390 31496062
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps) certNearAsymptoticBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 27558840 28862844 30202390
    (certNearAsymptoticBandEntrySteps) certNearAsymptoticBandInitialSteps
    certNearAsymptoticBand_entry_valid certNearAsymptoticBand_initial_valid) certNearAsymptoticBand_lower_valid) certNearAsymptoticBand_lowermid_valid) certNearAsymptoticBand_central_valid) certNearAsymptoticBand_uppermid_valid) certNearAsymptoticBand_upper_valid) certNearAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity14D
