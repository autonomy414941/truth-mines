import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
far-asymptotic envelope region `[47888020 / 16384, 67108864 / 16384]` (`349` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certFarAsymptoticBandStart : Nat := 47888020

def certFarAsymptoticBandEnd : Nat := 67108864

private def certFarAsymptoticBandEntrySteps : List Nat := [
  28829, 22768, 28795, 22771, 28776, 22780, 28762, 22792, 28749, 22804, 28737, 22816, 28724, 22829, 28712, 22842,
  28699, 22855, 28685, 22868, 28673, 22882, 28659, 22896, 28646, 22909, 28632, 22924, 28618, 22938, 28603, 22953,
  28589, 23057, 28630, 23028, 28564, 23029, 28531, 23040, 28510, 23055, 28490
]

private def certFarAsymptoticBandInitialSteps : List Nat := [
  23072, 28473, 23089, 28456, 23106, 28439, 23124, 28421, 23142, 28403, 23160, 28386, 23178, 28368, 23197, 28349,
  23216, 28331, 23235, 28312, 23255, 28292, 23274, 28274, 23294, 28350, 23387, 28246, 23390, 28193, 23406, 28158,
  23426, 28131, 23448, 28106, 23471, 28083, 23494, 28059, 23518, 28036, 23543, 28012
]

private def certFarAsymptoticBandLowerSteps : List Nat := [
  23567, 27988, 23593, 27963, 23618, 27938, 23644, 27913, 23671, 27887, 23698, 27861, 23725, 27835, 23753, 27807,
  23781, 27873, 23900, 27758, 23923, 27688, 23952, 27638, 23983, 27597, 24016, 27560, 24050, 27525, 24085, 27490,
  24121, 27455, 24158, 27420, 24195, 27384, 24234, 27347, 24274, 27309, 24315
]

private def certFarAsymptoticBandLowerMidSteps : List Nat := [
  27271, 24356, 27232, 24400, 27191, 24444, 27149, 24490, 27107, 24538, 27062, 24694, 27062, 24764, 26945, 24835,
  26850, 24906, 26766, 24980, 26689, 25058, 26614, 25140, 26539, 25227, 26462, 25321, 26381, 25425, 26296, 25540,
  26205, 25669, 26108, 25819, 26001, 25996, 25883, 26215, 25752, 26496, 25607, 26885
]

private def certFarAsymptoticBandCentralSteps : List Nat := [
  25455, 27477, 25329, 28528, 25564, 31236, 28149, 31132, 25622, 28611, 25626, 27479, 25953, 26804, 26404, 26319,
  27016, 25943, 27965, 25741, 29828, 26553, 33753, 26301, 29510, 25878, 27839, 26268, 26936, 26918, 26339, 27932,
  26005, 29898, 26783, 33905, 26490, 29515, 26165, 27872, 26882, 26868, 28003, 26344
]

private def certFarAsymptoticBandUpperMidSteps : List Nat := [
  30241, 27304, 33802, 26661, 29402, 26596, 27647, 27482, 26736, 29195, 26689, 33423, 27832, 30630, 26645, 28168,
  27439, 27010, 29151, 26822, 33379, 28098, 30770, 26835, 28202, 27774, 27049, 29909, 27357, 34869, 27336, 29748,
  27423, 27739, 29127, 27185, 33517, 28608, 31014, 27325, 28253, 28759, 27284
]

private def certFarAsymptoticBandUpperSteps : List Nat := [
  32514, 29638, 31648, 27415, 28490, 28837, 27424, 32758, 29614, 31608, 27586, 28472, 29228, 27584, 33915, 28867,
  31062, 27860, 28282, 29980, 27972, 35873, 28026, 29897, 28751, 27985, 32550, 30554, 32064, 28145, 28652, 30533,
  28589, 35384, 28159, 29723, 29378, 28163, 34465, 29302, 31196, 28717, 28455, 32292
]

private def certFarAsymptoticBandFinalSteps : List Nat := [
  31124, 32504, 28510, 28846, 31411, 29702, 34299, 28448, 29395, 30652, 28960, 35854, 28680, 29859, 30661, 29098,
  36062, 28783, 29929, 30853, 29309, 35870, 28871, 29881, 31226, 29713, 35356, 28971, 29751, 31794, 30458, 34453,
  29142, 29538, 32728, 32124, 32771, 29632, 29248, 34890, 30387, 31719, 30290, 19876
]
def certFarAsymptoticBandSteps : List Nat :=
  certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps ++ certFarAsymptoticBandFinalSteps

private theorem certFarAsymptoticBand_entry_valid :
    checkBandChain12D cert12DGlobal 47888020 50110918 certFarAsymptoticBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_initial_valid :
    checkBandChain12D cert12DGlobal 50110918 52379524 certFarAsymptoticBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lower_valid :
    checkBandChain12D cert12DGlobal 52379524 54594508 certFarAsymptoticBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 54594508 56875248 certFarAsymptoticBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_central_valid :
    checkBandChain12D cert12DGlobal 56875248 59297524 certFarAsymptoticBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 59297524 61770394 certFarAsymptoticBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_upper_valid :
    checkBandChain12D cert12DGlobal 61770394 64405608 certFarAsymptoticBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certFarAsymptoticBand_final_valid :
    checkBandChain12D cert12DGlobal 64405608 67108864 certFarAsymptoticBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certFarAsymptoticBand_valid :
    checkBandChain12D cert12DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 47888020 64405608 67108864
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandUpperSteps) certFarAsymptoticBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 47888020 61770394 64405608
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps) certFarAsymptoticBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 47888020 59297524 61770394
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps) certFarAsymptoticBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 47888020 56875248 59297524
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps ++ certFarAsymptoticBandLowerMidSteps) certFarAsymptoticBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 47888020 54594508 56875248
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerSteps) certFarAsymptoticBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 47888020 52379524 54594508
    (certFarAsymptoticBandEntrySteps ++ certFarAsymptoticBandInitialSteps) certFarAsymptoticBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 47888020 50110918 52379524
    (certFarAsymptoticBandEntrySteps) certFarAsymptoticBandInitialSteps
    certFarAsymptoticBand_entry_valid certFarAsymptoticBand_initial_valid) certFarAsymptoticBand_lower_valid) certFarAsymptoticBand_lowermid_valid) certFarAsymptoticBand_central_valid) certFarAsymptoticBand_uppermid_valid) certFarAsymptoticBand_upper_valid) certFarAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity12D
