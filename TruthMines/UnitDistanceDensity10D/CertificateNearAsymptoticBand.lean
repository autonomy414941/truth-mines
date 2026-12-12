import TruthMines.UnitDistanceDensity10D.CertificateData

/-!
# Ten-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-asymptotic decaying oscillation regime `[39780432 / 16384, 52275562 / 16384]` (`343` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity10D

def certNearAsymptoticBandStart : Nat := 39780432

def certNearAsymptoticBandEnd : Nat := 52275562

private def certNearAsymptoticBandEntrySteps : List Nat := [
  11869, 12413, 27205, 11890, 12447, 27148, 11910, 12479, 27095, 11931, 12512, 27041, 11951, 12544, 26989, 11972,
  12577, 26935, 11992, 12609, 26883, 12013, 12643, 26829, 12034, 12676, 26775, 12055, 12710, 26720, 12076, 12745,
  26664, 12097, 12779, 26756, 12271, 13101, 26241, 12346, 13265, 25943
]

private def certNearAsymptoticBandInitialSteps : List Nat := [
  12402, 13380, 25744, 12447, 13469, 25597, 12487, 13546, 25473, 12524, 13617, 25363, 12561, 13687, 25254, 12598,
  13756, 25148, 12635, 13826, 25042, 12674, 13900, 24930, 12714, 13977, 24815, 12756, 14058, 24694, 12801, 14145,
  24565, 12848, 14239, 24427, 12900, 14342, 24277, 12956, 14456, 24232, 13281
]

private def certNearAsymptoticBandLowerSteps : List Nat := [
  15132, 23340, 13622, 15916, 22291, 14194, 17314, 20607, 15355, 21051, 16937, 14058, 22612, 15693, 13550, 23765,
  14874, 13204, 24964, 14114, 12884, 26647, 13227, 12549, 30001, 12497, 13013, 27162, 12859, 14011, 25176, 13252,
  14920, 23746, 13722, 16014, 22250, 14553, 18103, 19809, 15160, 21591, 16552
]

private def certNearAsymptoticBandLowerMidSteps : List Nat := [
  13961, 23354, 15220, 13491, 25776, 13859, 12883, 29545, 12660, 12982, 27790, 13138, 14474, 24733, 13897, 16293,
  22143, 15568, 20977, 17260, 14291, 23913, 15023, 13391, 26768, 13428, 12797, 30076, 12950, 13887, 25836, 13670,
  15659, 23030, 14961, 19015, 19119, 15003, 23012, 15688, 13700, 25934, 13872
]

private def certNearAsymptoticBandCentralSteps : List Nat := [
  12982, 30393, 13005, 13920, 25856, 13779, 15844, 22827, 15626, 20958, 17499, 14460, 25109, 14491, 13282, 30119,
  13040, 13751, 26540, 14009, 16294, 22461, 16092, 22949, 15938, 13879, 27146, 13525, 13031, 29678, 13430, 14781,
  24692, 14849, 18448, 19964, 15370, 23907, 15300, 13652, 28579, 13152, 13188
]

private def certNearAsymptoticBandUpperMidSteps : List Nat := [
  28394, 13721, 15446, 23711, 15639, 20743, 17769, 14635, 25412, 14416, 13349, 30441, 13570, 14907, 24804, 15566,
  20437, 18220, 14833, 26175, 14177, 13350, 30140, 13789, 15423, 24027, 16339, 23037, 16119, 14069, 28851, 13336,
  13510, 27979, 14322, 16753, 22217, 16138, 24360, 15245, 13759, 30809, 13779
]

private def certNearAsymptoticBandUpperSteps : List Nat := [
  15286, 24308, 16274, 22646, 16450, 14235, 28620, 13440, 13551, 28071, 14414, 16897, 22087, 16140, 24577, 15154,
  13850, 30738, 14151, 16087, 23382, 16501, 25134, 14976, 13767, 30479, 14246, 16295, 23116, 16449, 25285, 14911,
  13767, 30368, 14312, 16429, 22957, 16424, 25406, 14864, 13773, 30268, 14376
]

private def certNearAsymptoticBandFinalSteps : List Nat := [
  16558, 22807, 16401, 25526, 14820, 13781, 30166, 14442, 16692, 22651, 16376, 25648, 14775, 13790, 30062, 14509,
  16831, 22491, 16349, 25773, 14796, 13872, 30005, 14920, 17866, 21410, 16059, 27289, 14214, 13830, 29075, 15272,
  18849, 20329, 15753, 27970, 14031, 13929, 28449, 15570, 19714, 19458, 15493
]

def certNearAsymptoticBandSteps : List Nat :=
  certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps ++ certNearAsymptoticBandFinalSteps

private theorem certNearAsymptoticBand_entry_valid :
    checkBandChain10D cert10DGlobal 39780432 41222694 certNearAsymptoticBandEntrySteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_initial_valid :
    checkBandChain10D cert10DGlobal 41222694 42691780 certNearAsymptoticBandInitialSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lower_valid :
    checkBandChain10D cert10DGlobal 42691780 44216362 certNearAsymptoticBandLowerSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lowermid_valid :
    checkBandChain10D cert10DGlobal 44216362 45766416 certNearAsymptoticBandLowerMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_central_valid :
    checkBandChain10D cert10DGlobal 45766416 47342006 certNearAsymptoticBandCentralSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_uppermid_valid :
    checkBandChain10D cert10DGlobal 47342006 48969438 certNearAsymptoticBandUpperMidSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_upper_valid :
    checkBandChain10D cert10DGlobal 48969438 50618360 certNearAsymptoticBandUpperSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_final_valid :
    checkBandChain10D cert10DGlobal 50618360 52275562 certNearAsymptoticBandFinalSteps = true :=
  checkBandChain10D_of_fast (by decide +kernel)

theorem certNearAsymptoticBand_valid :
    checkBandChain10D cert10DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true :=
  (checkBandChain10D_append cert10DGlobal 39780432 50618360 52275562
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps) certNearAsymptoticBandFinalSteps
    (checkBandChain10D_append cert10DGlobal 39780432 48969438 50618360
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps) certNearAsymptoticBandUpperSteps
    (checkBandChain10D_append cert10DGlobal 39780432 47342006 48969438
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps) certNearAsymptoticBandUpperMidSteps
    (checkBandChain10D_append cert10DGlobal 39780432 45766416 47342006
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps) certNearAsymptoticBandCentralSteps
    (checkBandChain10D_append cert10DGlobal 39780432 44216362 45766416
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps) certNearAsymptoticBandLowerMidSteps
    (checkBandChain10D_append cert10DGlobal 39780432 42691780 44216362
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps) certNearAsymptoticBandLowerSteps
    (checkBandChain10D_append cert10DGlobal 39780432 41222694 42691780
    (certNearAsymptoticBandEntrySteps) certNearAsymptoticBandInitialSteps
    certNearAsymptoticBand_entry_valid certNearAsymptoticBand_initial_valid) certNearAsymptoticBand_lower_valid) certNearAsymptoticBand_lowermid_valid) certNearAsymptoticBand_central_valid) certNearAsymptoticBand_uppermid_valid) certNearAsymptoticBand_upper_valid) certNearAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity10D
