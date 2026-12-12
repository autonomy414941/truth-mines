import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateUpperTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
upper Hankel asymptotic transition region `[23444082 / 16384, 33295092 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certUpperTransitionBandStart : Nat := 23444082

def certUpperTransitionBandEnd : Nat := 33295092

private def certUpperTransitionBandEntrySteps : List Nat := [
  7903, 7873, 11172, 18069, 9692, 8460, 8716, 15452, 13798, 8321, 8225, 10586, 18949, 10110, 8582, 8831,
  15593, 13896, 8456, 8338, 11017, 18655, 10004, 9016, 9366, 17066, 12613, 8404, 8399, 12428, 17318, 9521,
  9169, 10251, 19140, 10822, 8908, 9160, 16077, 13773, 8716, 8651, 12226
]

private def certUpperTransitionBandInitialSteps : List Nat := [
  17757, 9763, 9392, 10602, 19599, 10562, 9597, 10036, 18443, 11754, 9029, 9219, 15651, 14465, 9046, 8966,
  12670, 17585, 9828, 9499, 11312, 19222, 10433, 9957, 11080, 19609, 10621, 10106, 11114, 19656, 10662, 10150,
  11252, 19583, 10651, 10156, 11430, 19463, 10624, 10152, 11627, 19320, 10593, 10144
]

private def certUpperTransitionBandLowerSteps : List Nat := [
  11836, 19162, 10560, 10138, 12057, 18990, 10527, 10133, 12289, 18807, 10496, 10129, 12535, 18607, 10466, 10128,
  12796, 18392, 10437, 10130, 13077, 18155, 10409, 10136, 13380, 17896, 10421, 10184, 13855, 17563, 10365, 10184,
  14338, 17117, 10334, 10209, 14863, 16637, 10321, 10259, 15477, 16077, 10332
]

private def certUpperTransitionBandLowerMidSteps : List Nat := [
  10347, 16253, 15373, 10396, 10515, 17338, 14406, 10611, 10910, 19109, 12900, 11549, 12356, 19818, 11178, 10823,
  14373, 17572, 10744, 10657, 16091, 15861, 10727, 10873, 18138, 14000, 11289, 11856, 20816, 11618, 11173, 14525,
  17685, 11003, 10963, 17120, 15227, 11214, 11600, 20653, 12305, 11662, 14413, 18130
]

private def certUpperTransitionBandCentralSteps : List Nat := [
  11188, 11152, 17527, 15035, 11567, 12100, 21176, 11888, 11478, 15617, 17035, 11331, 11503, 19465, 13533, 12509,
  14156, 18773, 11498, 11453, 18072, 14846, 12213, 13026, 20320, 11822, 11596, 17175, 15797, 11955, 12525, 21200,
  12101, 11772, 16890, 16193, 12002, 12592, 21439, 12229, 11915, 17403, 15929
]

private def certUpperTransitionBandUpperMidSteps : List Nat := [
  12400, 13141, 20799, 12157, 11968, 18327, 15201, 13098, 14273, 19469, 12083, 12129, 20014, 13919, 12933, 15782,
  17873, 12262, 12643, 22077, 12617, 12294, 18232, 15580, 13428, 14710, 19291, 12344, 12518, 21330, 13285, 12675,
  17424, 16507, 13132, 14114, 20264, 12522, 12585, 20952, 13750, 13000, 17537, 16686
]

private def certUpperTransitionBandUpperSteps : List Nat := [
  13491, 14639, 19936, 12725, 12949, 22357, 13153, 12817, 19480, 15133, 13828, 16720, 17745, 13351, 14246, 20770,
  12938, 13088, 22325, 13394, 13032, 19838, 15073, 13860, 17349, 17346, 13947, 15225, 19768, 13218, 13688, 22122,
  13258, 13246, 21974, 13853, 13349, 19846, 15347, 14093, 17841, 17217, 14804
]

private def certUpperTransitionBandFinalSteps : List Nat := [
  16640, 18572, 14041, 15169, 20412, 13603, 14151, 22058, 13571, 13750, 23069, 13693, 13670, 22841, 13923, 13677,
  21957, 14400, 13825, 20767, 15209, 14195, 19553, 16196, 14708, 18649, 17039, 15165, 18144, 17573, 15461, 17940,
  17832, 15612, 17916, 17916, 15670, 17992, 17901, 15675, 18124, 17889, 15691, 18490
]
def certUpperTransitionBandSteps : List Nat :=
  certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps ++ certUpperTransitionBandFinalSteps

private theorem certUpperTransitionBand_entry_valid :
    checkBandChain12D cert12DGlobal 23444082 24427526 certUpperTransitionBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_initial_valid :
    checkBandChain12D cert12DGlobal 24427526 25532286 certUpperTransitionBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lower_valid :
    checkBandChain12D cert12DGlobal 25532286 26652694 certUpperTransitionBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 26652694 27865034 certUpperTransitionBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_central_valid :
    checkBandChain12D cert12DGlobal 27865034 29107026 certUpperTransitionBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 29107026 30445676 certUpperTransitionBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_upper_valid :
    checkBandChain12D cert12DGlobal 30445676 31814434 certUpperTransitionBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certUpperTransitionBand_final_valid :
    checkBandChain12D cert12DGlobal 31814434 33295092 certUpperTransitionBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certUpperTransitionBand_valid :
    checkBandChain12D cert12DGlobal certUpperTransitionBandStart certUpperTransitionBandEnd certUpperTransitionBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 23444082 31814434 33295092
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandUpperSteps) certUpperTransitionBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 23444082 30445676 31814434
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps) certUpperTransitionBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 23444082 29107026 30445676
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps) certUpperTransitionBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 23444082 27865034 29107026
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps ++ certUpperTransitionBandLowerMidSteps) certUpperTransitionBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 23444082 26652694 27865034
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerSteps) certUpperTransitionBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 23444082 25532286 26652694
    (certUpperTransitionBandEntrySteps ++ certUpperTransitionBandInitialSteps) certUpperTransitionBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 23444082 24427526 25532286
    (certUpperTransitionBandEntrySteps) certUpperTransitionBandInitialSteps
    certUpperTransitionBand_entry_valid certUpperTransitionBand_initial_valid) certUpperTransitionBand_lower_valid) certUpperTransitionBand_lowermid_valid) certUpperTransitionBand_central_valid) certUpperTransitionBand_uppermid_valid) certUpperTransitionBand_upper_valid) certUpperTransitionBand_final_valid)

end TruthMines.UnitDistanceDensity12D
