import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-asymptotic oscillatory decay region `[33295092 / 16384, 47888020 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certNearAsymptoticBandStart : Nat := 33295092

def certNearAsymptoticBandEnd : Nat := 47888020

private def certNearAsymptoticBandEntrySteps : List Nat := [
  17653, 15584, 18769, 17450, 15496, 19042, 17261, 15416, 19321, 17073, 15340, 19617, 16876, 15262, 19936, 16670,
  15181, 20289, 16447, 15097, 20689, 16202, 15008, 21156, 15929, 14917, 21723, 15620, 14830, 22450, 15273, 14773,
  23452, 14929, 14855, 23832, 14853, 15305, 22662, 15042, 16003, 21674, 15521
]

private def certNearAsymptoticBandInitialSteps : List Nat := [
  16986, 20371, 16305, 18632, 18599, 16320, 20551, 16972, 15596, 22210, 15929, 15261, 24088, 15290, 15488, 23356,
  15488, 16520, 21472, 16255, 18303, 19314, 16761, 20877, 17065, 15781, 23117, 15819, 15529, 24324, 15641, 16509,
  21920, 16500, 18634, 19282, 16829, 21579, 16853, 15914, 24559, 15827, 16261, 22981
]

private def certNearAsymptoticBandLowerSteps : List Nat := [
  16531, 18472, 19846, 17171, 22035, 16892, 16037, 25219, 16106, 17079, 21878, 17586, 20677, 18009, 16476, 24289,
  16202, 16470, 23370, 16982, 19195, 19528, 17158, 23258, 16647, 16350, 24407, 16805, 18586, 20388, 17588, 23028,
  16903, 16478, 24611, 16969, 18933, 20332, 17635, 23810, 16856, 16809, 24042
]

private def certNearAsymptoticBandLowerMidSteps : List Nat := [
  17673, 20365, 19089, 17207, 25335, 16858, 17825, 22168, 18526, 23273, 17314, 16958, 24555, 17871, 20606, 19174,
  17364, 25994, 17288, 18887, 21077, 18138, 24642, 17180, 17634, 23201, 19100, 23577, 17553, 17343, 24336, 18708,
  22297, 18369, 17442, 25371, 18485, 21641, 18977, 17619, 25846, 18411, 21349, 19316
]

private def certNearAsymptoticBandCentralSteps : List Nat := [
  17765, 26030, 18494, 21458, 19344, 17836, 25986, 18701, 21890, 19130, 17860, 25745, 19040, 22647, 18739, 17902,
  25251, 19597, 23893, 18242, 18155, 24224, 19792, 25333, 18079, 19037, 22568, 19136, 26774, 18681, 21194, 20327,
  18471, 26318, 19822, 24149, 18598, 18635, 24108, 19856, 26612, 18774, 21070
]

private def certNearAsymptoticBandUpperMidSteps : List Nat := [
  20742, 18726, 26443, 20261, 25002, 18638, 19298, 23202, 19591, 27482, 19814, 23786, 19131, 18893, 24521, 20155,
  27322, 19579, 22979, 19703, 18900, 25233, 20497, 27475, 19835, 23459, 19698, 19171, 24937, 20433, 27971, 20625,
  25421, 19230, 20226, 22895, 19778, 27227, 21484, 27385, 19985, 23451, 20056, 19480
]

private def certNearAsymptoticBandUpperSteps : List Nat := [
  25005, 20582, 27939, 21387, 26972, 19847, 22655, 20780, 19582, 25688, 20912, 28115, 21670, 27478, 20328, 23965,
  20264, 20059, 24614, 20625, 27739, 21852, 28677, 22052, 28188, 21218, 26191, 20062, 21843, 22213, 20151, 26476,
  21395, 28290, 22179, 28801, 22442, 28938, 22522, 28972, 22549, 28977, 22561
]

private def certNearAsymptoticBandFinalSteps : List Nat := [
  28974, 22569, 28969, 22575, 28963, 22581, 28957, 22588, 29061, 22632, 28983, 22605, 28955, 22604, 28941, 22609,
  28932, 22616, 28923, 22624, 28915, 22633, 28906, 22641, 28897, 22651, 28888, 22660, 28879, 22669, 28870, 22678,
  28861, 22688, 28851, 22697, 28841, 22708, 28831, 22718, 28821, 22729, 28916, 22786
]
def certNearAsymptoticBandSteps : List Nat :=
  certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps ++ certNearAsymptoticBandFinalSteps

private theorem certNearAsymptoticBand_entry_valid :
    checkBandChain12D cert12DGlobal 33295092 34796048 certNearAsymptoticBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_initial_valid :
    checkBandChain12D cert12DGlobal 34796048 36411784 certNearAsymptoticBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lower_valid :
    checkBandChain12D cert12DGlobal 36411784 38059070 certNearAsymptoticBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 38059070 39822954 certNearAsymptoticBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_central_valid :
    checkBandChain12D cert12DGlobal 39822954 41633480 certNearAsymptoticBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 41633480 43573720 certNearAsymptoticBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_upper_valid :
    checkBandChain12D cert12DGlobal 43573720 45619230 certNearAsymptoticBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certNearAsymptoticBand_final_valid :
    checkBandChain12D cert12DGlobal 45619230 47888020 certNearAsymptoticBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certNearAsymptoticBand_valid :
    checkBandChain12D cert12DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 33295092 45619230 47888020
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandUpperSteps) certNearAsymptoticBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 33295092 43573720 45619230
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps) certNearAsymptoticBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 33295092 41633480 43573720
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps) certNearAsymptoticBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 33295092 39822954 41633480
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps ++ certNearAsymptoticBandLowerMidSteps) certNearAsymptoticBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 33295092 38059070 39822954
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerSteps) certNearAsymptoticBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 33295092 36411784 38059070
    (certNearAsymptoticBandEntrySteps ++ certNearAsymptoticBandInitialSteps) certNearAsymptoticBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 33295092 34796048 36411784
    (certNearAsymptoticBandEntrySteps) certNearAsymptoticBandInitialSteps
    certNearAsymptoticBand_entry_valid certNearAsymptoticBand_initial_valid) certNearAsymptoticBand_lower_valid) certNearAsymptoticBand_lowermid_valid) certNearAsymptoticBand_central_valid) certNearAsymptoticBand_uppermid_valid) certNearAsymptoticBand_upper_valid) certNearAsymptoticBand_final_valid)

end TruthMines.UnitDistanceDensity12D
