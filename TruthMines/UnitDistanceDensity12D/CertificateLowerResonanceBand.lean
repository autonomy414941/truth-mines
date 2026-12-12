import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateLowerResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
lower hypermetric resonance region `[7190220 / 16384, 10156888 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certLowerResonanceBandStart : Nat := 7190220

def certLowerResonanceBandEnd : Nat := 10156888

private def certLowerResonanceBandEntrySteps : List Nat := [
  949, 797, 797, 1077, 1768, 3090, 5535, 9998, 12813, 7287, 4032, 2273, 1333, 879, 852, 850,
  1261, 2137, 3784, 6845, 12218, 10733, 5945, 3304, 1879, 1130, 808, 808, 927, 1453, 2506, 4473,
  8129, 13942, 8729, 4809, 2688, 1549, 968, 793, 791, 1054, 1730
]

private def certLowerResonanceBandInitialSteps : List Nat := [
  3031, 5453, 9920, 12987, 7377, 4070, 2288, 1336, 873, 828, 827, 1216, 2059, 3649, 6609, 11893,
  11147, 6169, 3416, 1934, 1150, 803, 802, 881, 1368, 2357, 4208, 7657, 13428, 9469, 5202, 2893,
  1652, 1008, 765, 764, 950, 1527, 2661, 4778, 8722, 14015, 8160, 4482
]

private def certLowerResonanceBandLowerSteps : List Nat := [
  2504, 1443, 909, 766, 767, 1048, 1738, 3062, 5529, 10163, 12955, 7265, 3985, 2229, 1296, 843,
  805, 806, 1195, 2036, 3629, 6612, 12002, 11223, 6159, 3392, 1910, 1131, 788, 788, 871, 1364,
  2362, 4240, 7766, 13702, 9354, 5102, 2826, 1610, 985, 769, 766
]

private def certLowerResonanceBandLowerMidSteps : List Nat := [
  987, 1613, 2835, 5127, 9425, 13649, 7738, 4230, 2359, 1365, 880, 821, 822, 1206, 2051, 3659,
  6679, 12146, 11144, 6095, 3354, 1892, 1130, 812, 811, 951, 1514, 2641, 4764, 8764, 14213, 8174,
  4458, 2480, 1433, 925, 864, 865, 1272, 2168, 3874, 7091, 12815, 10481
]

private def certLowerResonanceBandCentralSteps : List Nat := [
  5707, 3147, 1785, 1090, 844, 844, 1081, 1771, 3122, 5670, 10443, 12917, 7132, 3890, 2176, 1285,
  897, 897, 1016, 1608, 2810, 5093, 9425, 13853, 7782, 4231, 2358, 1381, 939, 939, 1018, 1592,
  2773, 5023, 9299, 13978, 7866, 4274, 2382, 1397, 958, 957, 1053
]

private def certLowerResonanceBandUpperMidSteps : List Nat := [
  1654, 2888, 5240, 9710, 13659, 7616, 4142, 2314, 1367, 964, 963, 1111, 1770, 3106, 5654, 10481,
  13005, 7156, 3900, 2188, 1311, 970, 970, 1196, 1944, 3435, 6281, 11609, 11960, 6501, 3556, 2011,
  1235, 996, 996, 1339, 2234, 3988, 7341, 13335, 10170, 5490, 3026, 1740
]

private def certLowerResonanceBandUpperSteps : List Nat := [
  1128, 1098, 1099, 1665, 2881, 5221, 9692, 13756, 7648, 4168, 2330, 1397, 1049, 1049, 1325, 2176,
  3876, 7148, 13126, 10548, 5668, 3113, 1790, 1172, 1171, 1188, 1837, 3210, 5862, 10933, 12782, 6943,
  3776, 2133, 1323, 1120, 1121, 1576, 2676, 4831, 8994, 14479, 8115
]

private def certLowerResonanceBandFinalSteps : List Nat := [
  4383, 2449, 1474, 1129, 1129, 1461, 2419, 4330, 8029, 14417, 9121, 4905, 2721, 1612, 1168, 1168,
  1416, 2307, 4106, 7595, 13840, 9835, 5278, 2917, 1712, 1207, 1206, 1411, 2276, 4039, 7463, 13659,
  10065, 5397, 2980, 1748, 1235, 1234, 1445, 2334, 4146, 7673, 13973, 9725
]
def certLowerResonanceBandSteps : List Nat :=
  certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps ++ certLowerResonanceBandFinalSteps

private theorem certLowerResonanceBand_entry_valid :
    checkBandChain12D cert12DGlobal 7190220 7509666 certLowerResonanceBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_initial_valid :
    checkBandChain12D cert12DGlobal 7509666 7903234 certLowerResonanceBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lower_valid :
    checkBandChain12D cert12DGlobal 7903234 8224624 certLowerResonanceBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 8224624 8609778 certLowerResonanceBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_central_valid :
    checkBandChain12D cert12DGlobal 8609778 8947184 certLowerResonanceBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 8947184 9352228 certLowerResonanceBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_upper_valid :
    checkBandChain12D cert12DGlobal 9352228 9748614 certLowerResonanceBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certLowerResonanceBand_final_valid :
    checkBandChain12D cert12DGlobal 9748614 10156888 certLowerResonanceBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certLowerResonanceBand_valid :
    checkBandChain12D cert12DGlobal certLowerResonanceBandStart certLowerResonanceBandEnd certLowerResonanceBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 7190220 9748614 10156888
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandUpperSteps) certLowerResonanceBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 7190220 9352228 9748614
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps) certLowerResonanceBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 7190220 8947184 9352228
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps) certLowerResonanceBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 7190220 8609778 8947184
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps ++ certLowerResonanceBandLowerMidSteps) certLowerResonanceBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 7190220 8224624 8609778
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerSteps) certLowerResonanceBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 7190220 7903234 8224624
    (certLowerResonanceBandEntrySteps ++ certLowerResonanceBandInitialSteps) certLowerResonanceBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 7190220 7509666 7903234
    (certLowerResonanceBandEntrySteps) certLowerResonanceBandInitialSteps
    certLowerResonanceBand_entry_valid certLowerResonanceBand_initial_valid) certLowerResonanceBand_lower_valid) certLowerResonanceBand_lowermid_valid) certLowerResonanceBand_central_valid) certLowerResonanceBand_uppermid_valid) certLowerResonanceBand_upper_valid) certLowerResonanceBand_final_valid)

end TruthMines.UnitDistanceDensity12D
