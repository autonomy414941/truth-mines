import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
primary spectral trough `[229740 / 16384, 1832648 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certPrimaryTroughBandStart : Nat := 229740

def certPrimaryTroughBandEnd : Nat := 1832648

private def certPrimaryTroughBandEntrySteps : List Nat := [
  76, 78, 79, 81, 83, 84, 86, 88, 90, 91, 93, 95, 97, 99, 101, 103,
  105, 107, 109, 111, 113, 115, 117, 120, 122, 124, 126, 129, 131, 133, 136, 138,
  141, 143, 146, 148, 151, 153, 156, 158, 161, 163, 166
]

private def certPrimaryTroughBandInitialSteps : List Nat := [
  169, 171, 174, 176, 179, 182, 184, 187, 189, 192, 195, 197, 200, 202, 205, 207,
  210, 212, 215, 217, 219, 222, 224, 226, 228, 231, 233, 235, 237, 239, 241, 243,
  244, 246, 248, 250, 251, 253, 254, 255, 257, 258, 259, 260
]

private def certPrimaryTroughBandLowerSteps : List Nat := [
  261, 262, 263, 264, 265, 266, 2008, 2065, 2105, 2135, 2168, 2216, 2291, 2405, 2567, 2781,
  3044, 3343, 3643, 3890, 3855, 3615, 3243, 2807, 2362, 1949, 1586, 1280, 1029, 826, 666, 544,
  452, 387, 347, 331, 331, 341, 376, 437, 526, 650, 816
]

private def certPrimaryTroughBandLowerMidSteps : List Nat := [
  1036, 1323, 1695, 2171, 2771, 3531, 4367, 5172, 5497, 4924, 4090, 3234, 2483, 1872, 1396, 1034,
  763, 561, 412, 303, 222, 163, 120, 89, 66, 50, 39, 32, 29, 28, 28, 32,
  38, 49, 65, 87, 117, 160, 218, 298, 407, 558, 764, 1047
]

private def certPrimaryTroughBandCentralSteps : List Nat := [
  1434, 1962, 2673, 3607, 4760, 5988, 6616, 5708, 4523, 3445, 2609, 2026, 1691, 1582, 1590, 1750,
  2168, 2865, 3892, 5269, 6826, 7429, 6124, 4676, 3523, 2761, 2403, 2418, 2525, 3088, 4105, 5598,
  7389, 8003, 6410, 4798, 3626, 2974, 2905, 2951, 3526, 4697, 6453
]

private def certPrimaryTroughBandUpperMidSteps : List Nat := [
  8435, 7912, 5982, 4393, 3400, 3052, 3072, 3471, 4554, 6312, 8470, 8371, 6278, 4525, 3416, 2973,
  2989, 3317, 4356, 6108, 8382, 8763, 6506, 4584, 3339, 2748, 2759, 2905, 3761, 5325, 7596, 9476,
  7270, 5059, 3512, 2602, 2279, 2287, 2619, 3555, 5167, 7503, 9601, 7315
]

private def certPrimaryTroughBandUpperSteps : List Nat := [
  5011, 3382, 2368, 1852, 1842, 1848, 2375, 3410, 5105, 7554, 9736, 7301, 4910, 3228, 2156, 1529,
  1258, 1260, 1372, 1846, 2723, 4157, 6338, 9086, 8627, 5947, 3874, 2495, 1621, 1090, 799, 718,
  719, 864, 1221, 1847, 2869, 4482, 6882, 9687, 8080, 5410, 3469
]

private def certPrimaryTroughBandFinalSteps : List Nat := [
  2199, 1389, 878, 559, 362, 247, 189, 188, 188, 244, 359, 553, 870, 1378, 2204, 3506,
  5527, 8365, 9689, 6804, 4389, 2770, 1738, 1091, 688, 440, 292, 214, 198, 198, 248, 359,
  553, 874, 1393, 2229, 3563, 5646, 8579, 9713, 6733, 4318, 2726, 1730
]
def certPrimaryTroughBandSteps : List Nat :=
  certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps ++ certPrimaryTroughBandFinalSteps

private theorem certPrimaryTroughBand_entry_valid :
    checkBandChain12D cert12DGlobal 229740 239832 certPrimaryTroughBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_initial_valid :
    checkBandChain12D cert12DGlobal 239832 259184 certPrimaryTroughBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lower_valid :
    checkBandChain12D cert12DGlobal 259184 393180 certPrimaryTroughBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 393180 499862 certPrimaryTroughBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_central_valid :
    checkBandChain12D cert12DGlobal 499862 842594 certPrimaryTroughBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 842594 1295192 certPrimaryTroughBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_upper_valid :
    checkBandChain12D cert12DGlobal 1295192 1619888 certPrimaryTroughBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_final_valid :
    checkBandChain12D cert12DGlobal 1619888 1832648 certPrimaryTroughBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certPrimaryTroughBand_valid :
    checkBandChain12D cert12DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 229740 1619888 1832648
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps) certPrimaryTroughBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 229740 1295192 1619888
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps) certPrimaryTroughBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 229740 842594 1295192
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps) certPrimaryTroughBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 229740 499862 842594
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps) certPrimaryTroughBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 229740 393180 499862
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps) certPrimaryTroughBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 229740 259184 393180
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps) certPrimaryTroughBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 229740 239832 259184
    (certPrimaryTroughBandEntrySteps) certPrimaryTroughBandInitialSteps
    certPrimaryTroughBand_entry_valid certPrimaryTroughBand_initial_valid) certPrimaryTroughBand_lower_valid) certPrimaryTroughBand_lowermid_valid) certPrimaryTroughBand_central_valid) certPrimaryTroughBand_uppermid_valid) certPrimaryTroughBand_upper_valid) certPrimaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity12D
