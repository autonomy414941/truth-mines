import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateTertiaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
tertiary spectral trough `[4513192 / 16384, 7190220 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certTertiaryTroughBandStart : Nat := 4513192

def certTertiaryTroughBandEnd : Nat := 7190220

private def certTertiaryTroughBandEntrySteps : List Nat := [
  826, 656, 656, 799, 1229, 2047, 3507, 6072, 10325, 11156, 6682, 3867, 2256, 1350, 869, 699,
  700, 865, 1339, 2238, 3843, 6664, 11196, 10346, 6096, 3525, 2063, 1250, 838, 759, 759, 1035,
  1660, 2810, 4885, 8490, 12838, 8026, 4625, 2678, 1588, 1006, 780
]

private def certTertiaryTroughBandInitialSteps : List Nat := [
  780, 934, 1438, 2408, 4154, 7243, 12056, 9605, 5567, 3209, 1882, 1159, 827, 829, 885, 1313,
  2174, 3738, 6521, 11113, 10686, 6253, 3592, 2094, 1270, 869, 850, 851, 1222, 2004, 3436, 5993,
  10343, 11475, 6789, 3892, 2258, 1354, 897, 800, 802, 1093, 1763, 3007
]

private def certTertiaryTroughBandLowerSteps : List Nat := [
  5239, 9140, 12535, 7617, 4358, 2514, 1489, 948, 755, 756, 941, 1472, 2488, 4319, 7574, 12556,
  9188, 5290, 3024, 1760, 1073, 756, 756, 799, 1191, 1984, 3433, 6035, 10507, 11529, 6742, 3833,
  2204, 1302, 832, 680, 678, 870, 1381, 2350, 4103, 7242, 12263
]

private def certTertiaryTroughBandLowerMidSteps : List Nat := [
  9740, 5564, 3166, 1827, 1091, 722, 659, 658, 918, 1499, 2577, 4519, 7990, 13157, 8657, 4912,
  2796, 1617, 973, 661, 657, 656, 960, 1592, 2754, 4846, 8574, 13226, 8069, 4567, 2600, 1506,
  911, 632, 632, 655, 976, 1628, 2825, 4980, 8819, 13084, 7908, 4469
]

private def certTertiaryTroughBandCentralSteps : List Nat := [
  2544, 1473, 894, 628, 628, 667, 1002, 1678, 2917, 5150, 9124, 12888, 7737, 4353, 2471, 1431,
  874, 632, 632, 711, 1089, 1843, 3222, 5720, 10138, 12173, 7073, 3978, 2263, 1319, 824, 641,
  642, 793, 1255, 2147, 3773, 6723, 11733, 10667, 6053, 3409, 1949
]

private def certTertiaryTroughBandUpperMidSteps : List Nat := [
  1154, 757, 689, 690, 973, 1603, 2783, 4929, 8801, 13331, 7979, 4476, 2537, 1473, 913, 696,
  697, 845, 1330, 2275, 4005, 7153, 12380, 10036, 5653, 3184, 1827, 1097, 756, 756, 791, 1189,
  2006, 3514, 6265, 11080, 11433, 6512, 3655, 2085, 1235, 817, 771, 771
]

private def certTertiaryTroughBandUpperSteps : List Nat := [
  1111, 1850, 3229, 5748, 10247, 12243, 7054, 3963, 2249, 1320, 859, 774, 775, 1093, 1811, 3164,
  5649, 10130, 12471, 7162, 3996, 2266, 1330, 865, 788, 786, 1115, 1854, 3243, 5798, 10395, 12265,
  7002, 3905, 2214, 1304, 858, 810, 809, 1174, 1966, 3452, 6186
]

private def certTertiaryTroughBandFinalSteps : List Nat := [
  11056, 11677, 6596, 3679, 2091, 1241, 835, 837, 848, 1274, 2158, 3807, 6845, 12102, 10644, 5946,
  3323, 1898, 1141, 807, 806, 894, 1382, 2363, 4188, 7552, 13103, 9545, 5301, 2970, 1706, 1047,
  788, 789, 961, 1527, 2637, 4695, 8487, 13923, 8273, 4587, 2581, 1497
]
def certTertiaryTroughBandSteps : List Nat :=
  certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps ++ certTertiaryTroughBandFinalSteps

private theorem certTertiaryTroughBand_entry_valid :
    checkBandChain12D cert12DGlobal 4513192 4824988 certTertiaryTroughBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_initial_valid :
    checkBandChain12D cert12DGlobal 4824988 5147844 certTertiaryTroughBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lower_valid :
    checkBandChain12D cert12DGlobal 5147844 5500856 certTertiaryTroughBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 5500856 5843314 certTertiaryTroughBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_central_valid :
    checkBandChain12D cert12DGlobal 5843314 6159036 certTertiaryTroughBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 6159036 6474840 certTertiaryTroughBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_upper_valid :
    checkBandChain12D cert12DGlobal 6474840 6809406 certTertiaryTroughBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certTertiaryTroughBand_final_valid :
    checkBandChain12D cert12DGlobal 6809406 7190220 certTertiaryTroughBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certTertiaryTroughBand_valid :
    checkBandChain12D cert12DGlobal certTertiaryTroughBandStart certTertiaryTroughBandEnd certTertiaryTroughBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 4513192 6809406 7190220
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps ++ certTertiaryTroughBandUpperSteps) certTertiaryTroughBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 4513192 6474840 6809406
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps ++ certTertiaryTroughBandUpperMidSteps) certTertiaryTroughBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 4513192 6159036 6474840
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps ++ certTertiaryTroughBandCentralSteps) certTertiaryTroughBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 4513192 5843314 6159036
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps ++ certTertiaryTroughBandLowerMidSteps) certTertiaryTroughBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 4513192 5500856 5843314
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps ++ certTertiaryTroughBandLowerSteps) certTertiaryTroughBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 4513192 5147844 5500856
    (certTertiaryTroughBandEntrySteps ++ certTertiaryTroughBandInitialSteps) certTertiaryTroughBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 4513192 4824988 5147844
    (certTertiaryTroughBandEntrySteps) certTertiaryTroughBandInitialSteps
    certTertiaryTroughBand_entry_valid certTertiaryTroughBand_initial_valid) certTertiaryTroughBand_lower_valid) certTertiaryTroughBand_lowermid_valid) certTertiaryTroughBand_central_valid) certTertiaryTroughBand_uppermid_valid) certTertiaryTroughBand_upper_valid) certTertiaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity12D
