import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-origin primary Bessel dip `[65536 / 65536, 876178 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certOriginBandStart : Nat := 65536

def certOriginBandEnd : Nat := 876178

private def certOriginBandEntrySteps : List Nat := [
  32137, 29526, 26600, 23685, 20967, 18530, 16394, 14545, 12953, 11584, 10407, 9392, 8513, 7750, 7084, 6500,
  5986, 5531, 5127, 4766, 4444, 4153, 3892, 3655, 3439, 3243, 3064, 2900, 2750, 2611, 2483, 2364,
  2254, 2152, 2057, 1969, 1886, 1808, 1736, 1668, 1604, 1544, 1487, 1433, 1383, 1335, 1289, 1246,
  1205, 1167, 1130, 1095, 1061, 1029, 999, 970, 942, 915, 890, 865, 842, 819, 798, 777,
  757, 738, 720, 702, 685, 668, 653, 637, 622, 608, 594, 581, 568, 556, 544, 532,
  521, 510, 499, 489, 479, 469, 459, 450, 441, 433, 424, 416, 408, 401, 393, 386
]

private def certOriginBandInitialSteps : List Nat := [
  379, 372, 365, 358, 352, 346, 340, 334, 328, 322, 317, 311, 306, 301, 296, 291,
  286, 282, 277, 272, 268, 264, 260, 256, 252, 248, 244, 240, 236, 233, 229, 226,
  222, 219, 216, 213, 209, 206, 203, 200, 198, 195, 192, 189, 187, 184, 181, 179,
  176, 174, 171, 169, 167, 165, 162, 160, 158, 156, 154, 152, 150, 148, 146, 144,
  142, 140, 138, 137, 135, 133, 131, 130, 128, 126, 125, 123, 122, 120, 119, 117,
  116, 114, 113, 112, 110, 109, 108, 106, 105, 104, 102, 101, 100, 99, 98, 97,
  95
]

private def certOriginBandLowerSteps : List Nat := [
  94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79,
  78, 77, 76, 76, 75, 74, 73, 72, 71, 71, 70, 69, 68, 68, 67, 66,
  65, 65, 64, 63, 63, 62, 61, 61, 60, 59, 59, 58, 57, 57, 56, 56,
  55, 54, 54, 53, 53, 52, 52, 51, 50, 50, 49, 49, 48, 48, 47, 47,
  46, 46, 45, 45, 44, 44, 44, 43, 43, 42, 42, 41, 41, 40, 40, 40,
  39, 39, 38, 38, 38, 37, 37, 37, 36, 36, 35, 35, 35, 34, 34, 34,
  33
]

private def certOriginBandLowerMidSteps : List Nat := [
  33, 33, 32, 32, 32, 31, 31, 31, 30, 30, 30, 30, 29, 29, 29, 28,
  28, 28, 28, 27, 27, 27, 27, 26, 26, 26, 26, 25, 25, 25, 25, 24,
  24, 24, 24, 23, 23, 23, 23, 22, 22, 22, 22, 22, 21, 21, 21, 21,
  21, 20, 20, 20, 20, 20, 19, 19, 19, 19, 19, 19, 18, 18, 18, 18,
  18, 18, 17, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 15, 15,
  15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13,
  13
]

private def certOriginBandCentralSteps : List Nat := [
  13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6
]

private def certOriginBandUpperMidSteps : List Nat := [
  6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3
]

private def certOriginBandUpperSteps : List Nat := [
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3
]

private def certOriginBandFinalSteps : List Nat := [
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6,
  6
]
def certOriginBandSteps : List Nat :=
  certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps ++ certOriginBandFinalSteps

private theorem certOriginBand_entry_valid :
    checkBandChain18D cert18DGlobal 65536 818882 certOriginBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certOriginBand_initial_valid :
    checkBandChain18D cert18DGlobal 818882 856864 certOriginBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certOriginBand_lower_valid :
    checkBandChain18D cert18DGlobal 856864 868092 certOriginBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certOriginBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 868092 872250 certOriginBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certOriginBand_central_valid :
    checkBandChain18D cert18DGlobal 872250 873940 certOriginBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certOriginBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 873940 874768 certOriginBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certOriginBand_upper_valid :
    checkBandChain18D cert18DGlobal 874768 875350 certOriginBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certOriginBand_final_valid :
    checkBandChain18D cert18DGlobal 875350 876178 certOriginBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certOriginBand_valid :
    checkBandChain18D cert18DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 65536 875350 876178
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps) certOriginBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 65536 874768 875350
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps) certOriginBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 65536 873940 874768
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps) certOriginBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 65536 872250 873940
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps) certOriginBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 65536 868092 872250
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps) certOriginBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 65536 856864 868092
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps) certOriginBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 65536 818882 856864
    (certOriginBandEntrySteps) certOriginBandInitialSteps
    certOriginBand_entry_valid certOriginBand_initial_valid) certOriginBand_lower_valid) certOriginBand_lowermid_valid) certOriginBand_central_valid) certOriginBand_uppermid_valid) certOriginBand_upper_valid) certOriginBand_final_valid)

end TruthMines.UnitDistanceDensity18D
