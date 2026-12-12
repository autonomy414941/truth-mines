import TruthMines.UnitDistanceDensity18D.CertificateData

/-!
# Eighteen-Dimensional Dual Certificate Verification: `CertificateInitialSlopeBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
initial descending Bessel slope `[876178 / 65536, 1026912 / 65536]` (`774` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity18D

def certInitialSlopeBandStart : Nat := 876178

def certInitialSlopeBandEnd : Nat := 1026912

private def certInitialSlopeBandEntrySteps : List Nat := [
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
  9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12
]

private def certInitialSlopeBandInitialSteps : List Nat := [
  12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14,
  14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16,
  16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18,
  19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21,
  21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 24, 24, 24,
  24, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27, 27, 27, 27,
  28
]

private def certInitialSlopeBandLowerSteps : List Nat := [
  28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 31, 31, 31, 31,
  32, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 35, 35, 35, 35, 36,
  36, 36, 37, 37, 37, 37, 38, 38, 38, 39, 39, 39, 39, 40, 40, 40,
  41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 46,
  46, 46, 47, 47, 47, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 52,
  52, 52, 53, 53, 53, 54, 54, 55, 55, 55, 56, 56, 57, 57, 57, 58,
  58
]

private def certInitialSlopeBandLowerMidSteps : List Nat := [
  59, 59, 60, 60, 60, 61, 61, 62, 62, 63, 63, 63, 64, 64, 65, 65,
  66, 66, 67, 67, 68, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73,
  73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81,
  81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89,
  90, 90, 91, 91, 92, 92, 93, 93, 94, 94, 95, 95, 96, 97, 97, 98,
  98, 99, 99, 100, 100, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 107,
  107
]

private def certInitialSlopeBandCentralSteps : List Nat := [
  108, 108, 109, 109, 110, 111, 111, 112, 112, 113, 113, 114, 114, 115, 116, 116,
  117, 117, 118, 118, 119, 120, 120, 121, 121, 122, 122, 123, 123, 124, 125, 125,
  126, 126, 127, 127, 128, 128, 129, 130, 130, 131, 131, 132, 132, 133, 133, 134,
  134, 135, 135, 136, 136, 137, 138, 138, 139, 139, 140, 140, 141, 141, 142, 142,
  143, 143, 144, 144, 145, 145, 146, 146, 147, 147, 148, 148, 148, 149, 149, 150,
  150, 151, 151, 152, 152, 153, 153, 153, 154, 154, 155, 155, 156, 156, 156, 157
]

private def certInitialSlopeBandUpperMidSteps : List Nat := [
  157, 158, 158, 159, 159, 159, 160, 160, 160, 161, 161, 162, 162, 162, 163, 163,
  163, 164, 164, 164, 165, 165, 165, 166, 166, 166, 167, 167, 167, 168, 168, 168,
  169, 169, 169, 169, 170, 170, 170, 170, 171, 171, 171, 171, 172, 172, 172, 172,
  173, 173, 173, 173, 173, 174, 174, 174, 174, 174, 175, 175, 175, 175, 175, 175,
  176, 176, 176, 176, 176, 176, 176, 177, 177, 177, 177, 177, 177, 177, 177, 177,
  177, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178,
  178
]

private def certInitialSlopeBandUpperSteps : List Nat := [
  178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178, 178,
  178, 178, 178, 178, 178, 178, 178, 178, 177, 177, 177, 177, 177, 177, 177, 177,
  177, 177, 176, 176, 176, 176, 176, 176, 176, 176, 175, 175, 175, 175, 175, 175,
  175, 174, 174, 174, 174, 174, 174, 173, 173, 173, 173, 173, 173, 172, 172, 172,
  172, 172, 171, 171, 171, 171, 171, 170, 170, 170, 170, 169, 169, 169, 169, 169,
  168, 168, 168, 168, 167, 167, 167, 167, 166, 166, 166, 166, 165, 165, 165, 165,
  164
]

private def certInitialSlopeBandFinalSteps : List Nat := [
  164, 164, 164, 163, 163, 163, 162, 162, 162, 162, 161, 161, 161, 161, 160, 160,
  160, 159, 159, 159, 158, 158, 158, 158, 157, 157, 157, 156, 156, 156, 156, 155,
  155, 155, 154, 154, 154, 153, 153, 153, 152, 152, 152, 152, 151, 151, 151, 150,
  150, 150, 149, 149, 149, 148, 148, 148, 147, 147, 147, 146, 146, 146, 146, 145,
  145, 145, 144, 144, 144, 143, 143, 143, 142, 142, 142, 141, 141, 141, 140, 140,
  140, 139, 139, 139, 138, 138, 138, 137, 137, 137, 136, 136, 136, 135, 135, 135,
  134
]
def certInitialSlopeBandSteps : List Nat :=
  certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps ++ certInitialSlopeBandFinalSteps

private theorem certInitialSlopeBand_entry_valid :
    checkBandChain18D cert18DGlobal 876178 877816 certInitialSlopeBandEntrySteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_initial_valid :
    checkBandChain18D cert18DGlobal 877816 881504 certInitialSlopeBandInitialSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lower_valid :
    checkBandChain18D cert18DGlobal 881504 889556 certInitialSlopeBandLowerSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lowermid_valid :
    checkBandChain18D cert18DGlobal 889556 905422 certInitialSlopeBandLowerMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_central_valid :
    checkBandChain18D cert18DGlobal 905422 931054 certInitialSlopeBandCentralSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_uppermid_valid :
    checkBandChain18D cert18DGlobal 931054 964214 certInitialSlopeBandUpperMidSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_upper_valid :
    checkBandChain18D cert18DGlobal 964214 997864 certInitialSlopeBandUpperSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_final_valid :
    checkBandChain18D cert18DGlobal 997864 1026912 certInitialSlopeBandFinalSteps = true :=
  checkBandChain18D_of_fast (by decide +kernel)
theorem certInitialSlopeBand_valid :
    checkBandChain18D cert18DGlobal certInitialSlopeBandStart certInitialSlopeBandEnd certInitialSlopeBandSteps = true :=
  (checkBandChain18D_append cert18DGlobal 876178 997864 1026912
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps) certInitialSlopeBandFinalSteps
    (checkBandChain18D_append cert18DGlobal 876178 964214 997864
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps) certInitialSlopeBandUpperSteps
    (checkBandChain18D_append cert18DGlobal 876178 931054 964214
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps) certInitialSlopeBandUpperMidSteps
    (checkBandChain18D_append cert18DGlobal 876178 905422 931054
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps) certInitialSlopeBandCentralSteps
    (checkBandChain18D_append cert18DGlobal 876178 889556 905422
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps) certInitialSlopeBandLowerMidSteps
    (checkBandChain18D_append cert18DGlobal 876178 881504 889556
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps) certInitialSlopeBandLowerSteps
    (checkBandChain18D_append cert18DGlobal 876178 877816 881504
    (certInitialSlopeBandEntrySteps) certInitialSlopeBandInitialSteps
    certInitialSlopeBand_entry_valid certInitialSlopeBand_initial_valid) certInitialSlopeBand_lower_valid) certInitialSlopeBand_lowermid_valid) certInitialSlopeBand_central_valid) certInitialSlopeBand_uppermid_valid) certInitialSlopeBand_upper_valid) certInitialSlopeBand_final_valid)

end TruthMines.UnitDistanceDensity18D
