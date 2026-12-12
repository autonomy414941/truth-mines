import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-origin primary Bessel dip `[16384 / 16384, 207422 / 16384]` (`411` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certOriginBandStart : Nat := 16384

def certOriginBandEnd : Nat := 207422

private def certOriginBandEntrySteps : List Nat := [
  11116, 9385, 7737, 6347, 5233, 4351, 3656, 3104, 2663, 2306, 2014, 1773, 1572, 1403, 1260, 1137,
  1032, 940, 859, 789, 727, 671, 622, 578, 538, 502, 469, 439, 412, 388, 365, 344,
  325, 307, 291, 276, 262, 248, 236, 225, 214, 204, 194, 186, 177, 169, 162, 155,
  148, 142, 136
]

private def certOriginBandInitialSteps : List Nat := [
  131, 125, 120, 116, 111, 107, 103, 99, 95, 91, 88, 85, 81, 79, 76, 73,
  70, 68, 65, 63, 61, 59, 57, 55, 53, 51, 50, 48, 46, 45, 43, 42,
  40, 39, 38, 37, 36, 34, 33, 32, 31, 30, 29, 28, 28, 27, 26, 25,
  24, 24, 23
]

private def certOriginBandLowerSteps : List Nat := [
  22, 21, 21, 20, 20, 19, 18, 18, 17, 17, 16, 16, 15, 15, 14, 14,
  14, 13, 13, 13, 12, 12, 11, 11, 11, 11, 10, 10, 10, 9, 9, 9,
  9, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6,
  6, 6, 6, 5
]

private def certOriginBandLowerMidSteps : List Nat := [
  5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4
]

private def certOriginBandCentralSteps : List Nat := [
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7,
  7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11,
  11, 11, 11
]

private def certOriginBandUpperMidSteps : List Nat := [
  12, 12, 12, 13, 13, 13, 14, 14, 15, 15, 15, 16, 16, 17, 17, 17,
  18, 18, 19, 19, 20, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26,
  27, 28, 29, 29, 30, 31, 32, 32, 33, 34, 35, 36, 37, 38, 39, 39,
  40, 41, 42, 43
]

private def certOriginBandUpperSteps : List Nat := [
  44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62,
  64, 65, 66, 68, 69, 70, 72, 73, 75, 76, 78, 79, 81, 82, 84, 85,
  87, 88, 90, 91, 93, 94, 96, 98, 99, 101, 102, 104, 105, 107, 108, 110,
  111, 113, 114
]

private def certOriginBandFinalSteps : List Nat := [
  116, 117, 119, 120, 122, 123, 124, 126, 127, 128, 129, 131, 132, 133, 134, 135,
  136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 145, 146, 147, 147, 148, 148,
  149, 149, 150, 150, 150, 151, 151, 151, 151, 151, 151, 152, 151, 151, 151, 151,
  151, 151, 151, 150
]
def certOriginBandSteps : List Nat :=
  certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps ++ certOriginBandFinalSteps

private theorem certOriginBand_entry_valid :
    checkBandChain14D cert14DGlobal 16384 173962 certOriginBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certOriginBand_initial_valid :
    checkBandChain14D cert14DGlobal 173962 180042 certOriginBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certOriginBand_lower_valid :
    checkBandChain14D cert14DGlobal 180042 181240 certOriginBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certOriginBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 181240 181666 certOriginBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certOriginBand_central_valid :
    checkBandChain14D cert14DGlobal 181666 182346 certOriginBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certOriginBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 182346 184900 certOriginBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certOriginBand_upper_valid :
    checkBandChain14D cert14DGlobal 184900 192792 certOriginBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certOriginBand_final_valid :
    checkBandChain14D cert14DGlobal 192792 207422 certOriginBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certOriginBand_valid :
    checkBandChain14D cert14DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 16384 192792 207422
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps) certOriginBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 16384 184900 192792
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps) certOriginBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 16384 182346 184900
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps) certOriginBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 16384 181666 182346
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps) certOriginBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 16384 181240 181666
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps) certOriginBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 16384 180042 181240
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps) certOriginBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 16384 173962 180042
    (certOriginBandEntrySteps) certOriginBandInitialSteps
    certOriginBand_entry_valid certOriginBand_initial_valid) certOriginBand_lower_valid) certOriginBand_lowermid_valid) certOriginBand_central_valid) certOriginBand_uppermid_valid) certOriginBand_upper_valid) certOriginBand_final_valid)

end TruthMines.UnitDistanceDensity14D
