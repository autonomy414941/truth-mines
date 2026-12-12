import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificateInitialSlopeBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
initial descending Bessel slope `[207422 / 16384, 242888 / 16384]` (`412` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certInitialSlopeBandStart : Nat := 207422

def certInitialSlopeBandEnd : Nat := 242888

private def certInitialSlopeBandEntrySteps : List Nat := [
  150, 150, 149, 149, 148, 148, 147, 147, 146, 146, 145, 145, 144, 143, 143, 142,
  141, 140, 140, 139, 138, 137, 137, 136, 135, 134, 133, 132, 131, 130, 130, 129,
  128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113,
  112, 111, 111
]

private def certInitialSlopeBandInitialSteps : List Nat := [
  110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95,
  94, 94, 93, 92, 91, 90, 89, 88, 87, 87, 86, 85, 84, 83, 82, 82,
  81, 80, 79, 78, 78, 77, 76, 75, 75, 74, 73, 72, 72, 71, 70, 69,
  69, 68, 67, 67
]

private def certInitialSlopeBandLowerSteps : List Nat := [
  66, 65, 65, 64, 63, 63, 62, 61, 61, 60, 60, 59, 58, 58, 57, 57,
  56, 55, 55, 54, 54, 53, 53, 52, 52, 51, 51, 50, 50, 49, 48, 48,
  48, 47, 47, 46, 46, 45, 45, 44, 44, 43, 43, 42, 42, 42, 41, 41,
  40, 40, 40
]

private def certInitialSlopeBandLowerMidSteps : List Nat := [
  39, 39, 38, 38, 38, 37, 37, 37, 36, 36, 35, 35, 35, 34, 34, 34,
  33, 33, 33, 32, 32, 32, 31, 31, 31, 31, 30, 30, 30, 29, 29, 29,
  28, 28, 28, 28, 27, 27, 27, 27, 26, 26, 26, 26, 25, 25, 25, 25,
  24, 24, 24, 24
]

private def certInitialSlopeBandCentralSteps : List Nat := [
  23, 23, 23, 23, 23, 22, 22, 22, 22, 21, 21, 21, 21, 21, 20, 20,
  20, 20, 20, 20, 19, 19, 19, 19, 19, 18, 18, 18, 18, 18, 18, 17,
  17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15, 15,
  15, 15, 15
]

private def certInitialSlopeBandUpperMidSteps : List Nat := [
  14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  9, 9, 9, 9
]

private def certInitialSlopeBandUpperSteps : List Nat := [
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6,
  6, 6, 6
]

private def certInitialSlopeBandFinalSteps : List Nat := [
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 4
]
def certInitialSlopeBandSteps : List Nat :=
  certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps ++ certInitialSlopeBandFinalSteps

private theorem certInitialSlopeBand_entry_valid :
    checkBandChain14D cert14DGlobal 207422 220954 certInitialSlopeBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_initial_valid :
    checkBandChain14D cert14DGlobal 220954 229990 certInitialSlopeBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lower_valid :
    checkBandChain14D cert14DGlobal 229990 235262 certInitialSlopeBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 235262 238458 certInitialSlopeBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_central_valid :
    checkBandChain14D cert14DGlobal 238458 240358 certInitialSlopeBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 240358 241566 certInitialSlopeBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_upper_valid :
    checkBandChain14D cert14DGlobal 241566 242336 certInitialSlopeBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_final_valid :
    checkBandChain14D cert14DGlobal 242336 242888 certInitialSlopeBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certInitialSlopeBand_valid :
    checkBandChain14D cert14DGlobal certInitialSlopeBandStart certInitialSlopeBandEnd certInitialSlopeBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 207422 242336 242888
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps) certInitialSlopeBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 207422 241566 242336
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps) certInitialSlopeBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 207422 240358 241566
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps) certInitialSlopeBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 207422 238458 240358
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps) certInitialSlopeBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 207422 235262 238458
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps) certInitialSlopeBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 207422 229990 235262
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps) certInitialSlopeBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 207422 220954 229990
    (certInitialSlopeBandEntrySteps) certInitialSlopeBandInitialSteps
    certInitialSlopeBand_entry_valid certInitialSlopeBand_initial_valid) certInitialSlopeBand_lower_valid) certInitialSlopeBand_lowermid_valid) certInitialSlopeBand_central_valid) certInitialSlopeBand_uppermid_valid) certInitialSlopeBand_upper_valid) certInitialSlopeBand_final_valid)

end TruthMines.UnitDistanceDensity14D
