import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateInitialSlopeBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
initial descending Bessel slope `[204052 / 16384, 258910 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certInitialSlopeBandStart : Nat := 204052

def certInitialSlopeBandEnd : Nat := 258910

private def certInitialSlopeBandEntrySteps : List Nat := [
  27, 27, 27, 28, 28, 29, 29, 29, 30, 30, 30, 31, 31, 32, 32, 32,
  33, 33, 34, 34, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 39, 39,
  40, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47,
  47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54,
  55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 59, 60, 60, 61, 61, 62,
  62
]

private def certInitialSlopeBandInitialSteps : List Nat := [
  63, 63, 64, 64, 65, 65, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69,
  70, 70, 70, 71, 71, 72, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75,
  76, 76, 76, 76, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 80,
  80, 80, 80, 80, 81, 81, 81, 81, 81, 82, 82, 82, 82, 82, 82, 82,
  82, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83,
  83, 83
]

private def certInitialSlopeBandLowerSteps : List Nat := [
  83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 82, 82, 82,
  82, 82, 82, 82, 82, 82, 81, 81, 81, 81, 81, 81, 80, 80, 80, 80,
  80, 80, 79, 79, 79, 79, 79, 78, 78, 78, 78, 77, 77, 77, 77, 77,
  76, 76, 76, 76, 75, 75, 75, 75, 74, 74, 74, 74, 73, 73, 73, 72,
  72, 72, 72, 71, 71, 71, 71, 70, 70, 70, 69, 69, 69, 69, 68, 68,
  68, 67
]

private def certInitialSlopeBandLowerMidSteps : List Nat := [
  67, 67, 67, 66, 66, 66, 65, 65, 65, 64, 64, 64, 64, 63, 63, 63,
  62, 62, 62, 62, 61, 61, 61, 60, 60, 60, 60, 59, 59, 59, 58, 58,
  58, 57, 57, 57, 57, 56, 56, 56, 56, 55, 55, 55, 54, 54, 54, 54,
  53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 50, 49, 49,
  49, 49, 48, 48, 48, 48, 47, 47, 47, 47, 46, 46, 46, 46, 45, 45,
  45, 45
]

private def certInitialSlopeBandCentralSteps : List Nat := [
  44, 44, 44, 44, 43, 43, 43, 43, 43, 42, 42, 42, 42, 41, 41, 41,
  41, 40, 40, 40, 40, 40, 39, 39, 39, 39, 38, 38, 38, 38, 38, 37,
  37, 37, 37, 37, 36, 36, 36, 36, 36, 35, 35, 35, 35, 35, 34, 34,
  34, 34, 34, 33, 33, 33, 33, 33, 33, 32, 32, 32, 32, 32, 31, 31,
  31, 31, 31, 31, 30, 30, 30, 30, 30, 30, 29, 29, 29, 29, 29, 29,
  28
]

private def certInitialSlopeBandUpperMidSteps : List Nat := [
  28, 28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 27, 27, 26, 26, 26,
  26, 26, 26, 25, 25, 25, 25, 25, 25, 25, 25, 24, 24, 24, 24, 24,
  24, 24, 23, 23, 23, 23, 23, 23, 23, 23, 22, 22, 22, 22, 22, 22,
  22, 22, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 20, 20, 20,
  20, 20, 20, 20, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 18, 18,
  18, 18
]

private def certInitialSlopeBandUpperSteps : List Nat := [
  18, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17,
  17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12
]

private def certInitialSlopeBandFinalSteps : List Nat := [
  12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8
]
def certInitialSlopeBandSteps : List Nat :=
  certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps ++ certInitialSlopeBandFinalSteps

private theorem certInitialSlopeBand_entry_valid :
    checkBandChain16D cert16DGlobal 204052 211130 certInitialSlopeBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_initial_valid :
    checkBandChain16D cert16DGlobal 211130 223634 certInitialSlopeBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lower_valid :
    checkBandChain16D cert16DGlobal 223634 236280 certInitialSlopeBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 236280 245390 certInitialSlopeBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_central_valid :
    checkBandChain16D cert16DGlobal 245390 251200 certInitialSlopeBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 251200 254944 certInitialSlopeBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_upper_valid :
    checkBandChain16D cert16DGlobal 254944 257346 certInitialSlopeBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_final_valid :
    checkBandChain16D cert16DGlobal 257346 258910 certInitialSlopeBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certInitialSlopeBand_valid :
    checkBandChain16D cert16DGlobal certInitialSlopeBandStart certInitialSlopeBandEnd certInitialSlopeBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 204052 257346 258910
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps) certInitialSlopeBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 204052 254944 257346
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps) certInitialSlopeBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 204052 251200 254944
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps) certInitialSlopeBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 204052 245390 251200
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps) certInitialSlopeBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 204052 236280 245390
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps) certInitialSlopeBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 204052 223634 236280
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps) certInitialSlopeBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 204052 211130 223634
    (certInitialSlopeBandEntrySteps) certInitialSlopeBandInitialSteps
    certInitialSlopeBand_entry_valid certInitialSlopeBand_initial_valid) certInitialSlopeBand_lower_valid) certInitialSlopeBand_lowermid_valid) certInitialSlopeBand_central_valid) certInitialSlopeBand_uppermid_valid) certInitialSlopeBand_upper_valid) certInitialSlopeBand_final_valid)

end TruthMines.UnitDistanceDensity16D
