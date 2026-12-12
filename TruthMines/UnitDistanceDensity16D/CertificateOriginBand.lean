import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
near-origin primary Bessel dip `[16384 / 16384, 204052 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certOriginBandStart : Nat := 16384

def certOriginBandEnd : Nat := 204052

private def certOriginBandEntrySteps : List Nat := [
  9663, 8547, 7384, 6313, 5389, 4614, 3972, 3443, 3005, 2641, 2338, 2082, 1866, 1681, 1523, 1386,
  1267, 1162, 1071, 989, 917, 853, 795, 743, 696, 654, 615, 580, 547, 518, 490, 465,
  442, 420, 400, 381, 364, 348, 333, 319, 305, 293, 281, 270, 259, 250, 240, 231,
  223, 215, 208, 200, 194, 187, 181, 175, 169, 164, 159, 154, 149, 145, 140, 136,
  132, 128, 125, 121, 118, 114, 111, 108, 105, 103, 100, 97, 95, 92, 90, 88,
  85
]

private def certOriginBandInitialSteps : List Nat := [
  83, 81, 79, 77, 75, 74, 72, 70, 68, 67, 65, 64, 62, 61, 59, 58,
  57, 56, 54, 53, 52, 51, 50, 49, 47, 46, 45, 45, 44, 43, 42, 41,
  40, 39, 38, 38, 37, 36, 35, 35, 34, 33, 33, 32, 31, 31, 30, 29,
  29, 28, 28, 27, 27, 26, 26, 25, 25, 24, 24, 23, 23, 22, 22, 22,
  21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 17, 17, 17, 17, 16, 16,
  16, 15
]

private def certOriginBandLowerSteps : List Nat := [
  15, 15, 15, 14, 14, 14, 14, 13, 13, 13, 13, 12, 12, 12, 12, 12,
  11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 9,
  9, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4
]

private def certOriginBandLowerMidSteps : List Nat := [
  4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1
]

private def certOriginBandCentralSteps : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1
]

private def certOriginBandUpperMidSteps : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2
]

private def certOriginBandUpperSteps : List Nat := [
  2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8,
  8, 8
]

private def certOriginBandFinalSteps : List Nat := [
  8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10,
  10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13,
  13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16,
  17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 21,
  21, 21, 22, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26,
  26, 26
]
def certOriginBandSteps : List Nat :=
  certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps ++ certOriginBandFinalSteps

private theorem certOriginBand_entry_valid :
    checkBandChain16D cert16DGlobal 16384 192296 certOriginBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certOriginBand_initial_valid :
    checkBandChain16D cert16DGlobal 192296 198632 certOriginBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certOriginBand_lower_valid :
    checkBandChain16D cert16DGlobal 198632 199954 certOriginBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certOriginBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 199954 200310 certOriginBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certOriginBand_central_valid :
    checkBandChain16D cert16DGlobal 200310 200472 certOriginBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certOriginBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 200472 200712 certOriginBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certOriginBand_upper_valid :
    checkBandChain16D cert16DGlobal 200712 201470 certOriginBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certOriginBand_final_valid :
    checkBandChain16D cert16DGlobal 201470 204052 certOriginBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certOriginBand_valid :
    checkBandChain16D cert16DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 16384 201470 204052
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandUpperSteps) certOriginBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 16384 200712 201470
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps) certOriginBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 16384 200472 200712
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps) certOriginBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 16384 200310 200472
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps ++ certOriginBandLowerMidSteps) certOriginBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 16384 199954 200310
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps ++ certOriginBandLowerSteps) certOriginBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 16384 198632 199954
    (certOriginBandEntrySteps ++ certOriginBandInitialSteps) certOriginBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 16384 192296 198632
    (certOriginBandEntrySteps) certOriginBandInitialSteps
    certOriginBand_entry_valid certOriginBand_initial_valid) certOriginBand_lower_valid) certOriginBand_lowermid_valid) certOriginBand_central_valid) certOriginBand_uppermid_valid) certOriginBand_upper_valid) certOriginBand_final_valid)

end TruthMines.UnitDistanceDensity16D
