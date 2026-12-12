import TruthMines.UnitDistanceDensity12D.CertificateData

/-!
# Twelve-Dimensional Dual Certificate Verification: `CertificateInitialSlopeBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
initial descending Bessel slope `[219722 / 16384, 229740 / 16384]` (`348` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity12D

def certInitialSlopeBandStart : Nat := 219722

def certInitialSlopeBandEnd : Nat := 229740

private def certInitialSlopeBandEntrySteps : List Nat := [
  34, 34, 33, 32, 31, 31, 30, 29, 29, 28, 27, 27, 26, 25, 25, 24,
  24, 23, 23, 22, 22, 21, 21, 20, 20, 19, 19, 19, 18, 18, 17, 17,
  17, 16, 16, 15, 15, 15, 14, 14, 14, 13, 13
]

private def certInitialSlopeBandInitialSteps : List Nat := [
  13, 13, 12, 12, 12, 12, 11, 11, 11, 11, 10, 10, 10, 10, 9, 9,
  9, 9, 9, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7,
  6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5
]

private def certInitialSlopeBandLowerSteps : List Nat := [
  5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3
]

private def certInitialSlopeBandLowerMidSteps : List Nat := [
  3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3
]

private def certInitialSlopeBandCentralSteps : List Nat := [
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5
]

private def certInitialSlopeBandUpperMidSteps : List Nat := [
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6,
  6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9,
  9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11
]

private def certInitialSlopeBandUpperSteps : List Nat := [
  11, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16,
  16, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 22, 22, 23,
  23, 24, 24, 25, 25, 26, 27, 27, 28, 28, 29
]

private def certInitialSlopeBandFinalSteps : List Nat := [
  30, 30, 31, 32, 32, 33, 34, 35, 35, 36, 37, 38, 39, 39, 40, 41,
  42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58,
  59, 61, 62, 63, 64, 66, 67, 69, 70, 72, 73, 75
]
def certInitialSlopeBandSteps : List Nat :=
  certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps ++ certInitialSlopeBandFinalSteps

private theorem certInitialSlopeBand_entry_valid :
    checkBandChain12D cert12DGlobal 219722 221622 certInitialSlopeBandEntrySteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_initial_valid :
    checkBandChain12D cert12DGlobal 221622 222358 certInitialSlopeBandInitialSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lower_valid :
    checkBandChain12D cert12DGlobal 222358 222670 certInitialSlopeBandLowerSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_lowermid_valid :
    checkBandChain12D cert12DGlobal 222670 222860 certInitialSlopeBandLowerMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_central_valid :
    checkBandChain12D cert12DGlobal 222860 223150 certInitialSlopeBandCentralSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_uppermid_valid :
    checkBandChain12D cert12DGlobal 223150 223798 certInitialSlopeBandUpperMidSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_upper_valid :
    checkBandChain12D cert12DGlobal 223798 225424 certInitialSlopeBandUpperSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)

private theorem certInitialSlopeBand_final_valid :
    checkBandChain12D cert12DGlobal 225424 229740 certInitialSlopeBandFinalSteps = true :=
  checkBandChain12D_of_fast (by decide +kernel)
theorem certInitialSlopeBand_valid :
    checkBandChain12D cert12DGlobal certInitialSlopeBandStart certInitialSlopeBandEnd certInitialSlopeBandSteps = true :=
  (checkBandChain12D_append cert12DGlobal 219722 225424 229740
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps ++ certInitialSlopeBandUpperSteps) certInitialSlopeBandFinalSteps
    (checkBandChain12D_append cert12DGlobal 219722 223798 225424
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps ++ certInitialSlopeBandUpperMidSteps) certInitialSlopeBandUpperSteps
    (checkBandChain12D_append cert12DGlobal 219722 223150 223798
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps ++ certInitialSlopeBandCentralSteps) certInitialSlopeBandUpperMidSteps
    (checkBandChain12D_append cert12DGlobal 219722 222860 223150
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps ++ certInitialSlopeBandLowerMidSteps) certInitialSlopeBandCentralSteps
    (checkBandChain12D_append cert12DGlobal 219722 222670 222860
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps ++ certInitialSlopeBandLowerSteps) certInitialSlopeBandLowerMidSteps
    (checkBandChain12D_append cert12DGlobal 219722 222358 222670
    (certInitialSlopeBandEntrySteps ++ certInitialSlopeBandInitialSteps) certInitialSlopeBandLowerSteps
    (checkBandChain12D_append cert12DGlobal 219722 221622 222358
    (certInitialSlopeBandEntrySteps) certInitialSlopeBandInitialSteps
    certInitialSlopeBand_entry_valid certInitialSlopeBand_initial_valid) certInitialSlopeBand_lower_valid) certInitialSlopeBand_lowermid_valid) certInitialSlopeBand_central_valid) certInitialSlopeBand_uppermid_valid) certInitialSlopeBand_upper_valid) certInitialSlopeBand_final_valid)

end TruthMines.UnitDistanceDensity12D
