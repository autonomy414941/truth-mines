import TruthMines.UnitDistanceDensity14D.CertificateData

/-!
# Fourteen-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
primary spectral trough `[242888 / 16384, 250884 / 16384]` (`411` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity14D

def certPrimaryTroughBandStart : Nat := 242888

def certPrimaryTroughBandEnd : Nat := 250884

private def certPrimaryTroughBandEntrySteps : List Nat := [
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4
]

private def certPrimaryTroughBandInitialSteps : List Nat := [
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4
]

private def certPrimaryTroughBandLowerSteps : List Nat := [
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5,
  5, 5, 5, 5
]

private def certPrimaryTroughBandLowerMidSteps : List Nat := [
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6
]

private def certPrimaryTroughBandCentralSteps : List Nat := [
  6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9,
  9, 9, 9
]

private def certPrimaryTroughBandUpperMidSteps : List Nat := [
  9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13, 14
]

private def certPrimaryTroughBandUpperSteps : List Nat := [
  14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17,
  18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20,
  20, 20, 20
]

private def certPrimaryTroughBandFinalSteps : List Nat := [
  20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23,
  23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 26,
  26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 29,
  29, 29, 29, 29
]
def certPrimaryTroughBandSteps : List Nat :=
  certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps ++ certPrimaryTroughBandFinalSteps

private theorem certPrimaryTroughBand_entry_valid :
    checkBandChain14D cert14DGlobal 242888 243296 certPrimaryTroughBandEntrySteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_initial_valid :
    checkBandChain14D cert14DGlobal 243296 243704 certPrimaryTroughBandInitialSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lower_valid :
    checkBandChain14D cert14DGlobal 243704 244130 certPrimaryTroughBandLowerSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lowermid_valid :
    checkBandChain14D cert14DGlobal 244130 244680 certPrimaryTroughBandLowerMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_central_valid :
    checkBandChain14D cert14DGlobal 244680 245452 certPrimaryTroughBandCentralSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_uppermid_valid :
    checkBandChain14D cert14DGlobal 245452 246614 certPrimaryTroughBandUpperMidSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_upper_valid :
    checkBandChain14D cert14DGlobal 246614 248320 certPrimaryTroughBandUpperSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_final_valid :
    checkBandChain14D cert14DGlobal 248320 250884 certPrimaryTroughBandFinalSteps = true :=
  checkBandChain14D_of_fast (by decide +kernel)
theorem certPrimaryTroughBand_valid :
    checkBandChain14D cert14DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true :=
  (checkBandChain14D_append cert14DGlobal 242888 248320 250884
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps) certPrimaryTroughBandFinalSteps
    (checkBandChain14D_append cert14DGlobal 242888 246614 248320
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps) certPrimaryTroughBandUpperSteps
    (checkBandChain14D_append cert14DGlobal 242888 245452 246614
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps) certPrimaryTroughBandUpperMidSteps
    (checkBandChain14D_append cert14DGlobal 242888 244680 245452
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps) certPrimaryTroughBandCentralSteps
    (checkBandChain14D_append cert14DGlobal 242888 244130 244680
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps) certPrimaryTroughBandLowerMidSteps
    (checkBandChain14D_append cert14DGlobal 242888 243704 244130
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps) certPrimaryTroughBandLowerSteps
    (checkBandChain14D_append cert14DGlobal 242888 243296 243704
    (certPrimaryTroughBandEntrySteps) certPrimaryTroughBandInitialSteps
    certPrimaryTroughBand_entry_valid certPrimaryTroughBand_initial_valid) certPrimaryTroughBand_lower_valid) certPrimaryTroughBand_lowermid_valid) certPrimaryTroughBand_central_valid) certPrimaryTroughBand_uppermid_valid) certPrimaryTroughBand_upper_valid) certPrimaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity14D
