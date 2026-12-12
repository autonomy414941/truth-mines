import TruthMines.UnitDistanceDensity16D.CertificateData

/-!
# Sixteen-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the
primary spectral trough `[258910 / 16384, 262132 / 16384]` (`654` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity16D

def certPrimaryTroughBandStart : Nat := 258910

def certPrimaryTroughBandEnd : Nat := 262132

private def certPrimaryTroughBandEntrySteps : List Nat := [
  8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5
]

private def certPrimaryTroughBandInitialSteps : List Nat := [
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3,
  3, 3
]

private def certPrimaryTroughBandLowerSteps : List Nat := [
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
  3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2
]

private def certPrimaryTroughBandLowerMidSteps : List Nat := [
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2
]

private def certPrimaryTroughBandCentralSteps : List Nat := [
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1
]

private def certPrimaryTroughBandUpperMidSteps : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1
]

private def certPrimaryTroughBandUpperSteps : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1
]

private def certPrimaryTroughBandFinalSteps : List Nat := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1
]
def certPrimaryTroughBandSteps : List Nat :=
  certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps ++ certPrimaryTroughBandFinalSteps

private theorem certPrimaryTroughBand_entry_valid :
    checkBandChain16D cert16DGlobal 258910 259930 certPrimaryTroughBandEntrySteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_initial_valid :
    checkBandChain16D cert16DGlobal 259930 260634 certPrimaryTroughBandInitialSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lower_valid :
    checkBandChain16D cert16DGlobal 260634 261100 certPrimaryTroughBandLowerSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_lowermid_valid :
    checkBandChain16D cert16DGlobal 261100 261428 certPrimaryTroughBandLowerMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_central_valid :
    checkBandChain16D cert16DGlobal 261428 261640 certPrimaryTroughBandCentralSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_uppermid_valid :
    checkBandChain16D cert16DGlobal 261640 261804 certPrimaryTroughBandUpperMidSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_upper_valid :
    checkBandChain16D cert16DGlobal 261804 261968 certPrimaryTroughBandUpperSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)

private theorem certPrimaryTroughBand_final_valid :
    checkBandChain16D cert16DGlobal 261968 262132 certPrimaryTroughBandFinalSteps = true :=
  checkBandChain16D_of_fast (by decide +kernel)
theorem certPrimaryTroughBand_valid :
    checkBandChain16D cert16DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true :=
  (checkBandChain16D_append cert16DGlobal 258910 261968 262132
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandUpperSteps) certPrimaryTroughBandFinalSteps
    (checkBandChain16D_append cert16DGlobal 258910 261804 261968
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps) certPrimaryTroughBandUpperSteps
    (checkBandChain16D_append cert16DGlobal 258910 261640 261804
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps) certPrimaryTroughBandUpperMidSteps
    (checkBandChain16D_append cert16DGlobal 258910 261428 261640
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps ++ certPrimaryTroughBandLowerMidSteps) certPrimaryTroughBandCentralSteps
    (checkBandChain16D_append cert16DGlobal 258910 261100 261428
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerSteps) certPrimaryTroughBandLowerMidSteps
    (checkBandChain16D_append cert16DGlobal 258910 260634 261100
    (certPrimaryTroughBandEntrySteps ++ certPrimaryTroughBandInitialSteps) certPrimaryTroughBandLowerSteps
    (checkBandChain16D_append cert16DGlobal 258910 259930 260634
    (certPrimaryTroughBandEntrySteps) certPrimaryTroughBandInitialSteps
    certPrimaryTroughBand_entry_valid certPrimaryTroughBand_initial_valid) certPrimaryTroughBand_lower_valid) certPrimaryTroughBand_lowermid_valid) certPrimaryTroughBand_central_valid) certPrimaryTroughBand_uppermid_valid) certPrimaryTroughBand_upper_valid) certPrimaryTroughBand_final_valid)

end TruthMines.UnitDistanceDensity16D
