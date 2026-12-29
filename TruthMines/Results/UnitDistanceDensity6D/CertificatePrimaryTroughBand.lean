module

public import TruthMines.Results.UnitDistanceDensity6D.CertificateData

/-!
# Six-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the primary spectral trough
`[183552 / 1024, 349520 / 1024]` (`733` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

def certPrimaryTroughBandStart : Nat := 183552

def certPrimaryTroughBandEnd : Nat := 349520


def certPrimaryTroughBandInitialSteps : List Nat := [
  64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 256,
  256, 256, 256, 256, 256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32,
  32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 256,
  128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 64, 64,
  64, 128, 128, 256, 256, 256, 256, 256, 256, 256, 256, 128, 128, 64, 64, 64,
  64, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256,
  256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32,
  32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128,
  128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64,
  64, 128
]

def certPrimaryTroughBandLowerMidSteps : List Nat := [
  128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 32,
  32, 32, 16, 16, 16, 16, 16, 32, 32, 32, 32, 64, 64, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 32,
  32, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 32,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64, 128,
  128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 32,
  32, 32, 16, 16, 16, 8, 8, 8, 8, 8, 16, 16, 16, 32, 32, 32,
  64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64,
  64, 64, 32
]

def certPrimaryTroughBandCentralSteps : List Nat := [
  32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64,
  64, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64,
  32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64, 64,
  128, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64,
  32, 32, 32, 16, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 32, 32,
  32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  64, 64
]

def certPrimaryTroughBandUpperMidSteps : List Nat := [
  64, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 32, 32,
  32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 64, 64,
  64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64,
  64, 64, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32,
  32, 32, 32, 64, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 64, 64,
  64, 128, 128
]

def certPrimaryTroughBandFinalSteps : List Nat := [
  128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 32,
  32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32,
  32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128,
  128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64,
  64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64,
  64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32,
  32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256,
  256, 256, 256
]

def certPrimaryTroughBandSteps : List Nat :=
  certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandFinalSteps


private theorem certPrimaryTroughBand_initial_valid :
    checkBandChain6D cert6DGlobal 183552 217216 certPrimaryTroughBandInitialSteps = true := by
  decide +kernel

private theorem certPrimaryTroughBand_lowermid_valid :
    checkBandChain6D cert6DGlobal 217216 248208 certPrimaryTroughBandLowerMidSteps = true := by
  decide +kernel

private theorem certPrimaryTroughBand_central_valid :
    checkBandChain6D cert6DGlobal 248208 280272 certPrimaryTroughBandCentralSteps = true := by
  decide +kernel

private theorem certPrimaryTroughBand_uppermid_valid :
    checkBandChain6D cert6DGlobal 280272 313936 certPrimaryTroughBandUpperMidSteps = true := by
  decide +kernel

private theorem certPrimaryTroughBand_final_valid :
    checkBandChain6D cert6DGlobal 313936 349520 certPrimaryTroughBandFinalSteps = true := by
  decide +kernel

theorem certPrimaryTroughBand_valid :
    checkBandChain6D cert6DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true :=
  checkBandChain6D_append cert6DGlobal 183552 313936 349520
    (certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps) certPrimaryTroughBandFinalSteps
    (checkBandChain6D_append cert6DGlobal 183552 280272 313936
    (certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps) certPrimaryTroughBandUpperMidSteps
    (checkBandChain6D_append cert6DGlobal 183552 248208 280272
    (certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerMidSteps) certPrimaryTroughBandCentralSteps
    (checkBandChain6D_append cert6DGlobal 183552 217216 248208
    (certPrimaryTroughBandInitialSteps) certPrimaryTroughBandLowerMidSteps
    (certPrimaryTroughBand_initial_valid)
    certPrimaryTroughBand_lowermid_valid)
    certPrimaryTroughBand_central_valid)
    certPrimaryTroughBand_uppermid_valid)
    certPrimaryTroughBand_final_valid

end TruthMines.UnitDistanceDensity6D
