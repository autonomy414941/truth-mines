module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the primary Bessel trough and first resonance
`[27038 / 1024, 82926 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certPrimaryTroughBandStart : Nat := 27038

def certPrimaryTroughBandEnd : Nat := 82926

def certPrimaryTroughBandInitialSteps : List Nat := [
  256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32,
  32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 32, 32, 32, 16, 16, 8, 8, 8, 8
]

def certPrimaryTroughBandLowerMidSteps : List Nat := [
  8, 8, 8, 8, 8, 16, 16, 16, 32, 32, 32, 64, 64, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 32,
  32, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 256
]

def certPrimaryTroughBandCentralSteps : List Nat := [
  256, 256, 256, 256, 256, 256, 256, 128, 128, 64, 64, 64, 32, 32, 32, 16,
  16, 16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 256, 256, 256, 256,
  256, 256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 64,
  64
]

def certPrimaryTroughBandUpperMidSteps : List Nat := [
  64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128, 128, 64, 64, 64,
  64, 64, 64, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128,
  128, 64, 64, 64, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 256, 256
]

def certPrimaryTroughBandFinalSteps : List Nat := [
  256, 512, 256, 256, 256, 128, 128, 128, 64, 64, 32, 32, 32, 16, 16, 16,
  16, 16, 16, 16, 32, 32, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256,
  256, 128, 128, 128, 64, 64, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16,
  32
]

def certPrimaryTroughBandSteps : List Nat :=
  certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps ++ certPrimaryTroughBandFinalSteps

private theorem certPrimaryTroughBand_initial_valid :
    checkBandChain8D cert8DGlobal 27038 37598 certPrimaryTroughBandInitialSteps = true := by
  decide +kernel

private theorem certPrimaryTroughBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 37598 45774 certPrimaryTroughBandLowerMidSteps = true := by
  decide +kernel

private theorem certPrimaryTroughBand_central_valid :
    checkBandChain8D cert8DGlobal 45774 57390 certPrimaryTroughBandCentralSteps = true := by
  decide +kernel

private theorem certPrimaryTroughBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 57390 71918 certPrimaryTroughBandUpperMidSteps = true := by
  decide +kernel

private theorem certPrimaryTroughBand_final_valid :
    checkBandChain8D cert8DGlobal 71918 82926 certPrimaryTroughBandFinalSteps = true := by
  decide +kernel

theorem certPrimaryTroughBand_valid :
    checkBandChain8D cert8DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 27038 71918 82926
    (certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps ++ certPrimaryTroughBandUpperMidSteps) certPrimaryTroughBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 27038 57390 71918
      (certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerMidSteps ++ certPrimaryTroughBandCentralSteps) certPrimaryTroughBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 27038 45774 57390
        (certPrimaryTroughBandInitialSteps ++ certPrimaryTroughBandLowerMidSteps) certPrimaryTroughBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 27038 37598 45774
          certPrimaryTroughBandInitialSteps certPrimaryTroughBandLowerMidSteps
          certPrimaryTroughBand_initial_valid certPrimaryTroughBand_lowermid_valid)
        certPrimaryTroughBand_central_valid)
      certPrimaryTroughBand_uppermid_valid)
    certPrimaryTroughBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
