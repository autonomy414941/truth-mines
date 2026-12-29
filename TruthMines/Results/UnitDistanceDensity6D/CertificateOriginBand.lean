module

public import TruthMines.Results.UnitDistanceDensity6D.CertificateData

/-!
# Six-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the near-origin primary Bessel dip
`[1024 / 1024, 183552 / 1024]` (`732` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

def certOriginBandStart : Nat := 1024

def certOriginBandEnd : Nat := 183552


def certOriginBandInitialSteps : List Nat := [
  1024, 512, 256, 256, 128, 128, 128, 64, 64, 32, 32, 32, 16, 16, 16, 8,
  8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 16, 16,
  16, 32, 32, 32, 64, 64, 64, 64, 128, 128, 128, 128, 128, 128, 128, 128,
  128, 128, 128, 128, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 128, 128,
  128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 16, 16, 8,
  8, 8, 8, 16, 16, 32, 32, 64, 64, 128, 128, 256, 256, 512, 512, 256,
  256, 256, 128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512,
  512, 256, 128, 128, 64, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512,
  512, 256, 256, 256, 128, 128, 64, 64, 32, 32, 32, 32, 32, 64, 64, 128,
  128, 256
]

def certOriginBandLowerMidSteps : List Nat := [
  256, 512, 512, 256, 256, 256, 128, 128, 64, 32, 32, 32, 16, 8, 8, 8,
  8, 8, 8, 8, 16, 16, 32, 32, 64, 64, 128, 128, 256, 256, 512, 512,
  256, 256, 256, 128, 64, 64, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16,
  32, 32, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 64, 64,
  64, 32, 32, 32, 32, 32, 32, 64, 64, 128, 128, 256, 256, 512, 512, 256,
  256, 256, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 64, 64, 128,
  128, 256, 256, 512, 512, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 16,
  16, 16, 16, 16, 32, 32, 32, 64, 64, 128, 128, 256, 256, 512, 512, 256,
  256, 128, 128, 128, 64, 64, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16,
  32, 32
]

def certOriginBandCentralSteps : List Nat := [
  64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 128, 128, 128, 64, 64, 32,
  32, 32, 16, 16, 16, 16, 16, 16, 32, 32, 64, 64, 128, 128, 256, 256,
  512, 512, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32,
  32, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 128, 128, 128, 64, 64,
  32, 32, 32, 32, 32, 32, 32, 32, 64, 64, 128, 128, 256, 256, 256, 512,
  256, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 16, 16, 16, 16, 16,
  32, 32, 32, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128,
  128, 64, 64, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32,
  64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128, 128, 64, 64,
  32, 32, 16
]

def certOriginBandUpperMidSteps : List Nat := [
  16, 16, 8, 8, 8, 8, 16, 16, 16, 32, 32, 64, 64, 128, 128, 256,
  256, 256, 512, 256, 256, 256, 128, 128, 128, 64, 64, 32, 32, 16, 16, 16,
  16, 8, 16, 16, 16, 16, 16, 32, 32, 64, 64, 128, 128, 256, 256, 256,
  512, 256, 256, 256, 128, 128, 128, 64, 64, 32, 32, 16, 16, 16, 16, 16,
  16, 16, 16, 32, 32, 32, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256,
  256, 128, 128, 128, 64, 64, 32, 32, 16, 16, 16, 16, 16, 16, 16, 32,
  32, 32, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128, 128,
  64, 64, 32, 32, 32, 16, 32, 32, 32, 32, 64, 64, 64, 128, 128, 256,
  256, 256, 512, 256, 256, 256, 128, 128, 64, 64, 64, 32, 32, 32, 32, 32,
  32, 32
]

def certOriginBandFinalSteps : List Nat := [
  32, 32, 64, 64, 128, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128,
  64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 32, 32, 32,
  32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256,
  256, 128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64,
  64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64,
  64, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 256, 256,
  256, 256, 256, 256, 256, 256, 128, 128, 64, 64, 64, 32, 32, 32, 32, 32,
  32, 32, 32, 64, 64, 64, 128, 128, 256, 256, 256, 256, 256, 256, 256, 256,
  128, 128, 64
]

def certOriginBandSteps : List Nat :=
  certOriginBandInitialSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandFinalSteps


private theorem certOriginBand_initial_valid :
    checkBandChain6D cert6DGlobal 1024 37504 certOriginBandInitialSteps = true := by
  decide +kernel

private theorem certOriginBand_lowermid_valid :
    checkBandChain6D cert6DGlobal 37504 74992 certOriginBandLowerMidSteps = true := by
  decide +kernel

private theorem certOriginBand_central_valid :
    checkBandChain6D cert6DGlobal 74992 113264 certOriginBandCentralSteps = true := by
  decide +kernel

private theorem certOriginBand_uppermid_valid :
    checkBandChain6D cert6DGlobal 113264 145664 certOriginBandUpperMidSteps = true := by
  decide +kernel

private theorem certOriginBand_final_valid :
    checkBandChain6D cert6DGlobal 145664 183552 certOriginBandFinalSteps = true := by
  decide +kernel

theorem certOriginBand_valid :
    checkBandChain6D cert6DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true :=
  checkBandChain6D_append cert6DGlobal 1024 145664 183552
    (certOriginBandInitialSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps) certOriginBandFinalSteps
    (checkBandChain6D_append cert6DGlobal 1024 113264 145664
    (certOriginBandInitialSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps) certOriginBandUpperMidSteps
    (checkBandChain6D_append cert6DGlobal 1024 74992 113264
    (certOriginBandInitialSteps ++ certOriginBandLowerMidSteps) certOriginBandCentralSteps
    (checkBandChain6D_append cert6DGlobal 1024 37504 74992
    (certOriginBandInitialSteps) certOriginBandLowerMidSteps
    (certOriginBand_initial_valid)
    certOriginBand_lowermid_valid)
    certOriginBand_central_valid)
    certOriginBand_uppermid_valid)
    certOriginBand_final_valid

end TruthMines.UnitDistanceDensity6D
