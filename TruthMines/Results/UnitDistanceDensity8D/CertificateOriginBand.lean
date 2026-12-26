module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the near-origin primary Bessel dip
`[1024 / 1024, 27038 / 1024]` (`234` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certOriginBandStart : Nat := 1024

def certOriginBandEnd : Nat := 27038

def certOriginBandInitialSteps : List Nat := [
  1024, 512, 256, 256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32,
  32, 16, 16, 16, 16, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 2,
  2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2
]

def certOriginBandLowerMidSteps : List Nat := [
  2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8,
  16, 16, 16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64,
  64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 32, 32, 32, 32, 32
]

def certOriginBandCentralSteps : List Nat := [
  32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
]

def certOriginBandUpperMidSteps : List Nat := [
  2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 8,
  8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32,
  32, 32, 32, 32, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128
]

def certOriginBandFinalSteps : List Nat := [
  128, 128, 128, 128, 128, 128, 128, 128, 64, 64, 64, 256, 128, 128, 128, 64,
  32, 32, 16, 16, 8, 8, 8, 8, 16, 16, 32, 64, 64, 128, 256, 512,
  512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 512, 128, 32, 16, 4
]

def certOriginBandSteps : List Nat :=
  certOriginBandInitialSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps ++ certOriginBandFinalSteps

private theorem certOriginBand_initial_valid :
    checkBandChain8D cert8DGlobal 1024 7778 certOriginBandInitialSteps = true := by
  decide +kernel

private theorem certOriginBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 7778 10550 certOriginBandLowerMidSteps = true := by
  decide +kernel

private theorem certOriginBand_central_valid :
    checkBandChain8D cert8DGlobal 10550 11338 certOriginBandCentralSteps = true := by
  decide +kernel

private theorem certOriginBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 11338 14006 certOriginBandUpperMidSteps = true := by
  decide +kernel

private theorem certOriginBand_final_valid :
    checkBandChain8D cert8DGlobal 14006 27038 certOriginBandFinalSteps = true := by
  decide +kernel

theorem certOriginBand_valid :
    checkBandChain8D cert8DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 1024 14006 27038
    (certOriginBandInitialSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps ++ certOriginBandUpperMidSteps) certOriginBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 1024 11338 14006
      (certOriginBandInitialSteps ++ certOriginBandLowerMidSteps ++ certOriginBandCentralSteps) certOriginBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 1024 10550 11338
        (certOriginBandInitialSteps ++ certOriginBandLowerMidSteps) certOriginBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 1024 7778 10550
          certOriginBandInitialSteps certOriginBandLowerMidSteps
          certOriginBand_initial_valid certOriginBand_lowermid_valid)
        certOriginBand_central_valid)
      certOriginBand_uppermid_valid)
    certOriginBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
