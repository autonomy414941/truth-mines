module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateLowerResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the lower multi-cut interference band
`[178926 / 1024, 288494 / 1024]` (`241` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certLowerResonanceBandStart : Nat := 178926

def certLowerResonanceBandEnd : Nat := 288494

def certLowerResonanceBandInitialSteps : List Nat := [
  64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128,
  128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 256,
  128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256
]

def certLowerResonanceBandLowerMidSteps : List Nat := [
  256, 128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256, 128
]

def certLowerResonanceBandCentralSteps : List Nat := [
  128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 128, 128, 128, 128,
  128, 128, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128,
  128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128
]

def certLowerResonanceBandUpperMidSteps : List Nat := [
  256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256,
  512, 512, 512, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512,
  256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128
]

def certLowerResonanceBandFinalSteps : List Nat := [
  128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128,
  256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512,
  512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128,
  128
]

def certLowerResonanceBandSteps : List Nat :=
  certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps ++ certLowerResonanceBandFinalSteps

private theorem certLowerResonanceBand_initial_valid :
    checkBandChain8D cert8DGlobal 178926 197102 certLowerResonanceBandInitialSteps = true := by
  decide +kernel

private theorem certLowerResonanceBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 197102 217070 certLowerResonanceBandLowerMidSteps = true := by
  decide +kernel

private theorem certLowerResonanceBand_central_valid :
    checkBandChain8D cert8DGlobal 217070 238062 certLowerResonanceBandCentralSteps = true := by
  decide +kernel

private theorem certLowerResonanceBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 238062 262638 certLowerResonanceBandUpperMidSteps = true := by
  decide +kernel

private theorem certLowerResonanceBand_final_valid :
    checkBandChain8D cert8DGlobal 262638 288494 certLowerResonanceBandFinalSteps = true := by
  decide +kernel

theorem certLowerResonanceBand_valid :
    checkBandChain8D cert8DGlobal certLowerResonanceBandStart certLowerResonanceBandEnd certLowerResonanceBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 178926 262638 288494
    (certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps ++ certLowerResonanceBandUpperMidSteps) certLowerResonanceBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 178926 238062 262638
      (certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerMidSteps ++ certLowerResonanceBandCentralSteps) certLowerResonanceBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 178926 217070 238062
        (certLowerResonanceBandInitialSteps ++ certLowerResonanceBandLowerMidSteps) certLowerResonanceBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 178926 197102 217070
          certLowerResonanceBandInitialSteps certLowerResonanceBandLowerMidSteps
          certLowerResonanceBand_initial_valid certLowerResonanceBand_lowermid_valid)
        certLowerResonanceBand_central_valid)
      certLowerResonanceBand_uppermid_valid)
    certLowerResonanceBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
