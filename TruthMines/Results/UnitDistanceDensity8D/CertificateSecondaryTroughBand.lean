module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateSecondaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the secondary Bessel trough
`[82926 / 1024, 178926 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certSecondaryTroughBandStart : Nat := 82926

def certSecondaryTroughBandEnd : Nat := 178926

def certSecondaryTroughBandInitialSteps : List Nat := [
  32, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128, 128, 64,
  64, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256,
  256, 128, 128, 64, 64, 64, 64, 64, 128, 128, 128, 256, 256, 512, 512, 256
]

def certSecondaryTroughBandLowerMidSteps : List Nat := [
  256, 256, 128, 128, 128, 128, 128, 128, 256, 256, 256, 512, 512, 256, 256, 128,
  128, 128, 128, 128, 128, 128, 256, 256, 256, 512, 512, 256, 256, 128, 128, 128,
  128, 128, 128, 128, 256, 256, 256, 512, 512, 256, 256, 128, 128, 128, 128, 128
]

def certSecondaryTroughBandCentralSteps : List Nat := [
  128, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128, 256,
  256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512,
  512
]

def certSecondaryTroughBandUpperMidSteps : List Nat := [
  256, 256, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256,
  256, 256, 128, 128, 64, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512
]

def certSecondaryTroughBandFinalSteps : List Nat := [
  512, 256, 256, 256, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 64,
  64, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 64, 64, 64, 32, 32,
  32, 32, 32, 32, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128,
  128
]

def certSecondaryTroughBandSteps : List Nat :=
  certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps ++ certSecondaryTroughBandFinalSteps

private theorem certSecondaryTroughBand_initial_valid :
    checkBandChain8D cert8DGlobal 82926 100270 certSecondaryTroughBandInitialSteps = true := by
  decide +kernel

private theorem certSecondaryTroughBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 100270 121518 certSecondaryTroughBandLowerMidSteps = true := by
  decide +kernel

private theorem certSecondaryTroughBand_central_valid :
    checkBandChain8D cert8DGlobal 121518 144558 certSecondaryTroughBandCentralSteps = true := by
  decide +kernel

private theorem certSecondaryTroughBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 144558 162990 certSecondaryTroughBandUpperMidSteps = true := by
  decide +kernel

private theorem certSecondaryTroughBand_final_valid :
    checkBandChain8D cert8DGlobal 162990 178926 certSecondaryTroughBandFinalSteps = true := by
  decide +kernel

theorem certSecondaryTroughBand_valid :
    checkBandChain8D cert8DGlobal certSecondaryTroughBandStart certSecondaryTroughBandEnd certSecondaryTroughBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 82926 162990 178926
    (certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps ++ certSecondaryTroughBandUpperMidSteps) certSecondaryTroughBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 82926 144558 162990
      (certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerMidSteps ++ certSecondaryTroughBandCentralSteps) certSecondaryTroughBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 82926 121518 144558
        (certSecondaryTroughBandInitialSteps ++ certSecondaryTroughBandLowerMidSteps) certSecondaryTroughBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 82926 100270 121518
          certSecondaryTroughBandInitialSteps certSecondaryTroughBandLowerMidSteps
          certSecondaryTroughBand_initial_valid certSecondaryTroughBand_lowermid_valid)
        certSecondaryTroughBand_central_valid)
      certSecondaryTroughBand_uppermid_valid)
    certSecondaryTroughBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
