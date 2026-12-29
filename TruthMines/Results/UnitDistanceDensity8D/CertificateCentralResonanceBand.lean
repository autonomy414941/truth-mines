module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateCentralResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the central multi-cut resonance band
`[288494 / 1024, 395374 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certCentralResonanceBandStart : Nat := 288494

def certCentralResonanceBandEnd : Nat := 395374

def certCentralResonanceBandInitialSteps : List Nat := [
  128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 128, 128, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256,
  512, 512, 512, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512
]

def certCentralResonanceBandLowerMidSteps : List Nat := [
  256, 128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 128, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 128, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256
]

def certCentralResonanceBandCentralSteps : List Nat := [
  128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 64, 64, 64, 64, 64, 64, 64, 128, 128, 256, 512, 512, 512, 256,
  256, 128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512,
  256
]

def certCentralResonanceBandUpperMidSteps : List Nat := [
  128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256, 128
]

def certCentralResonanceBandFinalSteps : List Nat := [
  128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256, 128, 128,
  128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512,
  512
]

def certCentralResonanceBandSteps : List Nat :=
  certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps ++ certCentralResonanceBandFinalSteps

private theorem certCentralResonanceBand_initial_valid :
    checkBandChain8D cert8DGlobal 288494 312814 certCentralResonanceBandInitialSteps = true := by
  decide +kernel

private theorem certCentralResonanceBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 312814 332782 certCentralResonanceBandLowerMidSteps = true := by
  decide +kernel

private theorem certCentralResonanceBand_central_valid :
    checkBandChain8D cert8DGlobal 332782 352110 certCentralResonanceBandCentralSteps = true := by
  decide +kernel

private theorem certCentralResonanceBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 352110 371566 certCentralResonanceBandUpperMidSteps = true := by
  decide +kernel

private theorem certCentralResonanceBand_final_valid :
    checkBandChain8D cert8DGlobal 371566 395374 certCentralResonanceBandFinalSteps = true := by
  decide +kernel

theorem certCentralResonanceBand_valid :
    checkBandChain8D cert8DGlobal certCentralResonanceBandStart certCentralResonanceBandEnd certCentralResonanceBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 288494 371566 395374
    (certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps ++ certCentralResonanceBandUpperMidSteps) certCentralResonanceBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 288494 352110 371566
      (certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerMidSteps ++ certCentralResonanceBandCentralSteps) certCentralResonanceBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 288494 332782 352110
        (certCentralResonanceBandInitialSteps ++ certCentralResonanceBandLowerMidSteps) certCentralResonanceBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 288494 312814 332782
          certCentralResonanceBandInitialSteps certCentralResonanceBandLowerMidSteps
          certCentralResonanceBand_initial_valid certCentralResonanceBand_lowermid_valid)
        certCentralResonanceBand_central_valid)
      certCentralResonanceBand_uppermid_valid)
    certCentralResonanceBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
