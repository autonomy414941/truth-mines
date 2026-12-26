module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateUpperResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the upper multi-cut resonance band
`[395374 / 1024, 565614 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certUpperResonanceBandStart : Nat := 395374

def certUpperResonanceBandEnd : Nat := 565614

def certUpperResonanceBandInitialSteps : List Nat := [
  512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128,
  128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128,
  256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256
]

def certUpperResonanceBandLowerMidSteps : List Nat := [
  256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256,
  512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256
]

def certUpperResonanceBandCentralSteps : List Nat := [
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256,
  256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512,
  256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512,
  512
]

def certUpperResonanceBandUpperMidSteps : List Nat := [
  256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512, 512,
  512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512
]

def certUpperResonanceBandFinalSteps : List Nat := [
  512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256,
  512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256,
  256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256,
  256
]

def certUpperResonanceBandSteps : List Nat :=
  certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps ++ certUpperResonanceBandFinalSteps

private theorem certUpperResonanceBand_initial_valid :
    checkBandChain8D cert8DGlobal 395374 422766 certUpperResonanceBandInitialSteps = true := by
  decide +kernel

private theorem certUpperResonanceBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 422766 456046 certUpperResonanceBandLowerMidSteps = true := by
  decide +kernel

private theorem certUpperResonanceBand_central_valid :
    checkBandChain8D cert8DGlobal 456046 493422 certUpperResonanceBandCentralSteps = true := by
  decide +kernel

private theorem certUpperResonanceBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 493422 528750 certUpperResonanceBandUpperMidSteps = true := by
  decide +kernel

private theorem certUpperResonanceBand_final_valid :
    checkBandChain8D cert8DGlobal 528750 565614 certUpperResonanceBandFinalSteps = true := by
  decide +kernel

theorem certUpperResonanceBand_valid :
    checkBandChain8D cert8DGlobal certUpperResonanceBandStart certUpperResonanceBandEnd certUpperResonanceBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 395374 528750 565614
    (certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps ++ certUpperResonanceBandUpperMidSteps) certUpperResonanceBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 395374 493422 528750
      (certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerMidSteps ++ certUpperResonanceBandCentralSteps) certUpperResonanceBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 395374 456046 493422
        (certUpperResonanceBandInitialSteps ++ certUpperResonanceBandLowerMidSteps) certUpperResonanceBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 395374 422766 456046
          certUpperResonanceBandInitialSteps certUpperResonanceBandLowerMidSteps
          certUpperResonanceBand_initial_valid certUpperResonanceBand_lowermid_valid)
        certUpperResonanceBand_central_valid)
      certUpperResonanceBand_uppermid_valid)
    certUpperResonanceBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
