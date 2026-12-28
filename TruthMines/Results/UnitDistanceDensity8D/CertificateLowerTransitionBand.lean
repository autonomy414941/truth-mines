module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateLowerTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the lower WKB asymptotic transition band
`[565614 / 1024, 734830 / 1024]` (`241` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certLowerTransitionBandStart : Nat := 565614

def certLowerTransitionBandEnd : Nat := 734830

def certLowerTransitionBandInitialSteps : List Nat := [
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256,
  256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256,
  256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512
]

def certLowerTransitionBandLowerMidSteps : List Nat := [
  256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512,
  512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256
]

def certLowerTransitionBandCentralSteps : List Nat := [
  512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256,
  256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256,
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256
]

def certLowerTransitionBandUpperMidSteps : List Nat := [
  256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256, 512, 512, 512,
  512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256, 512,
  512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 128, 256
]

def certLowerTransitionBandFinalSteps : List Nat := [
  256, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 128, 256, 256, 512, 512,
  512, 256, 256, 256, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128,
  128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 128, 256,
  512
]

def certLowerTransitionBandSteps : List Nat :=
  certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps ++ certLowerTransitionBandFinalSteps

private theorem certLowerTransitionBand_initial_valid :
    checkBandChain8D cert8DGlobal 565614 602478 certLowerTransitionBandInitialSteps = true := by
  decide +kernel

private theorem certLowerTransitionBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 602478 637294 certLowerTransitionBandLowerMidSteps = true := by
  decide +kernel

private theorem certLowerTransitionBand_central_valid :
    checkBandChain8D cert8DGlobal 637294 674158 certLowerTransitionBandCentralSteps = true := by
  decide +kernel

private theorem certLowerTransitionBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 674158 707182 certLowerTransitionBandUpperMidSteps = true := by
  decide +kernel

private theorem certLowerTransitionBand_final_valid :
    checkBandChain8D cert8DGlobal 707182 734830 certLowerTransitionBandFinalSteps = true := by
  decide +kernel

theorem certLowerTransitionBand_valid :
    checkBandChain8D cert8DGlobal certLowerTransitionBandStart certLowerTransitionBandEnd certLowerTransitionBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 565614 707182 734830
    (certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps ++ certLowerTransitionBandUpperMidSteps) certLowerTransitionBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 565614 674158 707182
      (certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerMidSteps ++ certLowerTransitionBandCentralSteps) certLowerTransitionBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 565614 637294 674158
        (certLowerTransitionBandInitialSteps ++ certLowerTransitionBandLowerMidSteps) certLowerTransitionBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 565614 602478 637294
          certLowerTransitionBandInitialSteps certLowerTransitionBandLowerMidSteps
          certLowerTransitionBand_initial_valid certLowerTransitionBand_lowermid_valid)
        certLowerTransitionBand_central_valid)
      certLowerTransitionBand_uppermid_valid)
    certLowerTransitionBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
