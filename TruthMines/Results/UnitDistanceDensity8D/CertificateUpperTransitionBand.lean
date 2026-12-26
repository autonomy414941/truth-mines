module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateUpperTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the upper WKB asymptotic transition band
`[734830 / 1024, 866414 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certUpperTransitionBandStart : Nat := 734830

def certUpperTransitionBandEnd : Nat := 866414

def certUpperTransitionBandInitialSteps : List Nat := [
  512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256,
  128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512
]

def certUpperTransitionBandLowerMidSteps : List Nat := [
  512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256,
  128, 128, 128, 128, 128, 128, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128,
  128, 128, 256, 512, 512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 256, 512
]

def certUpperTransitionBandCentralSteps : List Nat := [
  512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256,
  128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512,
  512
]

def certUpperTransitionBandUpperMidSteps : List Nat := [
  512, 256, 256, 128, 128, 128, 128, 128, 128, 256, 512, 512, 512, 256, 256, 256,
  128, 128, 128, 128, 128, 256, 512, 512, 512, 512, 256, 128, 128, 128, 128, 128,
  256, 512, 512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512
]

def certUpperTransitionBandFinalSteps : List Nat := [
  256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128,
  128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256,
  256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512,
  256
]

def certUpperTransitionBandSteps : List Nat :=
  certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps ++ certUpperTransitionBandFinalSteps

private theorem certUpperTransitionBand_initial_valid :
    checkBandChain8D cert8DGlobal 734830 760942 certUpperTransitionBandInitialSteps = true := by
  decide +kernel

private theorem certUpperTransitionBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 760942 786798 certUpperTransitionBandLowerMidSteps = true := by
  decide +kernel

private theorem certUpperTransitionBand_central_valid :
    checkBandChain8D cert8DGlobal 786798 813422 certUpperTransitionBandCentralSteps = true := by
  decide +kernel

private theorem certUpperTransitionBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 813422 840302 certUpperTransitionBandUpperMidSteps = true := by
  decide +kernel

private theorem certUpperTransitionBand_final_valid :
    checkBandChain8D cert8DGlobal 840302 866414 certUpperTransitionBandFinalSteps = true := by
  decide +kernel

theorem certUpperTransitionBand_valid :
    checkBandChain8D cert8DGlobal certUpperTransitionBandStart certUpperTransitionBandEnd certUpperTransitionBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 734830 840302 866414
    (certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps ++ certUpperTransitionBandUpperMidSteps) certUpperTransitionBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 734830 813422 840302
      (certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerMidSteps ++ certUpperTransitionBandCentralSteps) certUpperTransitionBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 734830 786798 813422
        (certUpperTransitionBandInitialSteps ++ certUpperTransitionBandLowerMidSteps) certUpperTransitionBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 734830 760942 786798
          certUpperTransitionBandInitialSteps certUpperTransitionBandLowerMidSteps
          certUpperTransitionBand_initial_valid certUpperTransitionBand_lowermid_valid)
        certUpperTransitionBand_central_valid)
      certUpperTransitionBand_uppermid_valid)
    certUpperTransitionBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
