module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the near asymptotic decay band
`[866414 / 1024, 1027438 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certNearAsymptoticBandStart : Nat := 866414

def certNearAsymptoticBandEnd : Nat := 1027438

def certNearAsymptoticBandInitialSteps : List Nat := [
  256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 256, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 256, 256, 512, 512,
  512, 256, 256, 256, 128, 128, 128, 128, 256, 512, 512, 512, 512, 256, 128, 128
]

def certNearAsymptoticBandLowerMidSteps : List Nat := [
  128, 128, 128, 256, 512, 512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 256,
  512, 512, 512, 256, 256, 256, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256,
  256, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 256
]

def certNearAsymptoticBandCentralSteps : List Nat := [
  256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 256, 256, 512, 512, 512, 256,
  256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512,
  512
]

def certNearAsymptoticBandUpperMidSteps : List Nat := [
  512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512,
  512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256,
  256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256
]

def certNearAsymptoticBandFinalSteps : List Nat := [
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256,
  256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512,
  256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512,
  512
]

def certNearAsymptoticBandSteps : List Nat :=
  certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandFinalSteps

private theorem certNearAsymptoticBand_initial_valid :
    checkBandChain8D cert8DGlobal 866414 893294 certNearAsymptoticBandInitialSteps = true := by
  decide +kernel

private theorem certNearAsymptoticBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 893294 920174 certNearAsymptoticBandLowerMidSteps = true := by
  decide +kernel

private theorem certNearAsymptoticBand_central_valid :
    checkBandChain8D cert8DGlobal 920174 954734 certNearAsymptoticBandCentralSteps = true := by
  decide +kernel

private theorem certNearAsymptoticBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 954734 990062 certNearAsymptoticBandUpperMidSteps = true := by
  decide +kernel

private theorem certNearAsymptoticBand_final_valid :
    checkBandChain8D cert8DGlobal 990062 1027438 certNearAsymptoticBandFinalSteps = true := by
  decide +kernel

theorem certNearAsymptoticBand_valid :
    checkBandChain8D cert8DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 866414 990062 1027438
    (certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps) certNearAsymptoticBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 866414 954734 990062
      (certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps) certNearAsymptoticBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 866414 920174 954734
        (certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerMidSteps) certNearAsymptoticBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 866414 893294 920174
          certNearAsymptoticBandInitialSteps certNearAsymptoticBandLowerMidSteps
          certNearAsymptoticBand_initial_valid certNearAsymptoticBand_lowermid_valid)
        certNearAsymptoticBand_central_valid)
      certNearAsymptoticBand_uppermid_valid)
    certNearAsymptoticBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
