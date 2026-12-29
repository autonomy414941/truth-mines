module

public import TruthMines.Results.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the far asymptotic tail-join band
`[1027438 / 1024, 1254400 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

def certFarAsymptoticBandStart : Nat := 1027438

def certFarAsymptoticBandEnd : Nat := 1254400

def certFarAsymptoticBandInitialSteps : List Nat := [
  256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512,
  512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512
]

def certFarAsymptoticBandLowerMidSteps : List Nat := [
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512
]

def certFarAsymptoticBandCentralSteps : List Nat := [
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 512, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512, 512,
  512, 512, 256, 256, 256, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512,
  256
]

def certFarAsymptoticBandUpperMidSteps : List Nat := [
  256, 256, 512, 512, 512, 512, 512, 512, 512, 512, 1024, 512, 256, 512, 512, 512,
  512, 512, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512,
  1024, 512, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512
]

def certFarAsymptoticBandFinalSteps : List Nat := [
  1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 512, 1024, 512, 512, 512, 512,
  1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 512,
  1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 64, 8,
  1
]

def certFarAsymptoticBandSteps : List Nat :=
  certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandFinalSteps

private theorem certFarAsymptoticBand_initial_valid :
    checkBandChain8D cert8DGlobal 1027438 1063790 certFarAsymptoticBandInitialSteps = true := by
  decide +kernel

private theorem certFarAsymptoticBand_lowermid_valid :
    checkBandChain8D cert8DGlobal 1063790 1102190 certFarAsymptoticBandLowerMidSteps = true := by
  decide +kernel

private theorem certFarAsymptoticBand_central_valid :
    checkBandChain8D cert8DGlobal 1102190 1144174 certFarAsymptoticBandCentralSteps = true := by
  decide +kernel

private theorem certFarAsymptoticBand_uppermid_valid :
    checkBandChain8D cert8DGlobal 1144174 1197934 certFarAsymptoticBandUpperMidSteps = true := by
  decide +kernel

private theorem certFarAsymptoticBand_final_valid :
    checkBandChain8D cert8DGlobal 1197934 1254400 certFarAsymptoticBandFinalSteps = true := by
  decide +kernel

theorem certFarAsymptoticBand_valid :
    checkBandChain8D cert8DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true :=
  checkBandChain8D_append cert8DGlobal 1027438 1197934 1254400
    (certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps) certFarAsymptoticBandFinalSteps
    (checkBandChain8D_append cert8DGlobal 1027438 1144174 1197934
      (certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps) certFarAsymptoticBandUpperMidSteps
      (checkBandChain8D_append cert8DGlobal 1027438 1102190 1144174
        (certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerMidSteps) certFarAsymptoticBandCentralSteps
        (checkBandChain8D_append cert8DGlobal 1027438 1063790 1102190
          certFarAsymptoticBandInitialSteps certFarAsymptoticBandLowerMidSteps
          certFarAsymptoticBand_initial_valid certFarAsymptoticBand_lowermid_valid)
        certFarAsymptoticBand_central_valid)
      certFarAsymptoticBand_uppermid_valid)
    certFarAsymptoticBand_final_valid

end TruthMines.Results.UnitDistanceDensity8D
