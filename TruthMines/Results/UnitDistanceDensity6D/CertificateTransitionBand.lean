module

public import TruthMines.Results.UnitDistanceDensity6D.CertificateData

/-!
# Six-Dimensional Dual Certificate Verification: `CertificateTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the intermediate decay transition regime
`[484912 / 1024, 654064 / 1024]` (`732` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

def certTransitionBandStart : Nat := 484912

def certTransitionBandEnd : Nat := 654064


def certTransitionBandInitialSteps : List Nat := [
  128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32,
  32, 64, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64,
  64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64,
  64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64,
  128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64,
  64, 32, 32, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 32,
  32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 128, 256, 256,
  256, 256
]

def certTransitionBandLowerMidSteps : List Nat := [
  256, 256, 128, 128, 128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32,
  32, 64, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 128, 64, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 64, 64, 64,
  64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64,
  64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 64, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64,
  32, 32, 32, 32, 32, 32, 64, 64, 64, 64, 128, 128, 128, 256, 256, 256,
  256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 32, 32, 32, 32,
  32, 32, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  128, 128
]

def certTransitionBandCentralSteps : List Nat := [
  128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 64,
  128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64,
  64, 64, 32, 32, 32, 32, 32, 32, 64, 64, 64, 64, 128, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 32, 32, 32,
  32, 32, 32, 32, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 128, 128, 128, 64, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32,
  64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 64, 64, 64, 64, 128,
  128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64,
  64, 32, 32
]

def certTransitionBandUpperMidSteps : List Nat := [
  32, 32, 32, 32, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 64,
  64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  64, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 64, 64, 64, 64, 128,
  128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64,
  64, 32, 32, 32, 32, 32, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256,
  256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 64, 64, 32, 32, 32,
  32, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128,
  128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 64, 64, 64, 64, 64,
  128, 128
]

def certTransitionBandFinalSteps : List Nat := [
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64,
  32, 32, 32, 32, 32, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256,
  256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 64,
  64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128,
  128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64,
  64, 64, 64
]

def certTransitionBandSteps : List Nat :=
  certTransitionBandInitialSteps ++ certTransitionBandLowerMidSteps ++ certTransitionBandCentralSteps ++ certTransitionBandUpperMidSteps ++ certTransitionBandFinalSteps


private theorem certTransitionBand_initial_valid :
    checkBandChain6D cert6DGlobal 484912 516016 certTransitionBandInitialSteps = true := by
  decide +kernel

private theorem certTransitionBand_lowermid_valid :
    checkBandChain6D cert6DGlobal 516016 549744 certTransitionBandLowerMidSteps = true := by
  decide +kernel

private theorem certTransitionBand_central_valid :
    checkBandChain6D cert6DGlobal 549744 582960 certTransitionBandCentralSteps = true := by
  decide +kernel

private theorem certTransitionBand_uppermid_valid :
    checkBandChain6D cert6DGlobal 582960 616496 certTransitionBandUpperMidSteps = true := by
  decide +kernel

private theorem certTransitionBand_final_valid :
    checkBandChain6D cert6DGlobal 616496 654064 certTransitionBandFinalSteps = true := by
  decide +kernel

theorem certTransitionBand_valid :
    checkBandChain6D cert6DGlobal certTransitionBandStart certTransitionBandEnd certTransitionBandSteps = true :=
  checkBandChain6D_append cert6DGlobal 484912 616496 654064
    (certTransitionBandInitialSteps ++ certTransitionBandLowerMidSteps ++ certTransitionBandCentralSteps ++ certTransitionBandUpperMidSteps) certTransitionBandFinalSteps
    (checkBandChain6D_append cert6DGlobal 484912 582960 616496
    (certTransitionBandInitialSteps ++ certTransitionBandLowerMidSteps ++ certTransitionBandCentralSteps) certTransitionBandUpperMidSteps
    (checkBandChain6D_append cert6DGlobal 484912 549744 582960
    (certTransitionBandInitialSteps ++ certTransitionBandLowerMidSteps) certTransitionBandCentralSteps
    (checkBandChain6D_append cert6DGlobal 484912 516016 549744
    (certTransitionBandInitialSteps) certTransitionBandLowerMidSteps
    (certTransitionBand_initial_valid)
    certTransitionBand_lowermid_valid)
    certTransitionBand_central_valid)
    certTransitionBand_uppermid_valid)
    certTransitionBand_final_valid

end TruthMines.UnitDistanceDensity6D
