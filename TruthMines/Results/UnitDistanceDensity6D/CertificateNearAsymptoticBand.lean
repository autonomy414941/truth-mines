module

public import TruthMines.Results.UnitDistanceDensity6D.CertificateData

/-!
# Six-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the near-asymptotic oscillatory regime
`[654064 / 1024, 846192 / 1024]` (`733` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

def certNearAsymptoticBandStart : Nat := 654064

def certNearAsymptoticBandEnd : Nat := 846192


def certNearAsymptoticBandInitialSteps : List Nat := [
  64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128,
  128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
  64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64,
  64, 64
]

def certNearAsymptoticBandLowerMidSteps : List Nat := [
  64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64,
  64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64,
  64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256,
  256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 64, 64
]

def certNearAsymptoticBandCentralSteps : List Nat := [
  64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256,
  256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128,
  128, 128
]

def certNearAsymptoticBandUpperMidSteps : List Nat := [
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128,
  128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  128, 128, 128
]

def certNearAsymptoticBandFinalSteps : List Nat := [
  64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128,
  128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128,
  128, 128, 128
]

def certNearAsymptoticBandSteps : List Nat :=
  certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps ++ certNearAsymptoticBandFinalSteps


private theorem certNearAsymptoticBand_initial_valid :
    checkBandChain6D cert6DGlobal 654064 692080 certNearAsymptoticBandInitialSteps = true := by
  decide +kernel

private theorem certNearAsymptoticBand_lowermid_valid :
    checkBandChain6D cert6DGlobal 692080 730480 certNearAsymptoticBandLowerMidSteps = true := by
  decide +kernel

private theorem certNearAsymptoticBand_central_valid :
    checkBandChain6D cert6DGlobal 730480 768752 certNearAsymptoticBandCentralSteps = true := by
  decide +kernel

private theorem certNearAsymptoticBand_uppermid_valid :
    checkBandChain6D cert6DGlobal 768752 807408 certNearAsymptoticBandUpperMidSteps = true := by
  decide +kernel

private theorem certNearAsymptoticBand_final_valid :
    checkBandChain6D cert6DGlobal 807408 846192 certNearAsymptoticBandFinalSteps = true := by
  decide +kernel

theorem certNearAsymptoticBand_valid :
    checkBandChain6D cert6DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true :=
  checkBandChain6D_append cert6DGlobal 654064 807408 846192
    (certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps ++ certNearAsymptoticBandUpperMidSteps) certNearAsymptoticBandFinalSteps
    (checkBandChain6D_append cert6DGlobal 654064 768752 807408
    (certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerMidSteps ++ certNearAsymptoticBandCentralSteps) certNearAsymptoticBandUpperMidSteps
    (checkBandChain6D_append cert6DGlobal 654064 730480 768752
    (certNearAsymptoticBandInitialSteps ++ certNearAsymptoticBandLowerMidSteps) certNearAsymptoticBandCentralSteps
    (checkBandChain6D_append cert6DGlobal 654064 692080 730480
    (certNearAsymptoticBandInitialSteps) certNearAsymptoticBandLowerMidSteps
    (certNearAsymptoticBand_initial_valid)
    certNearAsymptoticBand_lowermid_valid)
    certNearAsymptoticBand_central_valid)
    certNearAsymptoticBand_uppermid_valid)
    certNearAsymptoticBand_final_valid

end TruthMines.UnitDistanceDensity6D
