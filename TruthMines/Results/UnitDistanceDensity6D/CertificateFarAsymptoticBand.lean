module

public import TruthMines.Results.UnitDistanceDensity6D.CertificateData

/-!
# Six-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the far-asymptotic pre-tail regime
`[846192 / 1024, 1048576 / 1024]` (`733` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

def certFarAsymptoticBandStart : Nat := 846192

def certFarAsymptoticBandEnd : Nat := 1048576


def certFarAsymptoticBandInitialSteps : List Nat := [
  64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256,
  256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128,
  64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 128
]

def certFarAsymptoticBandLowerMidSteps : List Nat := [
  64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128, 256,
  256, 256, 256, 256, 128, 128, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64,
  64, 64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 128, 128, 64, 64, 64, 64, 64,
  64, 64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 128, 64
]

def certFarAsymptoticBandCentralSteps : List Nat := [
  64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 128, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 128,
  128, 128, 128, 128, 256, 256, 256, 256, 256, 128, 128, 128, 128, 128, 128, 64,
  64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256,
  256, 128, 128, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 128,
  128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64,
  64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128,
  128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 128, 64, 64, 64,
  64, 64
]

def certFarAsymptoticBandUpperMidSteps : List Nat := [
  64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128, 256, 256,
  256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 64, 64,
  128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 128,
  64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 128, 64, 64, 64, 64,
  64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128, 256, 256, 256,
  256, 256, 256
]

def certFarAsymptoticBandFinalSteps : List Nat := [
  128, 128, 128, 128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 128, 64, 64, 64, 64,
  64, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128,
  128, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 128, 128, 128, 128, 128, 128, 64, 64, 64, 64, 128, 128, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 128, 128, 64, 64, 64,
  64, 128, 128, 128, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 128, 64, 64, 64, 64, 128, 128, 128, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 128, 128, 128, 128, 128, 64, 64, 64, 64, 128, 128, 128, 128, 128,
  128, 256, 8
]

def certFarAsymptoticBandSteps : List Nat :=
  certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps ++ certFarAsymptoticBandFinalSteps


private theorem certFarAsymptoticBand_initial_valid :
    checkBandChain6D cert6DGlobal 846192 884720 certFarAsymptoticBandInitialSteps = true := by
  decide +kernel

private theorem certFarAsymptoticBand_lowermid_valid :
    checkBandChain6D cert6DGlobal 884720 923632 certFarAsymptoticBandLowerMidSteps = true := by
  decide +kernel

private theorem certFarAsymptoticBand_central_valid :
    checkBandChain6D cert6DGlobal 923632 962928 certFarAsymptoticBandCentralSteps = true := by
  decide +kernel

private theorem certFarAsymptoticBand_uppermid_valid :
    checkBandChain6D cert6DGlobal 962928 1005936 certFarAsymptoticBandUpperMidSteps = true := by
  decide +kernel

private theorem certFarAsymptoticBand_final_valid :
    checkBandChain6D cert6DGlobal 1005936 1048576 certFarAsymptoticBandFinalSteps = true := by
  decide +kernel

theorem certFarAsymptoticBand_valid :
    checkBandChain6D cert6DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true :=
  checkBandChain6D_append cert6DGlobal 846192 1005936 1048576
    (certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps ++ certFarAsymptoticBandUpperMidSteps) certFarAsymptoticBandFinalSteps
    (checkBandChain6D_append cert6DGlobal 846192 962928 1005936
    (certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerMidSteps ++ certFarAsymptoticBandCentralSteps) certFarAsymptoticBandUpperMidSteps
    (checkBandChain6D_append cert6DGlobal 846192 923632 962928
    (certFarAsymptoticBandInitialSteps ++ certFarAsymptoticBandLowerMidSteps) certFarAsymptoticBandCentralSteps
    (checkBandChain6D_append cert6DGlobal 846192 884720 923632
    (certFarAsymptoticBandInitialSteps) certFarAsymptoticBandLowerMidSteps
    (certFarAsymptoticBand_initial_valid)
    certFarAsymptoticBand_lowermid_valid)
    certFarAsymptoticBand_central_valid)
    certFarAsymptoticBand_uppermid_valid)
    certFarAsymptoticBand_final_valid

end TruthMines.UnitDistanceDensity6D
