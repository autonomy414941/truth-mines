module

public import TruthMines.Results.UnitDistanceDensity6D.CertificateData

/-!
# Six-Dimensional Dual Certificate Verification: `CertificateResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the secondary Bessel resonance regime
`[349520 / 1024, 484912 / 1024]` (`733` intervals).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

def certResonanceBandStart : Nat := 349520

def certResonanceBandEnd : Nat := 484912


def certResonanceBandInitialSteps : List Nat := [
  256, 128, 128, 128, 64, 64, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16,
  16, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256,
  256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32, 16, 16, 16, 16, 16,
  16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32,
  32, 16
]

def certResonanceBandLowerMidSteps : List Nat := [
  16, 16, 8, 8, 8, 8, 8, 16, 16, 16, 16, 32, 32, 32, 64, 64,
  64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64,
  64, 64, 32, 32, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 16,
  16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 16, 16, 16, 16, 16,
  8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 32, 32, 32, 64, 64, 64,
  128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64,
  32, 32, 32, 32, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 16, 16,
  16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256,
  256, 128, 128
]

def certResonanceBandCentralSteps : List Nat := [
  128, 128, 64, 64, 64, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256,
  256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 32, 32, 32, 32, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128,
  128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32,
  32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64,
  64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64,
  64, 64, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32,
  32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128, 128,
  128, 64
]

def certResonanceBandUpperMidSteps : List Nat := [
  64, 64, 64, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32,
  32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256, 128, 128,
  128, 128, 64, 64, 64, 64, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 16, 16, 16,
  16, 16, 16, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256,
  256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 16, 16,
  16, 16, 16, 16, 16, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32,
  16, 16, 16
]

def certResonanceBandFinalSteps : List Nat := [
  16, 16, 16, 16, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256,
  256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32,
  16, 16, 16, 16, 16, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32,
  32, 16, 16, 16, 16, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256,
  256, 256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32,
  32, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256,
  256, 256, 256, 256, 128, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32,
  32, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256,
  256, 256, 128
]

def certResonanceBandSteps : List Nat :=
  certResonanceBandInitialSteps ++ certResonanceBandLowerMidSteps ++ certResonanceBandCentralSteps ++ certResonanceBandUpperMidSteps ++ certResonanceBandFinalSteps


private theorem certResonanceBand_initial_valid :
    checkBandChain6D cert6DGlobal 349520 377072 certResonanceBandInitialSteps = true := by
  decide +kernel

private theorem certResonanceBand_lowermid_valid :
    checkBandChain6D cert6DGlobal 377072 401584 certResonanceBandLowerMidSteps = true := by
  decide +kernel

private theorem certResonanceBand_central_valid :
    checkBandChain6D cert6DGlobal 401584 427920 certResonanceBandCentralSteps = true := by
  decide +kernel

private theorem certResonanceBand_uppermid_valid :
    checkBandChain6D cert6DGlobal 427920 454352 certResonanceBandUpperMidSteps = true := by
  decide +kernel

private theorem certResonanceBand_final_valid :
    checkBandChain6D cert6DGlobal 454352 484912 certResonanceBandFinalSteps = true := by
  decide +kernel

theorem certResonanceBand_valid :
    checkBandChain6D cert6DGlobal certResonanceBandStart certResonanceBandEnd certResonanceBandSteps = true :=
  checkBandChain6D_append cert6DGlobal 349520 454352 484912
    (certResonanceBandInitialSteps ++ certResonanceBandLowerMidSteps ++ certResonanceBandCentralSteps ++ certResonanceBandUpperMidSteps) certResonanceBandFinalSteps
    (checkBandChain6D_append cert6DGlobal 349520 427920 454352
    (certResonanceBandInitialSteps ++ certResonanceBandLowerMidSteps ++ certResonanceBandCentralSteps) certResonanceBandUpperMidSteps
    (checkBandChain6D_append cert6DGlobal 349520 401584 427920
    (certResonanceBandInitialSteps ++ certResonanceBandLowerMidSteps) certResonanceBandCentralSteps
    (checkBandChain6D_append cert6DGlobal 349520 377072 401584
    (certResonanceBandInitialSteps) certResonanceBandLowerMidSteps
    (certResonanceBand_initial_valid)
    certResonanceBand_lowermid_valid)
    certResonanceBand_central_valid)
    certResonanceBand_uppermid_valid)
    certResonanceBand_final_valid

end TruthMines.UnitDistanceDensity6D
