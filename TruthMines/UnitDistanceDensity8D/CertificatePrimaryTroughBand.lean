import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificatePrimaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the primary Bessel trough and first resonance
`[27038 / 1024, 82926 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certPrimaryTroughBandStart : Nat := 27038

def certPrimaryTroughBandEnd : Nat := 82926

def certPrimaryTroughBandSteps : List Nat := [
  256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32,
  32, 32, 32, 32, 64, 64, 64, 128, 128, 128, 256, 256, 256, 256, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 32, 32, 32, 16, 16, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 16, 16, 16, 32, 32, 32, 64, 64, 128, 128, 128,
  256, 256, 256, 256, 256, 256, 256, 128, 128, 128, 64, 64, 64, 32, 32, 32,
  32, 16, 16, 16, 16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 256,
  256, 256, 256, 256, 256, 256, 256, 128, 128, 64, 64, 64, 32, 32, 32, 16,
  16, 16, 16, 16, 32, 32, 32, 64, 64, 64, 128, 128, 256, 256, 256, 256,
  256, 256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32, 32, 64,
  64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128, 128, 64, 64,
  64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128,
  128, 128, 64, 64, 64, 32, 32, 32, 32, 32, 64, 64, 64, 128, 128, 256,
  256, 256, 512, 256, 256, 256, 128, 128, 128, 64, 64, 32, 32, 32, 16, 16,
  16, 16, 16, 16, 16, 32, 32, 64, 64, 128, 128, 256, 256, 256, 512, 256,
  256, 256, 128, 128, 128, 64, 64, 32, 32, 32, 16, 16, 16, 16, 16, 16,
  16, 32
]

theorem certPrimaryTroughBand_valid :
    checkBandChain8D cert8DGlobal certPrimaryTroughBandStart certPrimaryTroughBandEnd certPrimaryTroughBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
