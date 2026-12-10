import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateSecondaryTroughBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the secondary Bessel trough
`[82926 / 1024, 178926 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certSecondaryTroughBandStart : Nat := 82926

def certSecondaryTroughBandEnd : Nat := 178926

def certSecondaryTroughBandSteps : List Nat := [
  32, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256, 128, 128, 128, 64,
  64, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 256, 512, 256, 256, 256,
  256, 128, 128, 64, 64, 64, 64, 64, 128, 128, 128, 256, 256, 512, 512, 256,
  256, 256, 128, 128, 128, 128, 128, 128, 256, 256, 256, 512, 512, 256, 256, 128,
  128, 128, 128, 128, 128, 128, 256, 256, 256, 512, 512, 256, 256, 128, 128, 128,
  128, 128, 128, 128, 256, 256, 256, 512, 512, 256, 256, 128, 128, 128, 128, 128,
  128, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128, 256,
  256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512,
  512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 256,
  256, 256, 128, 128, 128, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512,
  256, 256, 256, 128, 128, 64, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256,
  512, 512, 256, 256, 256, 128, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32,
  64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 64, 64, 64, 32,
  32, 32, 32, 32, 32, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 256,
  128, 128
]

theorem certSecondaryTroughBand_valid :
    checkBandChain8D cert8DGlobal certSecondaryTroughBandStart certSecondaryTroughBandEnd certSecondaryTroughBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
