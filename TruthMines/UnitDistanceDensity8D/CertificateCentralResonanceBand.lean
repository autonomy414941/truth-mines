import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateCentralResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the central multi-cut resonance band
`[288494 / 1024, 395374 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certCentralResonanceBandStart : Nat := 288494

def certCentralResonanceBandEnd : Nat := 395374

def certCentralResonanceBandSteps : List Nat := [
  128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 128, 128, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256,
  512, 512, 512, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512,
  256, 128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 128, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 128, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 64, 64, 64, 64, 64, 64, 64, 128, 128, 256, 512, 512, 512, 256,
  256, 128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512,
  256, 128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512,
  256, 128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512,
  256, 128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256, 128,
  128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128,
  128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256,
  512, 512
]

theorem certCentralResonanceBand_valid :
    checkBandChain8D cert8DGlobal certCentralResonanceBandStart certCentralResonanceBandEnd certCentralResonanceBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
