import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateLowerResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the lower multi-cut interference band
`[178926 / 1024, 288494 / 1024]` (`241` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certLowerResonanceBandStart : Nat := 178926

def certLowerResonanceBandEnd : Nat := 288494

def certLowerResonanceBandSteps : List Nat := [
  64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128,
  128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256, 256,
  128, 128, 64, 64, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 256, 256,
  256, 128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256,
  128, 128, 128, 64, 64, 64, 64, 128, 128, 256, 256, 512, 512, 512, 256, 128,
  128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 128, 128, 128, 128,
  128, 128, 128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128,
  128, 128, 256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128,
  256, 256, 512, 512, 256, 256, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256,
  512, 512, 512, 256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512,
  256, 128, 128, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128,
  128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128,
  256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512,
  512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128,
  128
]

theorem certLowerResonanceBand_valid :
    checkBandChain8D cert8DGlobal certLowerResonanceBandStart certLowerResonanceBandEnd certLowerResonanceBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
