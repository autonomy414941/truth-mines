import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateOriginBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the near-origin primary Bessel dip
`[1024 / 1024, 27038 / 1024]` (`234` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certOriginBandStart : Nat := 1024

def certOriginBandEnd : Nat := 27038

def certOriginBandSteps : List Nat := [
  1024, 512, 256, 256, 256, 256, 128, 128, 64, 64, 64, 64, 32, 32, 32, 32,
  32, 16, 16, 16, 16, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 2,
  2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2,
  2, 2, 2, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 16, 16,
  16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32, 64, 64, 64, 64, 64,
  64, 64, 64, 64, 64, 64, 64, 64, 32, 32, 32, 32, 32, 32, 32, 32,
  32, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8,
  8, 8, 16, 16, 16, 16, 16, 16, 16, 32, 32, 32, 32, 32, 32, 32,
  64, 64, 64, 64, 64, 64, 64, 64, 128, 128, 128, 128, 128, 128, 128, 128,
  128, 128, 128, 64, 64, 64, 256, 128, 128, 128, 64, 32, 32, 16, 16, 8,
  8, 8, 8, 16, 16, 32, 64, 64, 128, 256, 512, 512, 512, 512, 256, 128,
  128, 128, 128, 128, 256, 512, 128, 32, 16, 4
]

theorem certOriginBand_valid :
    checkBandChain8D cert8DGlobal certOriginBandStart certOriginBandEnd certOriginBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
