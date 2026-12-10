import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateNearAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the near asymptotic decay band
`[866414 / 1024, 1027438 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certNearAsymptoticBandStart : Nat := 866414

def certNearAsymptoticBandEnd : Nat := 1027438

def certNearAsymptoticBandSteps : List Nat := [
  256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 256, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 256, 256, 512, 512,
  512, 256, 256, 256, 128, 128, 128, 128, 256, 512, 512, 512, 512, 256, 128, 128,
  128, 128, 128, 256, 512, 512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 256,
  512, 512, 512, 256, 256, 256, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256,
  256, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 256,
  256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 256, 256, 512, 512, 512, 256,
  256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512,
  512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256,
  512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256,
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256,
  256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512,
  256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512,
  512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512,
  512, 512
]

theorem certNearAsymptoticBand_valid :
    checkBandChain8D cert8DGlobal certNearAsymptoticBandStart certNearAsymptoticBandEnd certNearAsymptoticBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
