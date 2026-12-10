import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateFarAsymptoticBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the far asymptotic tail-join band
`[1027438 / 1024, 1254400 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certFarAsymptoticBandStart : Nat := 1027438

def certFarAsymptoticBandEnd : Nat := 1254400

def certFarAsymptoticBandSteps : List Nat := [
  256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512,
  512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 512, 256, 256, 256, 512, 1024, 512, 256, 256, 256, 256, 512, 512, 512,
  512, 512, 256, 256, 256, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512, 512,
  256, 256, 256, 512, 512, 512, 512, 512, 512, 512, 512, 1024, 512, 256, 512, 512,
  512, 512, 512, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512,
  512, 1024, 512, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512,
  512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 512, 1024, 512, 512, 512,
  512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512,
  512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 512, 1024, 512, 512, 512, 64,
  8, 1
]

theorem certFarAsymptoticBand_valid :
    checkBandChain8D cert8DGlobal certFarAsymptoticBandStart certFarAsymptoticBandEnd certFarAsymptoticBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
