import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateLowerTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the lower WKB asymptotic transition band
`[565614 / 1024, 734830 / 1024]` (`241` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certLowerTransitionBandStart : Nat := 565614

def certLowerTransitionBandEnd : Nat := 734830

def certLowerTransitionBandSteps : List Nat := [
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256,
  256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256,
  256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512,
  256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512,
  512, 512, 512, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256,
  512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256,
  256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256,
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256,
  256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256, 512, 512, 512,
  512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256, 512,
  512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 128, 256,
  256, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 128, 256, 256, 512, 512,
  512, 256, 256, 256, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128,
  128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128, 128, 256,
  512
]

theorem certLowerTransitionBand_valid :
    checkBandChain8D cert8DGlobal certLowerTransitionBandStart certLowerTransitionBandEnd certLowerTransitionBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
