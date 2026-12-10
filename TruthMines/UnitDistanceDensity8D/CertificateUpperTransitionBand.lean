import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateUpperTransitionBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the upper WKB asymptotic transition band
`[734830 / 1024, 866414 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certUpperTransitionBandStart : Nat := 734830

def certUpperTransitionBandEnd : Nat := 866414

def certUpperTransitionBandSteps : List Nat := [
  512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256,
  128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512,
  512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256,
  128, 128, 128, 128, 128, 128, 256, 512, 512, 512, 256, 256, 256, 128, 128, 128,
  128, 128, 256, 512, 512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 256, 512,
  512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256,
  128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128,
  128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512,
  512, 512, 256, 256, 128, 128, 128, 128, 128, 128, 256, 512, 512, 512, 256, 256,
  256, 128, 128, 128, 128, 128, 256, 512, 512, 512, 512, 256, 128, 128, 128, 128,
  128, 256, 512, 512, 512, 512, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512,
  512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128,
  128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128,
  256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512,
  512, 256
]

theorem certUpperTransitionBand_valid :
    checkBandChain8D cert8DGlobal certUpperTransitionBandStart certUpperTransitionBandEnd certUpperTransitionBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
