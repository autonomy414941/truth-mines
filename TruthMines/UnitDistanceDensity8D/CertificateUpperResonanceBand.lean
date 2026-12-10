import TruthMines.UnitDistanceDensity8D.CertificateData

/-!
# Eight-Dimensional Dual Certificate Verification: `CertificateUpperResonanceBand`

Pure-kernel fixed-point midpoint Taylor verification (`decide +kernel`) covering the upper multi-cut resonance band
`[395374 / 1024, 565614 / 1024]` (`242` intervals).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

def certUpperResonanceBandStart : Nat := 395374

def certUpperResonanceBandEnd : Nat := 565614

def certUpperResonanceBandSteps : List Nat := [
  512, 256, 256, 128, 128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128,
  128, 128, 128, 128, 256, 256, 512, 512, 512, 256, 256, 128, 128, 128, 128, 128,
  256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256,
  256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256, 256, 256,
  512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 256, 256, 256, 256,
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256,
  256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512,
  256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512,
  512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512, 512,
  512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 512,
  512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256, 256,
  512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256, 256,
  256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256, 256,
  256, 256, 512, 512, 512, 512, 256, 256, 256, 256, 256, 512, 512, 512, 512, 256,
  256, 256
]

theorem certUpperResonanceBand_valid :
    checkBandChain8D cert8DGlobal certUpperResonanceBandStart certUpperResonanceBandEnd certUpperResonanceBandSteps = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity8D
