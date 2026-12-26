module

public import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaChecker

/-!
# Zero-Mathlib Pure-Kernel Certificates for `d = 8` and 24D Header Envelopes
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

def steps8D : List Nat :=
  [143061, 51377, 25717, 13412, 7079, 3764, 2020, 1111, 665, 546, 546, 779,
   1353, 2476, 4589, 8497, 15560, 27509, 43384, 48709, 42813, 13785]

theorem steps8D_fast_valid :
    checkOmegaMinPrefixFast 8 14 20 29485 1000000 steps8D = true := by
  decide +kernel

theorem ev24D_eq : ev24D = omEvenDensFast 24 0 52 := by decide +kernel
theorem od24D_eq : od24D = omOddDensFast 24 0 52 := by decide +kernel
theorem ev26D_eq : ev26D = omEvenDensFast 26 0 52 := by decide +kernel
theorem od26D_eq : od26D = omOddDensFast 26 0 52 := by decide +kernel

theorem env24D_valid : checkSeriesEnvWith 24 60 52 ev24D od24D = true := by
  decide +kernel

theorem env26D_valid : checkSeriesEnvWith 26 60 52 ev26D od26D = true := by
  decide +kernel

end TruthMines.Results.EuclideanRamseySimplices

end
