module

public import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaChecker

/-!
# Zero-Mathlib Pure-Kernel 24D Bessel Lower-Bound Certificate: Band 4 (`[2980176 / 65536, 3932160 / 65536]`)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

def steps24DBand4 : List Nat :=
  [9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900,
   9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900,
   9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900,
   9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 792]

theorem steps24DBand4_valid :
    check24DBand 2980176 3932160 steps24DBand4 = true := by
  decide +kernel

end TruthMines.Results.EuclideanRamseySimplices

end
