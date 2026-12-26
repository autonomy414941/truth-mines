module

public import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaChecker

/-!
# Zero-Mathlib Pure-Kernel 24D Bessel Lower-Bound Certificate: Band 3 (`[2009984 / 65536, 2980176 / 65536]`)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

def steps24DBand3 : List Nat :=
  [9897, 9897, 9897, 9897, 9897, 9897, 9898, 9899, 9899, 9900, 9901, 9901,
   9901, 9902, 9902, 9901, 9901, 9901, 9901, 9901, 9900, 9900, 9900, 9900,
   9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9901, 9901, 9901,
   9901, 9901, 9901, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900, 9900]

theorem steps24DBand3_valid :
    check24DBand 2009984 2980176 steps24DBand3 = true := by
  decide +kernel

end TruthMines.Results.EuclideanRamseySimplices

end
