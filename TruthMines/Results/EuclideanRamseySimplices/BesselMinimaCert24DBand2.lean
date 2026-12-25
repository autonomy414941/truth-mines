module

public import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaChecker

/-!
# Zero-Mathlib Pure-Kernel 24D Bessel Lower-Bound Certificate: Band 2 (`[1125044 / 65536, 2009984 / 65536]`)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

def steps24DBand2 : List Nat :=
  [2937, 3426, 3967, 4559, 5191, 5853, 6527, 7195, 7835, 8425, 8947, 9387,
   9739, 10000, 10177, 10281, 10319, 10282, 10224, 10157, 10088, 10023, 9965, 9918,
   9881, 9856, 9840, 9833, 9833, 9833, 9838, 9847, 9858, 9870, 9881, 9891,
   9900, 9907, 9911, 9914, 9915, 9913, 9911, 9909, 9906, 9903, 9901, 9899, 9898]

theorem steps24DBand2_valid :
    check24DBand 1125044 2009984 steps24DBand2 = true := by
  decide +kernel

end TruthMines.Results.EuclideanRamseySimplices

end
