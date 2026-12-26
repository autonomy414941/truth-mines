module

public import TruthMines.Results.EuclideanRamseySimplices.BesselMinimaChecker

/-!
# Zero-Mathlib Pure-Kernel 24D Bessel Lower-Bound Certificate: Band 1 (`[0, 1125044 / 65536]`)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

def steps24DBand1 : List Nat :=
  [246509, 101216, 59394, 37810, 25422, 17857, 12982, 9693, 7388, 5722, 4488, 3554,
   2838, 2280, 1841, 1493, 1216, 993, 814, 670, 553, 459, 383, 322, 274, 237,
   209, 189, 177, 173, 173, 176, 187, 205, 231, 266, 310, 366, 434, 518,
   619, 740, 886, 1060, 1266, 1509, 1793, 2123, 2504]

theorem steps24DBand1_valid :
    check24DBand 0 1125044 steps24DBand1 = true := by
  decide +kernel

end TruthMines.Results.EuclideanRamseySimplices

end
