module

public import TruthMines.Core.Verification.BesselFixedPoint

/-!
# Backwards-Compatible Re-Exports of Shared Integer Bessel Fixed-Point Evaluators

The shared `2^60`-scale positive Horner Bessel series evaluators and denominator tables live in
`TruthMines.Core.Verification.BesselFixedPoint` and are re-exported here in `TruthMines.BesselFixedPoint` so
existing package certificate checkers resolve unchanged.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.BesselFixedPoint

export TruthMines.Core.BesselFixedPoint (
  B_SER
  SER_TO_LO
  HANKEL_AMP_HI
  j0EvenDens
  j0OddDens
  om4EvenDens
  om4OddDens
  om6EvenDens
  om6OddDens
  om8EvenDens
  om8OddDens
  evalPosHorner
  evalSeriesUW
)

end TruthMines.BesselFixedPoint
