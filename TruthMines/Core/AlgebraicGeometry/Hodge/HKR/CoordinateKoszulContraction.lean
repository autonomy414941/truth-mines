module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulBaseChange
import all TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulBaseChange

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

universe v w

variable {B : Type v} [CommRing B] {I : Type w} [Fintype I]

/-- Public interface to the coordinate contraction identity proved in the
coordinate base-change construction. This forwards the existing proof. -/
theorem coordinateCovector_contract (x : I → B) (n : ℕ)
    (z : ⋀[B]^(n + 1) (I → B)) :
    contract (coordinateCovector x) n z = ∑ i, x i • contract (LinearMap.proj i) n z :=
  contract_coordinateCovector x n z

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
