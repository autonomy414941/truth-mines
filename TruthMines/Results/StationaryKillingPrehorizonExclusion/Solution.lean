/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StationaryKillingPrehorizonExclusion.Statement
import TruthMines.Results.StationaryKillingPrehorizonExclusion.MinkowskiWitness
import TruthMines.Results.StationaryKillingPrehorizonExclusion.PrehorizonQuasiHorizonBridge
import TruthMines.Results.StationaryKillingPrehorizonExclusion.FiniteOrderErgosurface

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion

/-- Private global 4D Minkowski satisfiability witness certifying non-vacuity of
`SmoothStationaryVacuumDOC4`. -/
private theorem smoothStationaryVacuumDOC4_nonempty :
    Nonempty SmoothStationaryVacuumDOC4 :=
  minkowskiSmoothStationaryVacuumDOC4_nonempty

/-- Unconditional exclusion of local immersed stationary Killing prehorizons in smooth (`C^∞`,
non-analytic) four-dimensional globally hyperbolic `O₂(r⁻¹)` asymptotically flat stationary
pure-vacuum (`Ric(g) = 0`, `Λ = 0`) domains of outer communications. -/
public theorem no_local_stationary_killing_prehorizon :
    Claim.no_local_stationary_killing_prehorizon :=
  no_local_stationary_killing_prehorizon_thm

/-- Unconditional finite-order vanishing of the stationary Killing norm `X = g(T, T)` at every null
point `p ∈ E` in smooth (`C^∞`, non-analytic) four-dimensional globally hyperbolic `O₂(r⁻¹)`
asymptotically flat stationary pure-vacuum domains of outer communications. -/
public theorem stationary_killing_norm_finite_order_vanishing :
    Claim.stationary_killing_norm_finite_order_vanishing :=
  stationary_killing_norm_finite_order_vanishing_thm

end TruthMines.Results.StationaryKillingPrehorizonExclusion
