-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.PlaneCubicCampana.Statement
import TruthMines.Results.PlaneCubicCampana.Balance
import TruthMines.Results.PlaneCubicCampana.DiagonalCubic

/-!
# Proofs for Campana Points off Rational Flex Tangent Lines on Smooth Plane Cubic Orbifolds
-/

namespace TruthMines.Results.PlaneCubicCampana

/-- Unconditional proof of the `O_{F, ε}(B^(3/m + ε))` upper bound for `m ∈ {2, 3}`. -/
public theorem plane_cubic_campana_upper : Claim.plane_cubic_campana_upper :=
  fun h hs _ hm _ hε => plane_cubic_campana_upper_aux h hs hm hε

/-- Joint satisfiability and non-vacuity witness on `X₀³ + 2 X₁³ + 4 X₂³`. -/
public theorem diagCubic_campana_nonvacuous : Claim.diagCubic_campana_nonvacuous :=
  diagCubic_campana_nonvacuous_aux

end TruthMines.Results.PlaneCubicCampana
