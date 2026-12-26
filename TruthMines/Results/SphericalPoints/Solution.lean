module

public import TruthMines.Results.SphericalPoints.Statement
import TruthMines.Results.SphericalPoints.Asymptotic

/-!
# Proofs for Spherical Campana Points
-/

namespace TruthMines.Results.SphericalPoints

/-- All ordered spherical signatures, with no solubility hypothesis. -/
public theorem power_saving : Claim.power_saving :=
  fun hp hq hr he => _root_.SphericalPoints.power_saving hp hq hr he

/-- Normalized asymptotic count for every spherical Campana signature. -/
public theorem asymptotic : Claim.asymptotic :=
  fun hp hq hr he => _root_.SphericalPoints.asymptotic hp hq hr he

end TruthMines.Results.SphericalPoints
