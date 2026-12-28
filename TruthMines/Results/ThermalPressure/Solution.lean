module

public import TruthMines.Results.ThermalPressure.Statement
import TruthMines.Results.ThermalPressure.Theorem

/-!
# Proofs for Thermal Pressure Lower Bound with Vanishing Weak-Coupling Rate
-/

set_option autoImplicit false

namespace TruthMines.Results.ThermalPressure

public theorem thermal_pressure : Claim.thermal_pressure :=
  TruthMines.ThermalPressure.thermal_pressure

end TruthMines.Results.ThermalPressure
