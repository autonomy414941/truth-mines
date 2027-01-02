module

public import TruthMines.Geometry.AxisymmetricHorizonBound.Statement
import TruthMines.Geometry.AxisymmetricHorizonBound.Proof.Meridian

/-!
# Proof of Hennig's Area–Angular Momentum–Charge Bound
-/

namespace TruthMines.Geometry.AxisymmetricHorizonBound

/-- The sharp area-angular momentum-charge bound, with no sign restriction on Λ. -/
public theorem area_angular_momentum_charge : Claim.area_angular_momentum_charge :=
  area_angular_momentum_charge_proof

end TruthMines.Geometry.AxisymmetricHorizonBound
