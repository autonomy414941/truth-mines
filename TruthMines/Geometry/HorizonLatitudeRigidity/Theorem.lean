/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Geometry.HorizonLatitudeRigidity.Statement
import TruthMines.Geometry.HorizonLatitudeRigidity.Proof.Split

/-!
# Proof of Uniform Latitude Rigidity for Rotating Charged Horizons
-/

namespace TruthMines.Geometry.HorizonLatitudeRigidity

public theorem latitude_rigidity : Claim.latitude_rigidity :=
  latitude_rigidity_proof

end TruthMines.Geometry.HorizonLatitudeRigidity
