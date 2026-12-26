module

public import TruthMines.Results.CliqueGeometrySplitting.Statement
import TruthMines.Results.CliqueGeometrySplitting.CoherentCliqueEmergence

/-!
# Solutions for Finite Clique-Geometry Emergence and Naive-Refinement Splitting
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CliqueGeometrySplitting

public theorem pointRegularCliqueGeometry_exists_discrete_pins.{u} :
    Claim.pointRegularCliqueGeometry_exists_discrete_pins.{u} :=
  @pointRegularCliqueGeometry_exists_discrete_pins_proof.{u}

public theorem pcc_high_lambda_dichotomy.{u, v} :
    Claim.pcc_high_lambda_dichotomy.{u, v} :=
  @pcc_high_lambda_dichotomy_proof.{u, v}

public theorem pcc_high_lambda_card_aut_dichotomy.{u, v} :
    Claim.pcc_high_lambda_card_aut_dichotomy.{u, v} :=
  @pcc_high_lambda_card_aut_dichotomy_proof.{u, v}

public theorem pcc_high_lambda_dichotomy_of_nondomDeg.{u, v} :
    Claim.pcc_high_lambda_dichotomy_of_nondomDeg.{u, v} :=
  @pcc_high_lambda_dichotomy_of_nondomDeg_proof.{u, v}

public theorem rookBishopPCC_exists_discrete_pins :
    Claim.rookBishopPCC_exists_discrete_pins :=
  @rookBishopPCC_exists_discrete_pins_proof

end TruthMines.Results.CliqueGeometrySplitting
