module

public import TruthMines.Results.FrobergIntegralFlags.Statement
import TruthMines.Results.FrobergIntegralFlags.Main

/-!
# Proofs for Integral Fröberg Flags
-/

namespace TruthMines.Results.FrobergIntegralFlags

universe u

public theorem five_variable_sextics : Claim.five_variable_sextics.{u} :=
  @five_variable_sextics_proof.{u}

public theorem five_variable_septics : Claim.five_variable_septics.{u} :=
  @five_variable_septics_proof.{u}

public theorem six_variable_quintics : Claim.six_variable_quintics.{u} :=
  @six_variable_quintics_proof.{u}

public theorem universal_exists_tuple : Claim.universal_exists_tuple.{u} :=
  @Universal.exists_tuple.{u}

public theorem universal_finite_open : Claim.universal_finite_open.{u} :=
  @Universal.finite_open.{u}

end TruthMines.Results.FrobergIntegralFlags
