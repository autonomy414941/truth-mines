module

public import TruthMines.Results.CirculantBases.Statement
import TruthMines.Results.CirculantBases.Prescribed

/-!
# Solutions for the sharp exponential rate for circulants and additive bases
-/

namespace TruthMines.Results.CirculantBases

public theorem factorial_bound : Claim.factorial_bound :=
  fun {_ _} hk hb hb' => factorial_bound_proof hk hb hb'

public theorem postage_bound : Claim.postage_bound :=
  fun {_} hk => postage_bound_proof hk

public theorem circulant_bound : Claim.circulant_bound :=
  fun {_} hk b => circulant_bound_proof hk b

public theorem prescribed_bound : Claim.prescribed_bound :=
  fun {_} hk => prescribed_bound_proof hk

public theorem cyclic_rate : Claim.cyclic_rate :=
  fun {_} hc hce {_} hb hb' => cyclic_rate_proof hc hce hb hb'

public theorem postage_rate : Claim.postage_rate :=
  fun {_} hc hce => postage_rate_proof hc hce

public theorem circulant_rate : Claim.circulant_rate :=
  fun {_} hc hce b => circulant_rate_proof hc hce b

public theorem prescribed_rate : Claim.prescribed_rate :=
  fun {_} hc hce => prescribed_rate_proof hc hce

end TruthMines.Results.CirculantBases
