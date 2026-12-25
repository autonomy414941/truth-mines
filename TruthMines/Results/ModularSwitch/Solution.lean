module

public import TruthMines.Results.ModularSwitch.Statement
import TruthMines.Results.ModularSwitch.Main

namespace TruthMines.Results.ModularSwitch

public theorem modular_switch : Claim.modular_switch :=
  fun hpr hq hcop hn C A R hR h => modular_switch_proof hpr hq hcop hn C A R hR h

public theorem size_exponential : Claim.size_exponential :=
  fun hpr hb hc hq hcop hn C A R hR h => size_exponential_proof hpr hb hc hq hcop hn C A R hR h

public theorem six_over_three : Claim.six_over_three :=
  fun hq hcop hn C A R hR h => six_over_three_proof hq hcop hn C A R hR h

public theorem six_exponential : Claim.six_exponential :=
  fun hq hcop hn C A R hR h => six_exponential_proof hq hcop hn C A R hR h

end TruthMines.Results.ModularSwitch
