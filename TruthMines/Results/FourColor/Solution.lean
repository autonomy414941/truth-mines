module

public import TruthMines.Results.FourColor.Statement
import TruthMines.Results.FourColor.Equivalence

namespace TruthMines.Results.FourColor

public theorem contract_law : Claim.contract_law :=
  fun h => h.contract_law

public theorem expand_law : Claim.expand_law :=
  fun h => h.expand_law

public theorem contract_expand : Claim.contract_expand :=
  fun h => h.contract_expand

public theorem expand_contract : Claim.expand_contract :=
  fun h => h.expand_contract

public theorem uniqueness_iff : Claim.uniqueness_iff :=
  uniqueness_iff_proof

end TruthMines.Results.FourColor
