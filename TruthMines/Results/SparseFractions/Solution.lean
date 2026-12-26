module

public import TruthMines.Results.SparseFractions.Statement
import TruthMines.Results.SparseFractions.Main

/-!
# Solution: Algebraic independence for sparse continued fractions
-/

noncomputable section

namespace TruthMines.Results.SparseFractions

open TruthMines.SparseFractions

public theorem independent_iff : Claim.independent_iff :=
  fun ha hu hd hr => TruthMines.SparseFractions.independent_iff ha hu hd hr

public theorem one_iff : Claim.one_iff :=
  fun hu hd => TruthMines.SparseFractions.one_iff hu hd

public theorem over_of_linear : Claim.over_of_linear :=
  fun hK hd hc => TruthMines.SparseFractions.over_of_linear hK hd hc

public theorem over_iff : Claim.over_iff :=
  fun hK ha hu hd hr => TruthMines.SparseFractions.over_iff hK ha hu hd hr

public theorem curve_iff : Claim.curve_iff :=
  fun hu hd => TruthMines.SparseFractions.curve_iff hu hd

public theorem e_iff : Claim.e_iff :=
  fun hu hd => TruthMines.SparseFractions.e_iff hu hd

end TruthMines.Results.SparseFractions
