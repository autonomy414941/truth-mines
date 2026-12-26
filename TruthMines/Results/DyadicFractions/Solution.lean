module

public import TruthMines.Results.DyadicFractions.Statement
import TruthMines.Results.DyadicFractions.Powers

/-!
# Solution: Algebraic independence for binary continued fractions on doubling grids
-/

noncomputable section

namespace TruthMines.Results.DyadicFractions

open TruthMines.DyadicFractions

public theorem independent_iff : Claim.independent_iff :=
  fun ha hab he hu hd hb => TruthMines.DyadicFractions.independent_iff ha hab he hu hd hb

public theorem over_iff : Claim.over_iff :=
  fun hK ha hab he hu hd hb => TruthMines.DyadicFractions.over_iff hK ha hab he hu hd hb

public theorem rational_iff : Claim.rational_iff :=
  fun hb S => TruthMines.DyadicFractions.rational_iff hb S

public theorem powers_iff : Claim.powers_iff :=
  fun hK hb S => TruthMines.DyadicFractions.powers_iff hK hb S

public theorem curve_iff : Claim.curve_iff :=
  fun hb S => TruthMines.DyadicFractions.curve_iff hb S

public theorem e_iff : Claim.e_iff :=
  fun hb S => TruthMines.DyadicFractions.e_iff hb S

end TruthMines.Results.DyadicFractions
