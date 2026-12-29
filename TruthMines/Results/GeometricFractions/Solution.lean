module

public import TruthMines.Results.GeometricFractions.Statement
import TruthMines.Results.GeometricFractions.Powers

/-!
# Solution: Algebraic independence for geometrically spaced continued fractions
-/

noncomputable section

namespace TruthMines.Results.GeometricFractions

open TruthMines.GeometricFractions

public theorem independent : Claim.independent :=
  fun ha hu hd hl hs => TruthMines.GeometricFractions.independent ha hu hd hl hs

public theorem over : Claim.over :=
  fun hK ha hu hd hl hs => TruthMines.GeometricFractions.over hK ha hu hd hl hs

public theorem one : Claim.one :=
  fun hu hd hs => TruthMines.GeometricFractions.one hu hd hs

public theorem curve : Claim.curve :=
  fun hu hd hs => TruthMines.GeometricFractions.curve hu hd hs

public theorem e : Claim.e :=
  fun hu hd hs => TruthMines.GeometricFractions.e hu hd hs

public theorem powers : Claim.powers :=
  fun hK => TruthMines.GeometricFractions.powers hK

end TruthMines.Results.GeometricFractions
