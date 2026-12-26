module

public import TruthMines.Results.KuperbergQuadrilateral.Statement
import TruthMines.Results.KuperbergQuadrilateral.MainBound

set_option autoImplicit false

namespace TruthMines.Results.KuperbergQuadrilateral

public theorem kuperberg_quadrilateral_bound : Claim.kuperberg_quadrilateral_bound :=
  TruthMines.KuperbergQuadrilateral.kuperberg_quadrilateral_bound

public theorem kuperberg_quadrilateral_beats_fodor_grundbacher :
    Claim.kuperberg_quadrilateral_beats_fodor_grundbacher :=
  TruthMines.KuperbergQuadrilateral.kuperberg_quadrilateral_beats_fodor_grundbacher

end TruthMines.Results.KuperbergQuadrilateral
