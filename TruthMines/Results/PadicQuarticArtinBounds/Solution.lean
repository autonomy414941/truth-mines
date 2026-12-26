module

public import TruthMines.Results.PadicQuarticArtinBounds.Statement
import TruthMines.Results.PadicQuarticArtinBounds.DyadicQuarticBound

set_option autoImplicit false

namespace TruthMines.Results.PadicQuarticArtinBounds

public theorem dyadic_quartic_artin_bound : Claim.dyadic_quartic_artin_bound :=
  fun hn F hF => dyadic_quartic_artin_bound_aux hn F hF

end TruthMines.Results.PadicQuarticArtinBounds
