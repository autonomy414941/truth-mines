module

public import TruthMines.Results.JacobianIntermediate.Statement
import TruthMines.Results.JacobianIntermediate.Main

/-!
# Proofs for No Proper Rational Intermediate Field over One Keller Coordinate
-/

set_option autoImplicit false

namespace TruthMines.Results.JacobianIntermediate

/-- If K(P,H) contains Q, it equals K(P,Q). In particular no proper
intermediate extension of K(P,Q) in K(x,y) is rational over K(P). -/
public theorem no_rational_intermediate : Claim.no_rational_intermediate :=
  fun h H hq =>
    TruthMines.JacobianIntermediate.no_rational_intermediate h H hq

end TruthMines.Results.JacobianIntermediate
