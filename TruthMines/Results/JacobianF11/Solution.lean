module

public import TruthMines.Results.JacobianF11.Statement
import TruthMines.Results.JacobianF11.Main

/-!
# Proofs for the Even Part of Family F11 for the Plane Jacobian Conjecture
-/

set_option autoImplicit false

namespace TruthMines.Results.JacobianF11

/-- No plane Keller pair has the F11 starting edge with even smaller multiplicity.
Only the first degree of the second component is prescribed. -/
public theorem exclude_even_F11 : Claim.exclude_even_F11 :=
  @TruthMines.JacobianF11.exclude_even_F11

end TruthMines.Results.JacobianF11
