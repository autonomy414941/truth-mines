module

public import TruthMines.Results.JacobianElliptic.Statement
import TruthMines.Results.JacobianElliptic.Main

/-!
# Proofs for Reduced Degrees of a Keller Pair with an Elliptic Generic Fiber
-/

set_option autoImplicit false

namespace TruthMines.Results.JacobianElliptic

/-- Suppose K(x,y) over K(P) is presented by a nonsingular Weierstrass
cubic. After lowering the mate by a polynomial in P and removing the
gcd, the first degree is 2 or 3 and the second has a nontrivial divisor
congruent to 1 modulo the first. No shear is used if P's degree does
not divide that of Q. -/
public theorem reduced_degree : Claim.reduced_degree :=
  @TruthMines.JacobianElliptic.reduced_degree

end TruthMines.Results.JacobianElliptic
