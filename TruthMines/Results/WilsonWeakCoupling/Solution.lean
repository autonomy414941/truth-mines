module

public import TruthMines.Results.WilsonWeakCoupling.Statement
import TruthMines.Results.WilsonWeakCoupling.Gap

/-!
# Proofs for Wilson Weak Coupling Gap
-/

set_option autoImplicit false

namespace TruthMines.Results.WilsonWeakCoupling

public theorem weak_coupling_gap : Claim.weak_coupling_gap :=
  fun L _ _ hβ => TruthMines.WilsonWeakCoupling.weak_coupling_gap L hβ

end TruthMines.Results.WilsonWeakCoupling
