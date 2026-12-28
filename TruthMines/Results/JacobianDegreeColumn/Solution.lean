module

public import TruthMines.Results.JacobianDegreeColumn.Statement
import TruthMines.Results.JacobianDegreeColumn.Main

/-!
# Proofs for Even Degree Column `m : (3m - 1)` of Plane Keller Pairs
-/

set_option autoImplicit false

namespace TruthMines.Results.JacobianDegreeColumn

/-- The gcd of the total degrees in ratio m : (3m−1), for even m ≥ 2, is at least 35.
There are no Newton support or coordinate hypotheses. -/
public theorem exclude_even_column : Claim.exclude_even_column :=
  fun hg hu hm he hn hp hq =>
    TruthMines.JacobianDegreeColumn.exclude_even_column hg hu hm he hn hp hq

end TruthMines.Results.JacobianDegreeColumn
