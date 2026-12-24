module

public import TruthMines.Results.MerikoskiVirtanenProductCoefficients.Statement
import TruthMines.Results.MerikoskiVirtanenProductCoefficients.Transfer

/-!
# Proof of `Claim.allHigherProductOrdersFail`

Disproves Merikoski and Virtanen (1992), Conjecture `(F'_m)` (and hence `(F_m)`) on page 193 of
*Czechoslovak Mathematical Journal* **42** (117), no. 2, 193–198, for every fixed coefficient
order `m ≥ 4` in matrix dimension `n = 3m - 1`.
-/

namespace TruthMines.Results.MerikoskiVirtanenProductCoefficients

/-- For every `m ≥ 4`, Merikoski and Virtanen's product-coefficient conjecture `(F'_m)` fails in
matrix dimension `3m - 1`. -/
public theorem allHigherProductOrdersFail : Claim.allHigherProductOrdersFail :=
  not_productCoefficientConjecture

end TruthMines.Results.MerikoskiVirtanenProductCoefficients
