module

public import TruthMines.Core.OperatorTheory.Kreiss


/-!
# Definitions for Arbitrary-Norm Kreiss Matrix Constants

Backwards-compatible re-export of `normKreissMultiplier` (`C_{‖·‖}(E)`) and
`arbitraryNormKreissConstant` (`C(d)`) from `TruthMines.Core.OperatorTheory.Kreiss` for the
finite-dimensional arbitrary-norm Kreiss matrix constant problem of LeVeque–Trefethen
(*BIT* 24, 1984, 584–591) and Spijker (*BIT* 31, 1991, 551–555).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ArbitraryNormQuadraticKreiss

export TruthMines.Core.OperatorTheory.Kreiss
  (normKreissMultiplier arbitraryNormKreissConstant)

end TruthMines.Results.ArbitraryNormQuadraticKreiss
