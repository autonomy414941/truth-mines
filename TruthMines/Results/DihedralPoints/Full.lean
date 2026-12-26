module

public import TruthMines.Core.NumberTheory.Campana.Powerful

/-!
# Canonical coefficients of full numbers

Re-exported from `TruthMines.Core.NumberTheory.Campana.Powerful`.
-/

@[expose] public section

namespace DihedralPoints

export TruthMines.Core.NumberTheory.Campana (Full Residual residual_one)

namespace Residual
export TruthMines.Core.NumberTheory.Campana.Residual (dvd full)
end Residual

namespace Full
export TruthMines.Core.NumberTheory.Campana.Full (factor)
end Full

end DihedralPoints
