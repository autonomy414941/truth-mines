module

public import TruthMines.Results.Sandglass.Law
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Integer bounds on logarithms

Re-exports the `10^9`-scale dyadic repeated-squaring logarithm verifier `Grid` from
`TruthMines.Core.InformationTheory.DyadicLog`.
-/

@[expose] public section

namespace TruthMines.Sandglass.Grid

export TruthMines.Core.InformationTheory.Grid (scale val scale_pos val_nonneg unit steps
  upper lower log_upper log_lower)

end TruthMines.Sandglass.Grid
