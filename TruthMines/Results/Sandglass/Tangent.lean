module

public import TruthMines.Results.Sandglass.Law
public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# A quadratic remainder in the entropy tangent bound

Re-exports the quadratic binary-entropy tangent bound `binEntropy_tangent` from
`TruthMines.Core.InformationTheory.BinaryEntropy` as `TruthMines.Sandglass.tangent`.
-/

@[expose] public section

namespace TruthMines.Sandglass

alias tangent := TruthMines.Core.InformationTheory.binEntropy_tangent

end TruthMines.Sandglass
