module

public import TruthMines.Core.InformationTheory.FiniteEntropy
public import Mathlib.Tactic.LinearCombination

/-!
# Finite probability weights and Shannon entropy

Re-exports the shared finite probability law and discrete Shannon entropy foundations from
`TruthMines.Core.InformationTheory.FiniteEntropy`.
-/

@[expose] public section

namespace TruthMines.Sandglass

export TruthMines.Core.InformationTheory (Law)

namespace Law

export TruthMines.Core.InformationTheory.Law (w nonneg total mean const add sub neg mul rmul
  sum_mean mono congr mean_nonneg mean_le le_mean entropy gibbs uniform entropy_uniform)

end Law

end TruthMines.Sandglass
