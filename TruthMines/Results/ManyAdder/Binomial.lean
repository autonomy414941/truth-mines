module

public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Binomial laws and homogeneous polynomials
-/

@[expose] public section

namespace TruthMines.Results.ManyAdder

export Core.InformationTheory.BinaryAdder (Count term ways bin ways_pos term_pos bin_pos bin_nonneg
  term_mul rev_val rev_ways rev_bin eval_bin sum_bin fair_bin binPowers binPowers_flip)

end TruthMines.Results.ManyAdder
