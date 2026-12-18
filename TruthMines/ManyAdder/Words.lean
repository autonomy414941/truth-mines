module

public import TruthMines.ManyAdder.Binomial

/-!
# Independent binary inputs and their coordinatewise integer sum
-/

@[expose] public section

namespace TruthMines.ManyAdder

export Core.InformationTheory.BinaryAdder (Word Output Inputs Weights count output output_val mass
  Valid mass_nonneg mass_total mass_scale sum_cons join output_join mass_cons)

end TruthMines.ManyAdder
