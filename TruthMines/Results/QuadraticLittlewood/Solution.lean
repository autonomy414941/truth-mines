module

public import TruthMines.Results.QuadraticLittlewood.Statement
import TruthMines.Results.QuadraticLittlewood.RecurrentReversalTree

/-!
# Solution: Reversed-Prefix Cantor Trees and Adamczewski–Bugeaud Question 2
-/

namespace TruthMines.Results.QuadraticLittlewood

open TruthMines.QuadraticLittlewood

public theorem question2_eventuallyRecurrent_continuum :
    Claim.question2_eventuallyRecurrent_continuum :=
  fun hα hnonquad c M hw_rec hw_alph =>
    TruthMines.QuadraticLittlewood.question2_eventuallyRecurrent_continuum
      hα hnonquad c M hw_rec hw_alph

public theorem question2_affirmative_of_eventuallyRecurrentCF :
    Claim.question2_affirmative_of_eventuallyRecurrentCF :=
  fun hα hnonquad hrec =>
    TruthMines.QuadraticLittlewood.question2_affirmative_of_eventuallyRecurrentCF
      hα hnonquad hrec

end TruthMines.Results.QuadraticLittlewood
