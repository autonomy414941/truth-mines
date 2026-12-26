module

public import TruthMines.Results.Martin.Statement
import TruthMines.Results.Martin.MarksConjecture

namespace TruthMines.Results.Martin

public theorem freeShiftF2_not_borelReducible_turingCantor :
    Claim.freeShiftF2_not_borelReducible_turingCantor :=
  freeShiftF2_not_borelReducible_turingCantor_aux

public theorem marks_conjecture_3_15 : Claim.marks_conjecture_3_15 :=
  fun huniv => marks_conjecture_3_15_aux huniv

end TruthMines.Results.Martin
