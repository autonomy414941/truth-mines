module

public import TruthMines.Results.FrobergFiveVariableQuintics.Statement
import TruthMines.Results.FrobergFiveVariableQuintics.FiveVariableQuinticTheorem

set_option autoImplicit false

namespace TruthMines.Results.FrobergFiveVariableQuintics

open TruthMines.FrobergFiveVariableQuintics

public theorem frobergConjectureFiveVariableQuinticsCharZeroAndTwo :
    Claim.frobergConjectureFiveVariableQuinticsCharZeroAndTwo :=
  ⟨fun K _ hchar r => exists_five_variable_quintic_froberg_witness (K := K) hchar r,
   fun K _ hchar _ hr => froberg_conjecture_five_variable_quintics_zariski_open (K := K) hchar hr⟩

public theorem frobergLexicographicBoundAndBoundaryQuinticsAllChar :
    Claim.frobergLexicographicBoundAndBoundaryQuinticsAllChar := by
  refine ⟨?_, ?_⟩
  · intro K _ r hr F hF j hprev
    exact froberg_lex_lower_bound_five_quintics hr F hF hprev
  · intro K _ r hbound
    exact hbound.elim (exists_quintic_witness_of_le_5 K)
      (exists_quintic_witness_of_ge_126 K)

end TruthMines.Results.FrobergFiveVariableQuintics
