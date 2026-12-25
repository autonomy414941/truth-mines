module

public import TruthMines.Results.FrobergSixVariableQuartics.Statement
import TruthMines.Results.FrobergSixVariableQuartics.SixVariableQuarticTheorem

/-!
# Solution for Fröberg's Conjecture on Six-Variable Quartics (`n = 6, d = 4`)
-/

set_option autoImplicit false

namespace TruthMines.Results.FrobergSixVariableQuartics

public theorem frobergConjectureSixVariableQuarticsCharZeroAndTwo.{u} :
    Claim.frobergConjectureSixVariableQuarticsCharZeroAndTwo.{u} :=
  ⟨fun K _ hchar =>
    ⟨universalQuarticFlag6Vars K,
     universalQuarticFlag6Vars_isHomogeneous K,
     universalQuarticFlag6Vars_quotientHilbertFunc hchar⟩,
   fun K _ hchar _ hr => froberg_conjecture_six_variable_quartics_zariski_open (K := K) hchar hr⟩

public theorem frobergLexicographicBoundAndBoundaryQuarticsAllChar.{u} :
    Claim.frobergLexicographicBoundAndBoundaryQuarticsAllChar.{u} := by
  refine ⟨?_, ?_⟩
  · intro K _ r hr F hF j hprev
    exact froberg_lex_lower_bound_six_quartics hr F hF hprev
  · intro K _ r hbound
    exact hbound.elim (exists_quartic_witness_of_le_6 K)
      (exists_quartic_witness_of_ge_126 K)

end TruthMines.Results.FrobergSixVariableQuartics
