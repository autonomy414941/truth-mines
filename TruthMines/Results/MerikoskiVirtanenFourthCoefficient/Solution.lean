module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.Statement
import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.Counterexample
import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrdersCounterexample

/-!
# Proofs for Merikoski–Virtanen Conjecture `(E_m)` Counterexamples
-/

set_option autoImplicit false

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient

/-- Disproof of Merikoski--Virtanen's conjecture `(E₄)` in order five. -/
public theorem not_fourthCoefficientConjectureFive_proved :
    Claim.not_fourthCoefficientConjectureFive_proved :=
  not_fourthCoefficientConjectureFive

/-- Disproof of Merikoski--Virtanen's conjecture `(E_m)` for every fixed `m ≥ 4` in order `m + 1`. -/
public theorem allHigherFixedOrdersFail_proved :
    Claim.allHigherFixedOrdersFail_proved :=
  allHigherFixedOrdersFail

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient
