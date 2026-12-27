module

public import TruthMines.Results.NumberFieldSubexponentialAbc.Statement
import TruthMines.Results.NumberFieldSubexponentialAbc.Questions

set_option autoImplicit false

/-!
# Solutions for `TruthMines.Results.NumberFieldSubexponentialAbc`

Public theorem proofs discharging `TruthMines.Results.NumberFieldSubexponentialAbc.Claim`.
-/

namespace TruthMines.Results.NumberFieldSubexponentialAbc

public theorem numberFieldAbcSubexponentialQuantitative : Claim.numberFieldAbcSubexponentialQuantitative :=
  TruthMines.NumberFieldSubexponentialAbc.numberFieldAbcSubexponentialQuantitative_proved

public theorem numberFieldAbcSubexponential : Claim.numberFieldAbcSubexponential :=
  TruthMines.NumberFieldSubexponentialAbc.numberFieldAbcSubexponential_proved

public theorem numberFieldAbcTripleSubexponential : Claim.numberFieldAbcTripleSubexponential :=
  TruthMines.NumberFieldSubexponentialAbc.numberFieldAbcTripleSubexponential_proved

end TruthMines.Results.NumberFieldSubexponentialAbc
