module

public import TruthMines.Results.SzpiroAndEffectiveShafarevich.Statement
import TruthMines.Results.SzpiroAndEffectiveShafarevich.Questions

set_option autoImplicit false

/-!
# Solutions for `TruthMines.Results.SzpiroAndEffectiveShafarevich`

Public theorem proofs discharging `TruthMines.Results.SzpiroAndEffectiveShafarevich.Claim`.
-/

namespace TruthMines.Results.SzpiroAndEffectiveShafarevich

public theorem generalEllipticPolynomialSzpiroAndEffectiveShafarevich : Claim.generalEllipticPolynomialSzpiroAndEffectiveShafarevich :=
  TruthMines.SzpiroAndEffectiveShafarevich.generalEllipticPolynomialSzpiroAndEffectiveShafarevich_proved

end TruthMines.Results.SzpiroAndEffectiveShafarevich
