module

public import TruthMines.Results.IndependentBases.Statement
import TruthMines.Results.IndependentBases.Main
import TruthMines.Results.IndependentBases.FiniteExponent

/-!
# Solution: Linear block complexity in multiplicatively independent bases
-/

noncomputable section

namespace TruthMines.Results.IndependentBases

open TruthMines.IndependentBases

public theorem incompatible : Claim.incompatible :=
  fun ha hb hi hx hw hw' => TruthMines.IndependentBases.incompatible ha hb hi hx hw hw'

public theorem unbounded : Claim.unbounded :=
  fun ha hb hi hx C => TruthMines.IndependentBases.unbounded ha hb hi hx C

public theorem finite_exponent : Claim.finite_exponent :=
  fun ha hb hi hx hl => TruthMines.IndependentBases.finite_exponent ha hb hi hx hl

end TruthMines.Results.IndependentBases
