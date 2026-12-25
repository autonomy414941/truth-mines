module

public import TruthMines.Results.HighGirthDegeneracy.Statement
import TruthMines.Results.HighGirthDegeneracy.Bounds

namespace TruthMines.Results.HighGirthDegeneracy

public theorem sublinear.{u} : Claim.sublinear.{u} :=
  fun hk hl big deg girth size => sublinear_proof hk hl big deg girth size

public theorem logarithmic.{u} : Claim.logarithmic.{u} :=
  fun big deg girth size => logarithmic_proof big deg girth size

end TruthMines.Results.HighGirthDegeneracy
