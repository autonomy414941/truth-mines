module

public import TruthMines.Results.TwoShot.Statement
import TruthMines.Results.TwoShot.Hierarchy

/-!
# Solutions for the Single-Instance Test for Two-Shot Consensus
-/

namespace TruthMines.Results.TwoShot

public theorem single_iff : Claim.single_iff :=
  fun {_ _ _ _} => single_iff_proof

public theorem criterion : Claim.criterion :=
  fun {_ _ _ _} => criterion_proof

public theorem robustness : Claim.robustness :=
  fun {_ _ _ _} => robustness_proof

end TruthMines.Results.TwoShot
