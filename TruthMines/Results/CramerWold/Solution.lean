module

public import TruthMines.Results.CramerWold.Statement
import TruthMines.Results.CramerWold.Upper
import TruthMines.Results.CramerWold.Examples

/-!
# Solution: Quantitative Cramér–Wold with optimal dependence on the moment order
-/

noncomputable section

namespace TruthMines.Results.CramerWold

public theorem finite_moment : Claim.finite_moment :=
  fun hB hq hi hj ha hb => TruthMines.CramerWold.finite_moment hB hq hi hj ha hb

public theorem max_sliced : Claim.max_sliced :=
  fun hB hq hi hj ha hb => TruthMines.CramerWold.max_sliced hB hq hi hj ha hb

public theorem weak_moment : Claim.weak_moment :=
  fun hB hq hμ hν => TruthMines.CramerWold.weak_moment hB hq hμ hν

public theorem max_sliced_weak : Claim.max_sliced_weak :=
  fun hB hq hμ hν => TruthMines.CramerWold.max_sliced_weak hB hq hμ hν

public theorem examples : Claim.examples :=
  fun hd hq ht => TruthMines.CramerWold.Sharp.examples hd hq ht

public theorem sharp_moment : Claim.sharp_moment :=
  fun hd hq => TruthMines.CramerWold.Sharp.sharp_moment hd hq

public theorem sharp_weak : Claim.sharp_weak :=
  fun hd hq => TruthMines.CramerWold.Sharp.sharp_weak hd hq

end TruthMines.Results.CramerWold
