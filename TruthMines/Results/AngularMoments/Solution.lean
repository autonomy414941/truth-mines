module

public import TruthMines.Results.AngularMoments.Statement
import TruthMines.Results.AngularMoments.Sharp

/-!
# Solution: Sharp critical transport from mixed projected first distances
-/

noncomputable section

namespace TruthMines.Results.AngularMoments

public theorem sharp : Claim.sharp :=
  fun A => TruthMines.AngularMoments.sharp A

end TruthMines.Results.AngularMoments
