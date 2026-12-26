/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.MultiplicativeBasisCancellation.Statement
public import TruthMines.Results.MultiplicativeBasisCancellation.Counterexample
public import TruthMines.Results.MultiplicativeBasisCancellation.SmallDimension

namespace TruthMines.Results.MultiplicativeBasisCancellation

public theorem main : Claim.main := by
  refine ⟨?_,?_,counterexamples⟩
  · intro K V W _ _ _ _ _ μ h
    exact zero_cancel μ h
  · intro V _ _ _ μ hV h
    exact small_dimension_cancel μ hV h

end TruthMines.Results.MultiplicativeBasisCancellation
