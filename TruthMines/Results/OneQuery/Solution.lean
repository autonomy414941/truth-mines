-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Statement
import TruthMines.Results.OneQuery.BoundedError
import TruthMines.Results.OneQuery.Certified
import TruthMines.Results.OneQuery.Strict
import TruthMines.Results.OneQuery.Trials

/-!
# Proofs for Relative Two-Query Collapse and Strict One-Bit Advice
-/

namespace TruthMines.Results.OneQuery
noncomputable section

public theorem twoQueries : Claim.twoQueries := by
  intro A h
  have T : AllTrials A := all_trials h
  exact ⟨fun c => strict h T c,
    fun p => certified h T p,
    ⟨fun flat {_ _} b => flat b.ph, flat_of_bpp h T⟩⟩

end
end TruthMines.Results.OneQuery
