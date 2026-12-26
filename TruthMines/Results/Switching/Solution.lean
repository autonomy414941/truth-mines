module

public import TruthMines.Results.Switching.Statement
import TruthMines.Results.Switching.Capacity

/-!
# Proofs for failure of the Shannon OR-capacity product rule at exactly six
-/

noncomputable section

open scoped Classical
open SimpleGraph

namespace TruthMines.Results.Switching

/-- A counterexample at smaller factor capacity exactly six, even with
a complete factor. Both inputs are finite simple graphs. -/
public theorem threshold_six : Claim.threshold_six := by
  obtain ⟨n,hn,f,hf⟩ := source_gt
  exact ⟨Input n,inferInstance,source f,hf,six,switched_lt hn f⟩

end TruthMines.Results.Switching
