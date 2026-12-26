module

public import TruthMines.Results.CycleSeparation.Statement
import TruthMines.Results.CycleSeparation.Iterate
import TruthMines.Results.CycleSeparation.Cycle
import TruthMines.Results.TriangularCapacity.Capacity

/-!
# Proofs for strict Shannon capacity separation between odd cycles and triangular graphs
-/

noncomputable section

open Finset SimpleGraph Real
open scoped Classical
open TruthMines.Core.Combinatorics
namespace TruthMines.Results.CycleSeparation

open TruthMines.Results.TriangularCapacity

public theorem separation : Claim.separation := by
  obtain ⟨K,h⟩ := eventual_lower
  refine ⟨max K 100,fun n hn odd => ?_⟩
  obtain ⟨r,hr,good⟩ := h n ((le_max_left _ _).trans hn) odd
  exact ⟨Wave.cycle_gap ((le_max_right _ _).trans hn) odd,good.trans (code_le_capacity hr)⟩

/-- For every sufficiently large odd width, arbitrary two-letter sides
give a strict capacity advantage over consecutive pairs. -/
public theorem cycle_lt_triangular : Claim.cycle_lt_triangular := by
  obtain ⟨K,h⟩ := separation
  exact ⟨K,fun n hn odd => (h n hn odd).1.trans_le (h n hn odd).2⟩

end TruthMines.Results.CycleSeparation
