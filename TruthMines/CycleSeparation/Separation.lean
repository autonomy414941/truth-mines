import TruthMines.CycleSeparation.Iterate
import TruthMines.CycleSeparation.Cycle
import TruthMines.TriangularCapacity.Capacity

/-!
# Unrestricted and connected box packings have different exponential rates

For large odd n, the triangular graph has strictly larger Shannon
capacity than the cycle. Both capacities here use independence numbers
of strong powers. This gives a strict version of the induced-subgraph
comparison in Mathew, Östergård and Popa (2013).
-/

noncomputable section

open Finset SimpleGraph Real
open scoped Classical
open TruthMines.ShannonCapacitySevenCycle
namespace TruthMines.CycleSeparation

open TruthMines.TriangularCapacity

theorem separation :
    ∃ K : ℕ, ∀ n ≥ K, n%2 = 1 →
      shannonCapacity (cycleGraph n) < (n : ℝ)/2 - 23/20/n ∧
        (n : ℝ)/2 - 23/20/n ≤ shannonCapacity (triangular n) := by
  obtain ⟨K,h⟩ := eventual_lower
  refine ⟨max K 100,fun n hn odd => ?_⟩
  obtain ⟨r,hr,good⟩ := h n ((le_max_left _ _).trans hn) odd
  exact ⟨Wave.cycle_gap ((le_max_right _ _).trans hn) odd,good.trans (code_le_capacity hr)⟩

/-- For every sufficiently large odd width, arbitrary two-letter sides
give a strict capacity advantage over consecutive pairs. -/
theorem cycle_lt_triangular :
    ∃ K : ℕ, ∀ n ≥ K, n%2 = 1 →
      shannonCapacity (cycleGraph n) < shannonCapacity (triangular n) := by
  obtain ⟨K,h⟩ := separation
  exact ⟨K,fun n hn odd => (h n hn odd).1.trans_le (h n hn odd).2⟩

end TruthMines.CycleSeparation
