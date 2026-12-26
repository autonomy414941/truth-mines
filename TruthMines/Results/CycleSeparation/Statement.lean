module

public import TruthMines.Core.Combinatorics.StrongProductCapacity
public import TruthMines.Results.TriangularCapacity.Statement
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Statements for strict Shannon capacity separation between odd cycles and triangular graphs

Declares `Claim.separation` and `Claim.cycle_lt_triangular`.
-/

@[expose] public noncomputable section

open SimpleGraph
open TruthMines.Core.Combinatorics
open TruthMines.Results.TriangularCapacity

namespace TruthMines.Results.CycleSeparation

def Claim.separation : Prop :=
  ∃ K : ℕ, ∀ n ≥ K, n % 2 = 1 →
    shannonCapacity (cycleGraph n) < (n : ℝ) / 2 - 23 / 20 / n ∧
      (n : ℝ) / 2 - 23 / 20 / n ≤ shannonCapacity (triangular n)

/-- For every sufficiently large odd width, arbitrary two-letter sides
give a strict capacity advantage over consecutive pairs. -/
def Claim.cycle_lt_triangular : Prop :=
  ∃ K : ℕ, ∀ n ≥ K, n % 2 = 1 →
    shannonCapacity (cycleGraph n) < shannonCapacity (triangular n)

end TruthMines.Results.CycleSeparation
