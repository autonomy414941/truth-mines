module

public import TruthMines.Results.IntegerCapacity.Statement
public import TruthMines.Core.Combinatorics.StrongProductCapacity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for Odd-Cycle Complement Shannon Capacity Excess

States the polynomial-factor improvement in the Shannon capacity excess over `2` for
complements of odd cycles `C_{2k+1}^c` (`k ≥ 5`), relative to Zhu's one-extra-word bound.
-/

@[expose] public noncomputable section

open SimpleGraph TruthMines.Core.Combinatorics

namespace TruthMines.Results.OddCycleCapacity

/-! ## Claims -/

/-- An explicit lower bound with r the leaf count in Zhu's original construction. -/
def Claim.capacity_lower : Prop :=
  ∀ {k : ℕ}, 5 ≤ k →
    let r := IntegerCapacity.dimension 2 k 1
    2 + (k : ℝ)^((320 : ℝ)⁻¹) / (2 * (r : ℝ) * 2^r) ≤
      shannonCapacity (cycleGraph (2*k+1))ᶜ

/-- The factor on the excess over two tends to infinity as a power of k. -/
def Claim.capacity_comparison : Prop :=
  ∀ {k : ℕ}, 5 ≤ k →
    let r := IntegerCapacity.dimension 2 k 1
    (k : ℝ)^((320 : ℝ)⁻¹) / 4 * (((2 : ℝ)^r + 1)^((r : ℝ)⁻¹) - 2) ≤
      shannonCapacity (cycleGraph (2*k+1))ᶜ - 2

end TruthMines.Results.OddCycleCapacity
