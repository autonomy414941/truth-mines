module

public import TruthMines.Core.Combinatorics.StrongProductCapacity

/-!
# Statement for the Shannon capacity of triangular graphs

Declares the triangular graph `triangular n` on unordered pairs `Pair n`
and the uniform two-sided estimate `Claim.triangular_capacity`.
-/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical
open TruthMines.Core.Combinatorics

namespace TruthMines.Results.TriangularCapacity

abbrev Pair (n : ℕ) := {s : Finset (Fin n) // #s = 2}

def triangular (n : ℕ) : SimpleGraph (Pair n) where
  Adj x y := x ≠ y ∧ ∃ a ∈ x.val, a ∈ y.val
  symm := ⟨by rintro x y ⟨h,a,hx,hy⟩; exact ⟨h.symm,a,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Uniform two-sided estimate for the strong-power Shannon capacity of
the line graph of the complete graph on n vertices. -/
def Claim.triangular_capacity : Prop :=
  ∀ (n : ℕ),
    (n : ℝ) / 2 - 128 / n ≤ shannonCapacity (triangular n) ∧
      shannonCapacity (triangular n) ≤ (n : ℝ) / 2

end TruthMines.Results.TriangularCapacity
