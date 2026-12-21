module

public import TruthMines.TriangularPacking.Assembly
public import TruthMines.TriangularPacking.Cyclic

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.TriangularPacking

/-!
## The independence number of the strong cube of the triangular graph

In the two-subset formulation of Mathew, Östergård and Popa
(The Electronic Journal of Combinatorics 20(2), P27, 2013),
an independent family is precisely a packing of these boxes.
We attain the iterated slicing bound for every alphabet size.
-/

private theorem even_width (k : ℕ) : Feasible (2*k) (bound (2*k)) := by
  let e : Fin k × Bool ≃ Fin (2*k) := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  have h := bricks (P := fun _ _ _ : Fin (2*k) => True)
    e.injective e.injective e.injective (fun _ _ _ => trivial)
  unfold bound
  rw [Nat.mul_div_cancel_left _ (by decide), Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  simpa [Feasible] using h

/-- All widths, including the three gaps in column three of Table 1. -/
theorem optimal (n : ℕ) :
    IsGreatest {m | Feasible n m} (n * (n * (n / 2) / 2) / 2) := by
  refine ⟨?_, fun _ h => upper h⟩
  change Feasible n (bound n)
  by_cases h : n % 2 = 0
  · rw [show n = 2*(n/2) by omega]
    exact even_width _
  have split : n = 8*(n/8)+1 ∨ n = 8*(n/8)+3 ∨ n = 8*(n/8)+5 ∨ n = 8*(n/8)+7 := by
    omega
  rcases split with e|e|e|e
  · rw [e]; exact reach1 _
  · rw [e]; exact reach3 _
  · rw [e]; exact reach5 _
  · rw [e]; exact reach7 _

end TruthMines.TriangularPacking
