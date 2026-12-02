import TruthMines.Frontier
import TruthMines.LefschetzMatrixDeterminantDegree.Main

/-!
# Named Questions and Frontier for the Weak Lefschetz Matrix Determinant Degree

This module registers the complete resolution of Conjecture 3.7 (`\label{degree-conj}`) of
Matthew Davidson Booth and Adela Vraciu (*A family of matrices detecting the weak Lefschetz
property for monomial almost complete intersections in three variables*, `arXiv:2612.00554v1`).

Note: `Main.lean` proves all theorems universe-polymorphically (`F : Type u`); the frontier
propositions below instantiate `F : Type` (`Type 0`).

## Settled
* `BoothVraciuDeterminantDegreeConjecture` (**refuted**): Conjecture 3.7 of Booth–Vraciu
  predicting `deg det(A^(ε)(t)) = L^2 - a₃ * δ + max(0, δ - K + 2 * a₃ - 3)` fails for every
  valid triple with `L - 2 * K + 2 * a₃ ≥ 10`, with smallest counterexample `(5, 10, 5)`
  (true degree `83` versus conjectured degree `82`) and quadratic discrepancy `3 * (m - 1)^2`
  along `(3 * m, 6 * m, 3 * m)`.
* `LefschetzMatrixExactDegreeAndClassification` (**proved**): exact universal degree formula
  `max_{0 ≤ shift ≤ a₃} (L^2 - a₃ * δ + shift * (L - 2 * K + 2 * a₃ - 3 * shift))` (with
  nonvanishing determinant) over every characteristic-zero field `F`, together with the exact
  `↔` classification showing Conjecture 3.7 holds if and only if `L - 2 * K + 2 * a₃ ≤ 9`.
-/

set_option autoImplicit false

namespace TruthMines.LefschetzMatrixDeterminantDegree

open _root_.LefschetzMatrixDeterminantDegree

/-! ## Settled questions -/

/-- **Booth–Vraciu Determinant Degree Conjecture (Conjecture 3.7, `\label{degree-conj}`,
`arXiv:2612.00554v1`)**: For every characteristic-zero field `F`, every triple
`(boundK, boundL, tailCount)` satisfying `1 ≤ boundK`, `1 ≤ tailCount`,
`boundK + tailCount ≤ boundL ≤ 2 * boundK`, and every parity `parity : Bool`, the determinant
of `lefschetzMatrix F boundK boundL tailCount parity` has degree
`boundL^2 - tailCount * (boundL - boundK) + max(0, boundL - 2 * boundK + 2 * tailCount - 3)`. -/
@[open_question, search_keys "2612.00554" "Booth" "Vraciu" "weak Lefschetz" "determinant" "degree"]
def BoothVraciuDeterminantDegreeConjecture : Prop :=
  ∀ (F : Type) [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool),
    1 ≤ boundK → 1 ≤ tailCount → boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
    ((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) =
      conjecturedDetDegree boundK boundL tailCount

/-- Refutation of `BoothVraciuDeterminantDegreeConjecture` via the smallest counterexample
`(boundK, boundL, tailCount) = (5, 10, 5)` over `ℚ` (true degree `83` vs. conjectured `82`). -/
theorem boothVraciuDeterminantDegreeConjecture_refuted :
    ¬ BoothVraciuDeterminantDegreeConjecture := by
  intro hConj
  have hEq := hConj ℚ 5 10 5 false (by decide) (by decide) (by decide) (by decide)
  exact (boothVraciuConjecture_counterexample_smallest (F := ℚ) false).2.2.1 hEq

/-- **Exact Universal Determinant Degree and Classification**: For every characteristic-zero
field `F`, every triple `(boundK, boundL, tailCount)` satisfying the `(K, L)`-conditions, and
every parity `parity : Bool`, `det(lefschetzMatrix)` is nonzero, its degree equals
`max_{0 ≤ shift ≤ tailCount} (boundL^2 - tailCount * (boundL - boundK) + shift * (boundL - 2 * boundK + 2 * tailCount - 3 * shift))`,
and it agrees with Conjecture 3.7 if and only if
`boundL - 2 * boundK + 2 * tailCount ≤ 9`. -/
@[open_question, search_keys "2612.00554" "Booth" "Vraciu" "weak Lefschetz" "determinant" "degree"]
def LefschetzMatrixExactDegreeAndClassification : Prop :=
  ∀ (F : Type) [Field F] [CharZero F]
    (boundK boundL tailCount : ℕ) (parity : Bool),
    1 ≤ boundK → 1 ≤ tailCount → boundK + tailCount ≤ boundL → boundL ≤ 2 * boundK →
    (lefschetzMatrix F boundK boundL tailCount parity).det ≠ 0 ∧
    ((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) =
      (Finset.range (tailCount + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos tailCount)⟩
        (fun shift => quadTerm boundK boundL tailCount shift) ∧
    ((((lefschetzMatrix F boundK boundL tailCount parity).det.natDegree : ℤ) =
        conjecturedDetDegree boundK boundL tailCount) ↔
      (boundL : ℤ) - 2 * (boundK : ℤ) + 2 * (tailCount : ℤ) ≤ 9)

/-- Proof of `LefschetzMatrixExactDegreeAndClassification`. -/
theorem lefschetzMatrixExactDegreeAndClassification_proved :
    LefschetzMatrixExactDegreeAndClassification := by
  intro F _ _ boundK boundL tailCount parity hK hTail hLower hUpper
  refine ⟨lefschetzMatrix_det_nonvanishing boundK boundL tailCount parity hK hTail hLower hUpper,
    ?_,
    boothVraciuConjecture_holds_iff boundK boundL tailCount parity hK hTail hLower hUpper⟩
  rw [lefschetzMatrix_det_natDegree boundK boundL tailCount parity hK hTail hLower hUpper]
  exact exactDetDegree_eq_sup boundK boundL tailCount hK hTail hLower hUpper

end TruthMines.LefschetzMatrixDeterminantDegree
