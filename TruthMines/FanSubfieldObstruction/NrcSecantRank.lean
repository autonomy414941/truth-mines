import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.NrcSecantChart
import TruthMines.FanSubfieldObstruction.NrcSecantRankCertificate

/-!
# One coordinate detects the mixed kernel away from the two reciprocal heights

The first 210 rows of the certified pencil are the mixed residual equations
in the unsigned boundary basis. Its last row reads the weight of the first
free five-set. The polynomial left inverse therefore applies to the
geometric mixed equations over every field extension.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix GlynnPacked GlynnBoundary GlynnSplitInputs TruthMines.ArcMatrixKernelRigidity
open RankCertificate (raw)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem raw_packed : ∀ b (s : Fin 210),
    RankCertificate.packed b s.castSucc =
      product (fun j : Fin 6 => slope (extn s j) (pivotLabel s) b)
        (fun j => packedBasis (extn s j)) := by
  intro b
  cases b <;> check_rows

private theorem basis_read : ∀ d k, read (packedBasis d) k = basisEntry d k := by
  check_rows

private theorem raw_eq (b : Bool) (s : Fin 210) (k : Fin 77) :
    raw b s.castSucc k = ∑ j : Fin 6, slope (extn s j) (pivotLabel s) b *
      basisEntry (extn s j) k := by
  simp only [raw, raw_packed, read_product, basis_read]

private theorem last_row : ∀ b k,
    raw b (Fin.last 210) k = if b then 0 else basisEntry 175 k := by decide +kernel

variable {K : Type*} [Field K]

/-- Over any extension of the prime-square field, an off-curve nonrational
parameter leaves at most one degree of freedom in the mixed kernel. -/
theorem mixed_zero_of_row (φ : F9 →+* K) (t : K) (ht : ∀ a, t ≠ φ a)
    (hsq : t^2 ≠ φ delta) {x : Finset (Fin 11) → K}
    (hx : InHeightPencil (lift φ t) 0 pivot x)
    (h0 : x (row 175).val = 0) (d : Fin 252) : x (row d).val = 0 := by
  classical
  obtain ⟨c,hc⟩ := glynn_incidence_span basis extract combine reconstruct φ x
    (fun S => (hx S.val S.property.1 S.property.2).1)
  have coord (i : Fin 252) : x (row i).val = ∑ k, φ (basisEntry i k) * c k := by
    simpa [glynnColumns, basis, (row i).property] using hc (row i).val (row i).property.1
      (row i).property.2
  have eq (s : Fin 211) :
      (∑ k, (φ (raw false s k) + t * φ (raw true s k)) * c k) = 0 := by
    cases s using Fin.lastCases with
    | last =>
      simp only [last_row, Bool.false_eq_true, ↓reduceIte, map_zero, mul_zero, add_zero]
      exact (coord 175).symm.trans h0
    | cast s =>
      have hm := (hx (face s).val (face s).property.1 (face s).property.2).2
      change (∑ i ∈ glynnExtensions (face s), x (insert i (face s).val) *
        (detRow (lift φ t) (pivot (face s).val) (insert i (face s).val) /
         detRow (lift φ t) 0 (insert i (face s).val))) = 0 at hm
      rw [NrcSecant.extension_sum s (fun C => x C *
        (detRow (lift φ t) (pivot (face s).val) C / detRow (lift φ t) 0 C))] at hm
      simp only [pivot_face, slope_eq, coord] at hm
      rw [← hm]
      simp only [raw_eq, map_sum, map_mul, mul_sum, ← sum_add_distrib, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      apply sum_congr rfl
      intro k _
      ring
  have hz := RankCertificate.injective φ t (ht _) hsq c eq
  simp [coord, hz]

end TruthMines.FanSubfieldObstruction.NrcSecant
