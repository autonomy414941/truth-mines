module

public import TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlaneSchur
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Cubic Gram prices from representative rows

The same permutations suffice for the Schur weights and the diagonal
of the cube.  No transitivity assumption on the full index type is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.GramOrbit

open Finset Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Each point can be moved to a chosen representative within its class.
The permutations preserve every class and the majorant. -/
structure Rows (M : I → I → ℝ) (J : Type*) where
  cls : I → J
  rep : J → I
  move : I → Equiv.Perm I
  hit : ∀ i, move i i = rep (cls i)
  same : ∀ i j, cls (move i j) = cls j
  keep : ∀ i j k, M (move i j) (move i k) = M j k

variable {M : I → I → ℝ} (c : Rows M J)

def diagonalCube (A : I → I → ℝ) (i : I) : ℝ :=
  ∑ j, ∑ k, A i j * A j k * A k i

theorem traceCube [DecidableEq I] (A : Matrix I I ℝ) :
    trace (A^3) = ∑ i, diagonalCube A i := by
  rw [pow_succ, sq, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  simp only [diag_apply, Matrix.mul_apply, sum_mul, diagonalCube]
  exact sum_comm

theorem dominated (A : I → I → ℝ) (h : ∀ i j, |A i j| ≤ M i j) (i : I) :
    diagonalCube A i ≤ diagonalCube M i := by
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (h i j) (h j k) (abs_nonneg _)
    ((abs_nonneg _).trans (h i j))) (h k i) (abs_nonneg _)
    (mul_nonneg ((abs_nonneg _).trans (h i j)) ((abs_nonneg _).trans (h j k)))

omit [Fintype I] [Fintype J] in
theorem Rows.entry (i j : I) : M i j = M (c.rep (c.cls i)) (c.move i j) := by
  rw [← c.hit, c.keep]

omit [Fintype J] in
theorem Rows.diagonal (i : I) :
    diagonalCube M i = diagonalCube M (c.rep (c.cls i)) := by
  rw [← c.hit]
  unfold diagonalCube
  symm
  rw [← Equiv.sum_comp (c.move i)]
  apply sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp (c.move i)]
  simp only [c.keep]

def size [DecidableEq J] (j : J) : ℝ :=
  ∑ i, if c.cls i = j then (1 : ℝ) else 0

/-- This is the formula obtained by computing just the representative
rows of the square, multiplying once more, and weighting by orbit sizes. -/
theorem Rows.compressed [DecidableEq J] (hs : ∀ i j, M i j = M j i) :
    (∑ i, diagonalCube M i) =
      ∑ j, size c j * ∑ k, M (c.rep j) k * ∑ i, M (c.rep j) i * M k i := by
  have he (j : J) : diagonalCube M (c.rep j) =
      ∑ k, M (c.rep j) k * ∑ i, M (c.rep j) i * M k i := by
    unfold diagonalCube
    simp only [mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    rw [hs i (c.rep j)]
    ring
  simp_rw [← he, size, sum_mul]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun i _ => ?_
  simpa [ite_mul] using c.diagonal i

omit [Fintype J] in
theorem Rows.weighted (w : J → ℝ) (i : I) :
    (∑ k, M i k * w (c.cls k)) =
      ∑ k, M (c.rep (c.cls i)) k * w (c.cls k) := by
  symm
  rw [← Equiv.sum_comp (c.move i), ← c.hit]
  simp only [c.keep, c.same]

omit [Fintype J] in
theorem Rows.schur (w : J → ℝ) (z : I → ℝ) (L : ℝ)
    (hw : ∀ j, 0 < w j) (hs : ∀ i j, M i j = M j i)
    (hr : ∀ j, ∑ i, M (c.rep j) i * w (c.cls i) ≤ L * w j)
    (A : I → I → ℝ) (h : ∀ i j, |A i j| ≤ M i j) :
    (∑ i, ∑ k, A i k * (z i * z k)) ≤ L * ∑ i, (z i)^2 := by
  have hp (i k : I) := (abs_nonneg _).trans (h i k)
  have hh := MixedPlane.weighted_rows M (fun i => w (c.cls i)) (fun i => |z i|)
    L (fun i => hw (c.cls i)) hp hs (fun i => (c.weighted w i).le.trans (hr (c.cls i)))
  simp only [sq_abs] at hh
  refine le_trans ?_ hh
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h i k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end TruthMines.Core.MeasureTheory.GaugeTheory.GramOrbit
