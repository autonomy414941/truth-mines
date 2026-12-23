module

public import TruthMines.BiquadraticDicksonK3.TwoRadicals
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The biquadratic field distinguished by the two traces

Prove independence of the four scalars over the rationals in any
characteristic-zero realization. Thus the two eigenvalues detect
four rationally independent correspondences on the volume form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K : Type*} [Field K] [CharZero K]

private theorem between_squares (n m : ℕ) (h : m ^ 2 < n) (g : n < (m + 1) ^ 2) :
    ¬IsSquare (n : ℚ) := by
  rw [Rat.isSquare_natCast_iff, isSquare_iff_exists_sq]
  rintro ⟨x, eq⟩
  rw [eq] at h g
  rcases le_or_gt x m with e|e
  · exact h.not_ge (Nat.pow_le_pow_left e _)
  · exact g.not_ge (Nat.pow_le_pow_left e _)

theorem four_scalars {x y : K} (hx : x ^ 2 = 2) (hy : y ^ 2 = 5) {a b c d : ℚ}
    (h : (a : K) + (b : K) * x + ((c : K) + (d : K) * x) * y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hA := between_squares 2 1 (by decide) (by decide)
  have hB := between_squares 5 2 (by decide) (by decide)
  have hAB : ¬IsSquare ((2:ℚ)*5) := by
    simpa only [show (2:ℚ)*5 = (↑(10 : ℕ):ℚ) by norm_num] using
      between_squares 10 3 (by decide) (by decide)
  apply four_over (algebraMap ℚ K) hA hB hAB (x := x) (y := y)
  · simpa using hx
  · simpa using hy
  · exact h

theorem biquadratic_independent {x y : K} (hx : x ^ 2 = 2) (hy : y ^ 2 = 5) :
    LinearIndependent ℚ ![(1 : K), x, y, x * y] := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  have e := four_scalars hx hy (a := g 0) (b := g 1) (c := g 2) (d := g 3) (by
    simp [Fin.sum_univ_four, Rat.smul_def] at h
    linear_combination h)
  intro j
  fin_cases j
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2


end TruthMines.BiquadraticDicksonK3
