module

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

private theorem rational_pair {x : K} (hx : x ^ 2 = 2) {a b : ℚ}
    (h : (a : K) + (b : K) * x = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simpa [hb] using h
  have ht : x = ((-a / b : ℚ) : K) := by
    push_cast
    apply (eq_div_iff (by exact_mod_cast hb : (b : K) ≠ 0)).mpr
    linear_combination h
  apply False.elim
  apply between_squares 2 1 (by decide) (by decide)
  rw [isSquare_iff_exists_sq]
  refine ⟨-a / b, Rat.cast_injective (α := K) ?_⟩
  rw [Rat.cast_pow, ← ht, hx]
  norm_num

private theorem independent_radicals {x y : K} (hx : x ^ 2 = 2) (hy : y ^ 2 = 5)
    (a b : ℚ) : y ≠ a + (b : K) * x := by
  intro he
  have h : ((a ^ 2 + 2 * b ^ 2 - 5 : ℚ) : K) + ((2 * a * b : ℚ) : K) * x = 0 := by
    rw [he] at hy
    push_cast
    linear_combination hy - (b : K) ^ 2 * hx
  obtain ⟨hc, hab⟩ := rational_pair hx h
  rcases mul_eq_zero.mp hab with ha|hb
  · have h₀ := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    rw [h₀] at hc
    apply between_squares 10 3 (by decide) (by decide)
    rw [isSquare_iff_exists_sq]
    refine ⟨2 * b, ?_⟩
    norm_num
    linear_combination -2 * hc
  · rw [hb] at hc
    apply between_squares 5 2 (by decide) (by decide)
    rw [isSquare_iff_exists_sq]
    refine ⟨a, ?_⟩
    norm_num
    linear_combination -hc

theorem four_scalars {x y : K} (hx : x ^ 2 = 2) (hy : y ^ 2 = 5) {a b c d : ℚ}
    (h : (a : K) + (b : K) * x + ((c : K) + (d : K) * x) * y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases he : (c : K) + (d : K) * x = 0
  · obtain ⟨rfl, rfl⟩ := rational_pair hx he
    rw [he, zero_mul, add_zero] at h
    exact ⟨(rational_pair hx h).1, (rational_pair hx h).2, rfl, rfl⟩
  have hn : (c : K) ^ 2 - 2 * (d : K) ^ 2 ≠ 0 := by
    have hd : (c : K) - (d : K) * x ≠ 0 := by
      intro hz
      have hm : (c : K) + ((-d : ℚ) : K) * x = 0 := by
        rw [Rat.cast_neg, neg_mul, ← sub_eq_add_neg]
        exact hz
      have hs := rational_pair hx hm
      apply he
      simp [hs.1, neg_eq_zero.mp hs.2]
    have eq : (c : K) ^ 2 - 2 * (d : K) ^ 2 =
        ((c : K) + (d : K) * x) * ((c : K) - (d : K) * x) := by
      linear_combination (d : K) ^ 2 * hx
    rw [eq]
    exact mul_ne_zero he hd
  exfalso
  apply independent_radicals hx hy ((2 * b * d - a * c) / (c ^ 2 - 2 * d ^ 2))
    ((a * d - b * c) / (c ^ 2 - 2 * d ^ 2))
  push_cast
  field_simp
  linear_combination ((c : K) - (d : K) * x) * h +
    ((b : K) * d + (d : K) ^ 2 * y) * hx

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
