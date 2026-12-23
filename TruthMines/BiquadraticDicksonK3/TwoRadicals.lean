module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Independence from two square classes

The same degree argument is used twice. The correspondence eigenvalues
generate a degree-four real field, and a power of a tensor eigenvalue at
the first comparison prime generates a degree-four local field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K L : Type*} [Field K] [Field L] {A B : K} {x y : L}

private theorem one_radical (i : K →+* L) (hA : ¬IsSquare A) (hx : x^2 = i A)
    {a b : K} (h : i a + i b * x = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simpa [map_eq_zero_iff i i.injective] using h
  have hi : i b ≠ 0 := fun e => hb (i.injective (by rw [e, map_zero]))
  have he : x = i (-a / b) := by
    rw [map_div₀, map_neg, eq_div_iff hi]
    linear_combination h
  exact False.elim (hA ⟨-a/b, i.injective (by rw [map_mul, ← he, ← sq, hx])⟩)

variable [CharZero K]

private theorem not_linear (i : K →+* L) (hA : ¬IsSquare A) (hB : ¬IsSquare B)
    (hAB : ¬IsSquare (A*B)) (hx : x^2 = i A) (hy : y^2 = i B) (a b : K) :
    y ≠ i a + i b * x := by
  intro he
  have h : i (a^2 + A*b^2 - B) + i (2*a*b) * x = 0 := by
    rw [he] at hy
    simp only [map_pow, map_sub, map_add, map_mul, map_ofNat]
    linear_combination hy - i b ^ 2 * hx
  obtain ⟨hc,hab⟩ := one_radical i hA hx h
  rcases mul_eq_zero.mp hab with ha | hb
  · have h₀ := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    rw [h₀] at hc
    exact hAB ⟨A*b, by linear_combination -A*hc⟩
  · rw [hb] at hc
    exact hB ⟨a, by linear_combination -hc⟩

theorem four_over (i : K →+* L) (hA : ¬IsSquare A) (hB : ¬IsSquare B)
    (hAB : ¬IsSquare (A*B)) (hx : x^2 = i A) (hy : y^2 = i B)
    {a b c d : K} (h : i a + i b*x + (i c + i d*x)*y = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_cases he : i c + i d * x = 0
  · obtain ⟨rfl,rfl⟩ := one_radical i hA hx he
    rw [he, zero_mul, add_zero] at h
    exact ⟨(one_radical i hA hx h).1, (one_radical i hA hx h).2, rfl, rfl⟩
  have hn : i (c^2 - A*d^2) ≠ 0 := by
    have hm : i c - i d * x ≠ 0 := by
      intro hz
      have ha : i c + i (-d)*x = 0 := by rw [map_neg, neg_mul, ← sub_eq_add_neg, hz]
      obtain ⟨hc,hd⟩ := one_radical i hA hx ha
      exact he (by simp [hc, neg_eq_zero.mp hd])
    have eq : i (c^2-A*d^2) = (i c+i d*x)*(i c-i d*x) := by
      simp only [map_pow, map_sub, map_mul]
      linear_combination i d ^ 2 * hx
    rw [eq]
    exact mul_ne_zero he hm
  exfalso
  apply not_linear i hA hB hAB hx hy ((A*b*d - a*c)/(c^2 - A*d^2))
    ((a*d-b*c)/(c^2 - A*d^2))
  rw [map_div₀, map_div₀]
  field_simp
  simp only [map_pow, map_sub, map_mul]
  linear_combination (i c - i d*x)*h + (i b*i d + i d^2*y)*hx


end TruthMines.BiquadraticDicksonK3
