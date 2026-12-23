module

public import TruthMines.OddTrace.Cycles

/-!
# The characters on differentials

The two rotations seen by the regular form have exponents two and
three. The square of the difference of their values is the negative
of a totally positive element of norm five.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Characters

variable {k : Type*} [Field k] [CharZero k] {ζ : k} (h : IsPrimitiveRoot ζ 5)

def alpha (ζ : k) := ζ^3 + ζ^2
def beta (ζ : k) := ζ^3 - ζ^2

include h

omit [CharZero k] in
theorem fifth_sum : ζ^4 + ζ^3 + ζ^2 + ζ + 1 = 0 := by
  have he : ζ ≠ 1 := by
    intro e
    have h' := (h.pow_eq_one_iff_dvd 1).mp (by rw [pow_one,e])
    norm_num at h'
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  rw [mul_zero]
  linear_combination h.pow_eq_one

theorem reciprocal : (ζ⁻¹)^3 = ζ^2 ∧ (ζ⁻¹)^2 = ζ^3 := by
  have hz := fifth_ne h.pow_eq_one
  constructor <;> field_simp <;> linear_combination -h.pow_eq_one

omit [CharZero k] in
theorem alpha_sq : alpha ζ ^ 2 + alpha ζ = 1 := by
  unfold alpha
  linear_combination (ζ+2)*h.pow_eq_one + fifth_sum h

omit [CharZero k] in
theorem beta_sq : -(beta ζ ^ 2) = 3 + alpha ζ := by
  unfold alpha beta
  linear_combination (2-ζ)*h.pow_eq_one - fifth_sum h

omit [CharZero k] in
theorem norm : (3+alpha ζ)*(2-alpha ζ) = 5 := by
  linear_combination -alpha_sq h

theorem beta_ne : beta ζ ≠ 0 := by
  intro e
  have he := norm h
  rw [← beta_sq h,e] at he
  norm_num at he

omit [CharZero k] in
theorem real_quadratic : (2 * alpha ζ + 1)^2 = 5 := by
  linear_combination 4 * alpha_sq h

end Characters

end Twist

end

end TruthMines.OddTrace
