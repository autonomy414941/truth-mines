import Mathlib

/-! Two algebraic checks used in the fixed-cross-distance exclusion.
The Dixon classification and the Laurent-model derivation are external
to these lemmas. -/
namespace FixedBipartiteDistances

theorem three_square_root_jets (u v w a b c : ℝ)
    (huv : u ≠ v) (huw : u ≠ w)
    (h0 : a + b + c = 0) (h1 : a*u + b*v + c*w = 0)
    (h2 : a*u^2 + b*v^2 + c*w^2 = 0) : a = 0 := by
  have h : a * (u-v) * (u-w) = 0 := by
    linear_combination h2 - (v+w)*h1 + v*w*h0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (sub_ne_zero.mpr huw))).resolve_right (sub_ne_zero.mpr huv)

theorem no_two_residue_cancellation (a b ratio : ℝ) (x y : ℂ)
    (ha : 0 < a) (hb : 0 < b) (hr : ratio < 0) (hx : x ≠ 0)
    (hmet : y^2 = (ratio : ℂ) * x^2) :
    (a : ℂ)*y + (b : ℂ)*x ≠ 0 := by
  intro he
  have hh : ((a^2 * ratio - b^2 : ℝ) : ℂ) * x^2 = 0 := by
    push_cast
    linear_combination (a : ℂ)^2 * (-hmet) +
      ((a : ℂ)*y - (b : ℂ)*x) * he
  have hz := (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hx)
  have hneg : a^2 * ratio - b^2 < 0 :=
    sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg (sq_pos_of_pos ha) hr) (sq_pos_of_pos hb))
  exact (ne_of_lt hneg) (Complex.ofReal_eq_zero.mp hz)

end FixedBipartiteDistances
