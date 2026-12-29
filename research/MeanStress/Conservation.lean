import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar checks in the elliptic comparison and the angular period test. -/
namespace MeanStress

/-- A finite-dimensional addition makes a Garding estimate positive. -/
theorem correct {c d h l r v : ℝ} (a : c*h-d*(l+r) ≤ v)
    (b : d*r ≤ c*h/2) : c*h/2 ≤ v+d*l := by linarith

/-- Cubic remainder after elliptic comparison. -/
theorem compare {M E δ : ℝ} (s : 0 ≤ δ) (a : δ ≤ 1/4)
    (b : M^2 ≤ δ*(M^2+M*E+E^2)) : M^2 ≤ 3*δ*E^2 := by
  have h := mul_nonneg s (sq_nonneg (M-E))
  have k := mul_le_mul_of_nonneg_right a (sq_nonneg M)
  linarith only [h,k,b,sq_nonneg M]

/-- The term linear in the perturbation is exchanged for a test variation. -/
theorem bianchi {a b c d e : ℝ}
    (first : b+c = 0) (zero : a = 0) (expansion : d = a+b+e) :
    d = e-c := by linarith

/-- Trace of the orbit current, in a reference splitting. -/
theorem trace {b v t : ℝ} (a : b+v = 0) (p : t = -2*v) : t = 2*b := by
  linarith

/-- Positivity controls the off-diagonal entries in a zero row. -/
theorem row {u v : ℝ} (zero : u^2 ≤ 0*v) : u = 0 := by
  nlinarith [sq_nonneg u]

/-- Independent forces of a common strict sign exclude both lines. -/
theorem force {a b m n : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (bal : m*a+n*b = 0) : m = 0 ∧ n = 0 := by
  have m' := mul_nonneg hm ha.le
  have n' := mul_nonneg hn hb.le
  have p : m*a = 0 := by linarith
  have q : n*b = 0 := by linarith
  exact ⟨(mul_eq_zero.mp p).resolve_right ha.ne',
         (mul_eq_zero.mp q).resolve_right hb.ne'⟩

end MeanStress
