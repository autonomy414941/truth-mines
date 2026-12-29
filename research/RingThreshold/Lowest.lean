import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Vacuum trace, oscillator bounds and the first angular crossing. -/
namespace RingThreshold

theorem trace {x y c d ω : ℝ} (vac : 2*x^2+2*y^2=c^2+d^2)
    (rot : 4*ω^2=c^2+d^2) : x^2+y^2=2*ω^2 := by linarith

theorem bound {x y ω : ℝ} (h : x^2+y^2=2*ω^2) (hw : 0 < ω) :
    x+y ≤ 2*ω := by
  have hs : (x+y)^2 ≤ (2*ω)^2 := by nlinarith [sq_nonneg (x-y)]
  by_contra! a
  have b : 0 < (x+y-2*ω)*(x+y+2*ω) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem earlier {x y ω D : ℝ} (h : x^2+y^2=2*ω^2)
    (hw : 0 < ω) (hd : 0 < D) : 0 < (4*ω-x-y)/D :=
  div_pos (by linarith [bound h hw]) hd

theorem ground {x y ω D m t n₁ n₂ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < ω) (hd : 0 < D)
    (hn : 0 ≤ n₁) (hj : 0 ≤ n₂) (hm : -4 ≤ m)
    (zero : (2*n₁+1)*x+(2*n₂+1)*y+D*t+m*ω=0) :
    t ≤ (4*ω-x-y)/D ∧
      (t = (4*ω-x-y)/D → n₁=0 ∧ n₂=0 ∧ m= -4) := by
  have a := mul_nonneg hn hx.le
  have b := mul_nonneg hj hy.le
  have c := mul_nonneg (show 0 ≤ m+4 by linarith) hw.le
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith
  · intro e
    rw [eq_div_iff hd.ne'] at e
    have ha : n₁*x = 0 := by nlinarith
    have hb : n₂*y = 0 := by nlinarith
    have hc : (m+4)*ω = 0 := by nlinarith
    exact ⟨(mul_eq_zero.mp ha).resolve_right hx.ne',
           (mul_eq_zero.mp hb).resolve_right hy.ne',
           by linarith [(mul_eq_zero.mp hc).resolve_right hw.ne']⟩

theorem harmonic {m t a : ℝ} (h : 0 < a) (d : 3*a/4 ≤ t)
    (hm : 2 ≤ m) : 5*a/4 < m*t := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ t by linarith)]

theorem square {b d t : ℝ} (h : 0 < b) (s : b*d = t) :
    b*d^2 = t^2/b := by
  rw [← s]
  field_simp

theorem absorb {e x C : ℝ} (h : x ≤ C*e+C*e*x)
    (a : 0 ≤ x) (b : C*e ≤ 1/2) : x ≤ 2*C*e := by
  nlinarith [mul_le_mul_of_nonneg_right b a]

end RingThreshold
