import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar parts of the local constraint and compactness estimates. -/
namespace LocalCharges

/-- The integrated momentum term, using the stationary evolution
equation, changes the sign of the extrinsic-curvature part. -/
theorem stationary (N R K L : ℝ) :
    N*(R+L-K)-(-2*N)*(K-L) = N*(R+K-L) := by ring

/-- A timelike lapse-shift pair controls both parts of the energy. -/
theorem coercive {a b c p d z : ℝ} (hb : 0 ≤ b) (hc : c ≤ a-b)
    (bound : -(b*p*d) ≤ z) :
    c*(p^2+d^2/4) ≤ a*(p^2+d^2/4)+z := by
  have hpd : 0 ≤ p^2+d^2/4 := by nlinarith [sq_nonneg p, sq_nonneg d]
  have h := mul_le_mul_of_nonneg_right hc hpd
  have w := mul_nonneg hb (sq_nonneg (p-d/2))
  linarith only [h, w, bound]

/-- A variable multiple of the stationary vector can enter the
quadratic term with its own error bound. -/
theorem pencil {p q t I e : ℝ} (pair : I ≤ -q + e) (small : t ≤ e)
    (sign : p ≤ q+t) : p+I ≤ 2*e := by
  linarith only [pair, small, sign]

/-- The existence of a nonzero limiting normalized metric follows
without an a priori uniform first derivative bound. -/
theorem normalize {C L E J : ℝ} (hl : 0 ≤ L) (hc : 0 ≤ C)
    (he : 0 ≤ E) (hj : 0 ≤ J) (hne : 0 < E^2+J)
    (h : E^2+J ≤ C*L*E) :
    0 < L ∧ E ≤ C*L ∧ J ≤ C^2*L^2 := by
  have pos := lt_of_lt_of_le hne h
  have e : 0 < E := by
    rcases he.eq_or_lt with h' | h'
    · rw [← h',mul_zero] at pos
      exact False.elim ((lt_irrefl _) pos)
    · exact h'
  have l : 0 < L := by
    rcases hl.eq_or_lt with h' | h'
    · rw [← h',mul_zero,zero_mul] at pos
      exact False.elim ((lt_irrefl _) pos)
    · exact h'
  have r : E ≤ C*L := by
    apply le_of_mul_le_mul_right _ e
    linarith only [h,hj]
  have z := mul_le_mul_of_nonneg_left r (mul_nonneg hc hl)
  exact ⟨l,r,by linarith only [h,z,sq_nonneg E]⟩

/-- The skew part of the prolonged system, with cyclic permutations
of the three index positions. -/
theorem prolong (x y z : ℝ) :
    ((x+y)-(y+z)+(z+x))/2 = x := by ring

/-- Test used in the ring application with negative denominator. -/
theorem ringSign {a b : ℝ} (hb : b < 0) (ha : 0 < a+b/500) :
    a/b < -(1/500) := by
  rw [div_lt_iff_of_neg hb]
  linarith only [ha]

end LocalCharges
