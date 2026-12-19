import Mathlib

/-!
An exact algebraic certificate for the projective model in
the zero-normal K4 note. The geometric reduction from the
leading force equations to these displayed rows is separate.
-/

namespace ZeroNormalK4Projective

theorem reciprocalSum
    (t a b c s0 s1 s2 s3 q r h d0 d1 d2 d3 : ℂ)
    (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) (hs3 : s3 ≠ 0)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hA0 : s2 + t * s3 = 0)
    (hB0 : s1 + s2 + s3 = 0)
    (hA1 : -s0 + a * s2 + b / t * s3 = 0)
    (hB1 : a * s2 + b / t ^ 2 * s3 = 0)
    (hB2 : -a * s1 + c / (t - 1) ^ 2 * s3 = 0)
    (hq0 : q = s0 ^ 2 * d0)
    (hq1 : h = s1 ^ 2 * d1)
    (hq2 : q + r + h = s2 ^ 2 * d2)
    (hq3 : q * t ^ 2 + r * t + h = s3 ^ 2 * d3) :
    d0 + d1 + d2 + d3 = 0 := by
  have hs2 : s2 = -t * s3 := by linear_combination hA0
  have hs1 : s1 = (t - 1) * s3 := by linear_combination hB0 - hA0
  have hbt : b = a * t ^ 3 := by
    field_simp [ht] at hB1
    rw [hs2] at hB1
    have hx : (b - a * t ^ 3) * s3 = 0 := by linear_combination hB1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hs3)
  have hct : c = a * (t - 1) ^ 3 := by
    field_simp [ht1] at hB2
    rw [hs1] at hB2
    have hx : (c - a * (t - 1) ^ 3) * s3 = 0 := by linear_combination hB2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hs3)
  have h6 : t ^ 6 = 1 := by
    calc
      t ^ 6 = (a * t ^ 3) ^ 2 := by rw [mul_pow, ha, one_mul]; ring
      _ = b ^ 2 := by rw [hbt]
      _ = 1 := hb
  have h61 : (t - 1) ^ 6 = 1 := by
    calc
      (t - 1) ^ 6 = (a * (t - 1) ^ 3) ^ 2 := by rw [mul_pow, ha, one_mul]; ring
      _ = c ^ 2 := by rw [hct]
      _ = 1 := hc
  have hp' : (42 : ℂ) * (t ^ 2 - t + 1) = 0 := by
    linear_combination (10*t^3-45*t^2+72*t-42)*h6 +
      (-10*t^3-15*t^2-12*t-5)*h61
  have hp : t ^ 2 - t + 1 = 0 :=
    (mul_eq_zero.mp hp').resolve_left (by norm_num)
  have hs0 : s0 = -a * s3 := by
    field_simp [ht] at hA1
    rw [hs2,hbt] at hA1
    have hx : (s0 + a * s3) * t = 0 :=
      by linear_combination -hA1 + (a*s3*t)*hp
    linear_combination (mul_eq_zero.mp hx).resolve_right ht
  have h0 : s0 ^ 2 = s3 ^ 2 := by rw [hs0, mul_pow, neg_sq, ha, one_mul]
  have ht3 : t ^ 3 = -1 := by linear_combination (t+1)*hp
  have ht13 : (t-1) ^ 3 = 1 := by linear_combination (t-2)*hp
  have hp0 : t ^ 2 - t = -1 := by linear_combination hp
  have h1 : (1-t)*s1^2 = -s3^2 := by
    rw [hs1,mul_pow]
    linear_combination -s3^2*ht13
  have h2 : t*s2^2 = -s3^2 := by
    rw [hs2,mul_pow,neg_sq]
    linear_combination s3^2*ht3
  have hh : s3^2*d3 = (t^2-t)*(s0^2*d0)+(1-t)*(s1^2*d1)+t*(s2^2*d2) := by
    linear_combination (t^2-t)*hq0 + (1-t)*hq1 + t*hq2 - hq3
  rw [hp0,h0] at hh
  have hz : s3^2*(d0+d1+d2+d3)=0 := by
    linear_combination hh + d1*h1 + d2*h2
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hs3)

theorem noPositiveReciprocalSum (m0 m1 m2 m3 : ℝ)
    (h0 : 0 < m0) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3) :
    ((1 / m0^2 + 1 / m1^2 + 1 / m2^2 + 1 / m3^2 : ℝ) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  positivity

end ZeroNormalK4Projective
