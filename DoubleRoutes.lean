module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Directed chord prices through four plane changes

All variables denote nonnegative norms except the abstract sum of
squares on the left, which may also omit variables. The statement only
uses squares of sums and therefore assumes no separate sign conditions.
The geometric estimates supplying these inequalities are external.
The arithmetic includes moving intermediate links with their actual
multiplicities. All bounds are on the cover before periodic folding.
-/
@[expose] public section
namespace DoubleRoutes
set_option maxHeartbeats 4000000

private theorem young (x s k c : ℝ) (hc : 0 < c) :
    2*(k*x)*s ≤ c*x^2 + k^2/c*s^2 := by
  field_simp
  nlinarith only [sq_nonneg (c*x-k*s)]

private theorem c2 (x0 x1 k0 k1 c0 c1 : ℝ)
    (h0 : 0 < c0) (h1 : 0 < c1)
    (h : k0^2/c0 + k1^2/c1 ≤ 1) :
    (k0*x0 + k1*x1)^2 ≤ c0*x0^2 + c1*x1^2 := by
  let s := k0*x0 + k1*x1
  have a : 2*s*s ≤ c0*x0^2 + c1*x1^2 + (k0^2/c0 + k1^2/c1)*s^2 := by
    rw [show 2*s*s = 2*(k0*x0)*s + 2*(k1*x1)*s by dsimp [s]; ring]
    linarith only [young x0 s k0 c0 h0, young x1 s k1 c1 h1]
  change s^2 ≤ _
  linarith only [a, mul_le_mul_of_nonneg_right h (sq_nonneg s)]

private theorem c3 (x0 x1 x2 k0 k1 k2 c0 c1 c2 : ℝ)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2)
    (h : k0^2/c0 + k1^2/c1 + k2^2/c2 ≤ 1) :
    (k0*x0 + k1*x1 + k2*x2)^2 ≤ c0*x0^2 + c1*x1^2 + c2*x2^2 := by
  let s := k0*x0 + k1*x1 + k2*x2
  have a : 2*s*s ≤ c0*x0^2 + c1*x1^2 + c2*x2^2 + (k0^2/c0 + k1^2/c1 + k2^2/c2)*s^2 := by
    rw [show 2*s*s = 2*(k0*x0)*s + 2*(k1*x1)*s + 2*(k2*x2)*s by dsimp [s]; ring]
    linarith only [young x0 s k0 c0 h0, young x1 s k1 c1 h1, young x2 s k2 c2 h2]
  change s^2 ≤ _
  linarith only [a, mul_le_mul_of_nonneg_right h (sq_nonneg s)]

private theorem c4 (x0 x1 x2 x3 k0 k1 k2 k3 c0 c1 c2 c3 : ℝ)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3)
    (h : k0^2/c0 + k1^2/c1 + k2^2/c2 + k3^2/c3 ≤ 1) :
    (k0*x0 + k1*x1 + k2*x2 + k3*x3)^2 ≤ c0*x0^2 + c1*x1^2 + c2*x2^2 + c3*x3^2 := by
  let s := k0*x0 + k1*x1 + k2*x2 + k3*x3
  have a : 2*s*s ≤ c0*x0^2 + c1*x1^2 + c2*x2^2 + c3*x3^2 + (k0^2/c0 + k1^2/c1 + k2^2/c2 + k3^2/c3)*s^2 := by
    rw [show 2*s*s = 2*(k0*x0)*s + 2*(k1*x1)*s + 2*(k2*x2)*s + 2*(k3*x3)*s by dsimp [s]; ring]
    linarith only [young x0 s k0 c0 h0, young x1 s k1 c1 h1, young x2 s k2 c2 h2, young x3 s k3 c3 h3]
  change s^2 ≤ _
  linarith only [a, mul_le_mul_of_nonneg_right h (sq_nonneg s)]

private theorem c8 (x0 x1 x2 x3 x4 x5 x6 x7 k0 k1 k2 k3 k4 k5 k6 k7 c0 c1 c2 c3 c4 c5 c6 c7 : ℝ)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) (h4 : 0 < c4) (h5 : 0 < c5) (h6 : 0 < c6) (h7 : 0 < c7)
    (h : k0^2/c0 + k1^2/c1 + k2^2/c2 + k3^2/c3 + k4^2/c4 + k5^2/c5 + k6^2/c6 + k7^2/c7 ≤ 1) :
    (k0*x0 + k1*x1 + k2*x2 + k3*x3 + k4*x4 + k5*x5 + k6*x6 + k7*x7)^2 ≤ c0*x0^2 + c1*x1^2 + c2*x2^2 + c3*x3^2 + c4*x4^2 + c5*x5^2 + c6*x6^2 + c7*x7^2 := by
  let s := k0*x0 + k1*x1 + k2*x2 + k3*x3 + k4*x4 + k5*x5 + k6*x6 + k7*x7
  have a : 2*s*s ≤ c0*x0^2 + c1*x1^2 + c2*x2^2 + c3*x3^2 + c4*x4^2 + c5*x5^2 + c6*x6^2 + c7*x7^2 + (k0^2/c0 + k1^2/c1 + k2^2/c2 + k3^2/c3 + k4^2/c4 + k5^2/c5 + k6^2/c6 + k7^2/c7)*s^2 := by
    rw [show 2*s*s = 2*(k0*x0)*s + 2*(k1*x1)*s + 2*(k2*x2)*s + 2*(k3*x3)*s + 2*(k4*x4)*s + 2*(k5*x5)*s + 2*(k6*x6)*s + 2*(k7*x7)*s by dsimp [s]; ring]
    linarith only [young x0 s k0 c0 h0, young x1 s k1 c1 h1, young x2 s k2 c2 h2, young x3 s k3 c3 h3, young x4 s k4 c4 h4, young x5 s k5 c5 h5, young x6 s k6 c6 h6, young x7 s k7 c7 h7]
  change s^2 ≤ _
  linarith only [a, mul_le_mul_of_nonneg_right h (sq_nonneg s)]

theorem global {u v r s t y bp bo bq cp co cq w : ℝ}
    {pt oy p o qs b a z d hu hv mx mw pp oo mo qq dg gg ee m j q0 p0 dt g0 e0 : ℝ}
    (hpt : pt^2 ≤ (1*t + 1*w)^2)
    (hoy : oy^2 ≤ (1*y + 1*w)^2)
    (hp : p^2 ≤ 2*bp^2 + 1.5*pt^2)
    (ho : o^2 ≤ 2*bo^2 + 1.5*oy^2)
    (hqs : qs^2 ≤ (1*s + 2*o + 1*w)^2)
    (hb : b^2 ≤ 2*bq^2 + 1.5*qs^2)
    (ha : a^2 ≤ 1*bq^2 + 1*qs^2)
    (hz : z^2 ≤ 1*bp^2 + 1*pt^2)
    (hd : d^2 ≤ 1*bo^2 + 1*oy^2)
    (hhu : hu^2 ≤ (1.415*u + 2.83*a + 1*w)^2)
    (hhv : hv^2 ≤ (1.415*v + 2.83*z + 4*d + 1*w)^2)
    (hmx : mx^2 ≤ (1*r + 1*s + 1*t + 1*y + 2*a + 2*z + 2*d + 1*w)^2)
    (hmw : mw^2 ≤ (1*mx + 1*w)^2)
    (hpp : pp^2 ≤ 9*cp^2 + 1.032*mw^2)
    (hoo : oo^2 ≤ 9*co^2 + 1.032*mw^2)
    (hmo : mo^2 ≤ (1*mx + 2*oo + 1*w)^2)
    (hqq : qq^2 ≤ 9*cq^2 + 1.032*mo^2)
    (hdg : dg^2 ≤ (1*hu + 2*qq)^2)
    (hgg : gg^2 ≤ 0.5*dg^2)
    (hee : ee^2 ≤ (0.708*hv + 1*oo + 2*pp)^2)
    (hm : m^2 ≤ 1*qq^2 + 1*gg^2)
    (hj : j^2 ≤ 1*pp^2 + 1*oo^2 + 1*ee^2)
    (hq0 : q0^2 ≤ (1*b + 1.415*m)^2)
    (hp0 : p0^2 ≤ (1*p + 1.415*j)^2)
    (hdt : dt^2 ≤ (1*u + 2*q0)^2)
    (hg0 : g0^2 ≤ 0.5*dt^2)
    (he0 : e0^2 ≤ (0.708*v + 1*o + 2*p0)^2)
    : m^2 + j^2 + q0^2 + p0^2 + o^2 + g0^2 + e0^2 ≤
      35000*(u^2 + v^2 + r^2 + s^2 + t^2 + y^2 + bp^2 + bo^2 + bq^2 + cp^2 + co^2 + cq^2) + 40000000*w^2 := by
  have apt := hpt.trans (c2 t w 1 1 1.00312 322.1139
      (by norm_num) (by norm_num) (by norm_num))
  have aoy := hoy.trans (c2 y w 1 1 1.00191 526.21797
      (by norm_num) (by norm_num) (by norm_num))
  have aqs := hqs.trans (c3 s o w 1 2 1 8.49063 4.5359 2715.24289
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have ahu := hhu.trans (c3 u a w 1.415 2.83 1 914.36238 8.02753 7702.00731
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have ahv := hhv.trans (c4 v z d w 1.415 2.83 4 1 520.14379 39.32347 20.1954 4475.85534
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have amx := hmx.trans (c8 r s t y a z d w 1 1 1 1 2 2 2 1 93.58543 28.49416 28.37695 17.34943 6.71191 56.57754 20.55754 9112.23219
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have amw := hmw.trans (c2 mx w 1 1 1.00011 9113.23438
      (by norm_num) (by norm_num) (by norm_num))
  have amo := hmo.trans (c3 mx oo w 1 2 1 3.03209 5.96875 27629.03264
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have adg := hdg.trans (c2 hu qq 1 2 8.2884 4.54882
      (by norm_num) (by norm_num) (by norm_num))
  have aee := hee.trans (c3 hv oo pp 0.708 1 2 4.89457 3.3423 6.68459
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have aq0 := hq0.trans (c2 b m 1 1.415 23.61733 2.09076
      (by norm_num) (by norm_num) (by norm_num))
  have ap0 := hp0.trans (c2 p j 1 1.415 121.50937 2.01884
      (by norm_num) (by norm_num) (by norm_num))
  have adt := hdt.trans (c2 u q0 1 2 13179.74736 4.00031
      (by norm_num) (by norm_num) (by norm_num))
  have ae0 := he0.trans (c3 v o p0 0.708 1 2 5644.80049 81.08653 4.05032
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith only [apt, aoy, hp, ho, aqs, hb, ha, hz, hd, ahu, ahv, amx, amw, hpp, hoo, amo, hqq, adg, hgg, aee, hm, hj, aq0, ap0, adt, hg0, ae0,
    sq_nonneg u, sq_nonneg v, sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg y, sq_nonneg bp, sq_nonneg bo, sq_nonneg bq, sq_nonneg cp, sq_nonneg co, sq_nonneg cq, sq_nonneg w]

end DoubleRoutes

