module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Simultaneous strong near support and weak global support

Upper-case variables in a route denote square roots of sums with
the individual half squared chords clipped before summing.
For O,P,R the clipping level is 9e-4. For Q,G,E it is 1e-4.
Face variables f,u,v are charged only once.
-/
@[expose] public section
namespace FusionClip

theorem pin {L T : ℝ} (h0 : 0 ≤ L) (h4 : L ≤ 4)
    (ht : T ≤ L) (ht' : T ≤ 0.0018) :
    0.49*L+1.45*T ≤ 2-(max 0 (2-L))^2/2 := by
  rcases le_total 0 (2-L) with h|h
  · rw [max_eq_right h]
    by_cases hc : L ≤ 0.12
    · nlinarith
    · nlinarith
  · rw [max_eq_left h]
    linarith

theorem pair {L T R c : ℝ} (h0 : 0 ≤ L) (h4 : L ≤ 4) (hc : 0.98 ≤ c)
    (ht : T ≤ L) (ht' : T ≤ 0.0002)
    (rel : R ≤ 2-(2-L)^2/2) :
    0.082*L+0.35*T-0.085*R-0.14*min R 0.0009 ≤
      c*(2-(max 0 (2-L))^2/2-R) := by
  have hx : 0 ≤ 2-(max 0 (2-L))^2/2-R := by
    rcases le_total 0 (2-L) with h|h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (2-L)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hx)
  rcases le_total 0.0009 R with h|h
  · rw [min_eq_right h]
    rcases le_total 0 (2-L) with k|k
    · rw [max_eq_right k]
      nlinarith
    · rw [max_eq_left k]
      linarith [sq_nonneg (0.895*(2-L)+0.082)]
  · rw [min_eq_left h]
    by_cases hs : L ≤ 0.02
    · rw [max_eq_right (show 0 ≤ 2-L by linarith)]
      nlinarith
    · have hf : 0.5*L ≤ 2-(max 0 (2-L))^2/2 := by
        rcases le_total 0 (2-L) with k|k
        · rw [max_eq_right k]
          nlinarith
        · rw [max_eq_left k]
          linarith
      linarith

structure Routes (p o q e g r P O Q E G R f u v : ℝ) : Prop where
  r1 : r^2 ≤ (f+2*o+0.0056*q)^2
  r2 : R^2 ≤ (f+2*O+0.0056*q)^2
  g1 : 2*g^2 ≤ (u+2*q)^2
  g2 : 2*G^2 ≤ (u+2*Q)^2
  e1 : e^2 ≤ (0.71*v+o+2*p)^2
  e2 : E^2 ≤ (0.71*v+O+2*P)^2

private theorem c3 (x y z a b c j k l : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hn : j^2/a + k^2/b + l^2/c ≤ 1) :
    (j*x+k*y+l*z)^2 ≤ a*x^2 + b*y^2 + c*z^2 := by
  let s := j*x+k*y+l*z
  have h (u t d : ℝ) (hd : 0 < d) :
      2*(t*u)*s ≤ d*u^2 + t^2/d*s^2 := by
    field_simp
    nlinarith only [sq_nonneg (d*u-t*s)]
  have he : 2*s*s ≤ a*x^2+b*y^2+c*z^2+(j^2/a+k^2/b+l^2/c)*s^2 := by
    rw [show 2*s*s = 2*(j*x)*s+2*(k*y)*s+2*(l*z)*s by dsimp [s]; ring]
    linarith only [h x j a ha, h y k b hb, h z l c hc]
  change s^2 ≤ _
  linarith only [he, mul_le_mul_of_nonneg_right hn (sq_nonneg s)]


set_option maxHeartbeats 1200000 in
theorem two_bounds {p o q e g r P O Q E G R f u v X Y : ℝ}
    (h : Routes p o q e g r P O Q E G R f u v)
    (hp : 0.49*(p^2+o^2)+1.45*(P^2+O^2) ≤ X)
    (hq : 0.082*q^2+0.35*Q^2-0.085*r^2-0.14*R^2 ≤ Y) :
    0.024*(p^2+o^2+q^2+e^2+g^2) + 0.1*(P^2+O^2+Q^2+E^2+G^2) ≤
    X + Y + f^2 + u^2 + v^2 := by
  have a := c3 f o q 6 4.85 0.005 1 2 0.0056
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := c3 u q 0 32 4.16 1 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := c3 v o p 16 1.6 14 0.71 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := c3 f O q 3.4 5.75 0.006 1 2 0.0056
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i := c3 u Q 0 11 4.5 1 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k := c3 v O P 5.5 1.9 11 0.71 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [hp,hq,a,b,c,d,i,k,h.r1,h.r2,h.g1,h.g2,h.e1,h.e2,
    sq_nonneg p,sq_nonneg o,sq_nonneg q,sq_nonneg P,sq_nonneg O,sq_nonneg Q,
    sq_nonneg f,sq_nonneg u,sq_nonneg v]

end FusionClip
