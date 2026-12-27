module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# All-angle and interior bounds for the fused pair

The first observation has Wilson cancellation. The second lacks it.
For the latter we pay a part of the relative-link cost R using a
genuine Wilson face and two first-plane pins. Variables in Routes
are square roots of sums of half-squared chords. X accounts for
the first-plane pins. Y includes the second-plane subtraction.
These are scalar lemmas. Identification of the fused density,
the lattice incidence counts and the tangent estimates are external.
-/
@[expose] public section
namespace FusionRoutes

theorem pin {L : ℝ} (h0 : 0 ≤ L) (h4 : L ≤ 4) :
    0.5*L ≤ 2 - (max 0 (2-L))^2/2 := by
  rcases le_total 0 (2-L) with h|h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    linarith

theorem marked {L R c : ℝ} (h0 : 0 ≤ L) (hc : 0.98 ≤ c)
    (rel : R ≤ 2-(2-L)^2/2) :
    0.087*L - 0.09*R ≤ c*(2-(max 0 (2-L))^2/2-R) := by
  have aux : 0 ≤ 2-(max 0 (2-L))^2/2-R := by
    rcases le_total 0 (2-L) with h|h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (2-L)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc aux)
  rcases le_total 0 (2-L) with h|h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    linarith [sq_nonneg (0.89*(2-L)+0.087)]

theorem near {L R c : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 0.02) (hc : 0.25 ≤ c)
    (rel : R ≤ 2-(2-L)^2/2) :
    0.25*1.99*L - 0.25*R ≤ c*(2-(max 0 (2-L))^2/2-R) := by
  rw [max_eq_right (show 0 ≤ 2-L by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by linarith))
  nlinarith

structure Routes (p o q e g r f u v t : ℝ) : Prop where
  transport : r^2 ≤ (f + 2*o + t*q)^2
  plane : 2*g^2 ≤ (u+2*q)^2
  free : e^2 ≤ (0.71*v+o+2*p)^2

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

variable {p o q e g r f u v X Y : ℝ}

theorem global (h : Routes p o q e g r f u v 0.0003)
    (hp : 0.5*(p^2+o^2) ≤ X) (hq : 0.087*q^2 - 0.09*r^2 ≤ Y) :
    0.028*(p^2+o^2+q^2+e^2+g^2) ≤ X + Y + f^2 + u^2 + v^2 := by
  have a := c3 f o q 11 4.41 0.001 1 2 0.0003
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := c3 u q 0 68 4.064 1 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := c3 v o p 32 1.45 14 0.71 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [hp,hq,a,b,c,h.transport,h.plane,h.free,sq_nonneg p,
    sq_nonneg o,sq_nonneg q,sq_nonneg f,sq_nonneg u,sq_nonneg v]

theorem core (h : Routes p o q e g r f u v 0.002)
    (hp : 1.99*(p^2+o^2) ≤ X) (hq : 0.25*1.99*q^2 - 0.25*r^2 ≤ Y) :
    0.151*(p^2+o^2+q^2+e^2+g^2) ≤ X + Y + f^2 + u^2 + v^2 := by
  have a := c3 f o q 3.95 5.4 0.02 1 2 0.002
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := c3 u q 0 12 4.38 1 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := c3 v o p 6 1.9 11 0.71 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [hp,hq,a,b,c,h.transport,h.plane,h.free,sq_nonneg p,
    sq_nonneg o,sq_nonneg q,sq_nonneg f,sq_nonneg u,sq_nonneg v]

end FusionRoutes
