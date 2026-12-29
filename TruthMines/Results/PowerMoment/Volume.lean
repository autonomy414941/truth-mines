module

public import TruthMines.Results.PowerMoment.Arc

/-! # The conic determinant as a Vandermonde product -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

def vol (x y z : Triple) : ℤ :=
  (x 0:ℤ)*y 1*z 2 + (x 1:ℤ)*y 2*z 0 + (x 2:ℤ)*y 0*z 1 -
    (x 2:ℤ)*y 1*z 0 - (x 0:ℤ)*y 2*z 1 - (x 1:ℤ)*y 0*z 2

def det3 (a b c d e f g h i : ℝ) :=
  a*e*i + b*f*g + c*d*h - c*e*g - a*f*h - b*d*i

lemma vandermonde (u v w d e f : ℝ) :
    det3 (2*u*d) ((1-u^2)*d) ((1+u^2)*d)
      (2*v*e) ((1-v^2)*e) ((1+v^2)*e)
      (2*w*f) ((1-w^2)*f) ((1+w^2)*f) =
    4 * (u-v)*(v-w)*(u-w)*d*e*f := by
  unfold det3
  ring

variable {a b c B : ℕ} {x y z : Triple}

def weight (a b c : ℕ) (x : Triple) := 1 + (arc a b c x)^2

lemma weight_ge (a b c : ℕ) (x : Triple) : 1 ≤ weight a b c x := by
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma scaled_vol (a b c : ℕ) (x y z : Triple) (p q r : ℝ) :
    (√(a:ℝ)*√(b:ℝ)*√(c:ℝ)) * (vol x y z : ℝ) * (p*q*r) =
      det3 (p * leg a (x 0)) (p * leg b (x 1)) (p * leg c (x 2))
        (q * leg a (y 0)) (q * leg b (y 1)) (q * leg c (y 2))
        (r * leg a (z 0)) (r * leg b (z 1)) (r * leg c (z 2)) := by
  unfold det3 leg vol
  push_cast
  ring

lemma conic_det (hb : 0 < b) (hc : 0 < c)
    (hx : Box B x) (h : Conic a b c x) (hy : Box B y) (g : Conic a b c y)
    (hz : Box B z) (f : Conic a b c z) :
    (√(a:ℝ)*√(b:ℝ)*√(c:ℝ)) * (vol x y z : ℝ) *
      (weight a b c x * weight a b c y * weight a b c z) =
    4 * (arc a b c x-arc a b c y)*(arc a b c y-arc a b c z)*(arc a b c x-arc a b c z)*
      leg c (x 2)*leg c (y 2)*leg c (z 2) := by
  rw [scaled_vol]
  unfold weight
  rw [(arc_param hb hc hx h).1,(arc_param hb hc hx h).2,(arc_param hb hc hy g).1,
    (arc_param hb hc hy g).2,(arc_param hb hc hz f).1,(arc_param hb hc hz f).2,vandermonde]

end PowerMoment
