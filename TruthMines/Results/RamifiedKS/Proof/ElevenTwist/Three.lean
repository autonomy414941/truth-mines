module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.RootGerm

/-!
# Two univalent branches on the old outer chart

The sign character is given by the cubic with the three old finite
values as roots. The two values interchange with the sign. Their
lifts at the finite points are perfect squares before any expansion.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

def A₁ (a b c : ℂ) := -(a+b+c)
def A₂ (a b c : ℂ) := a*b+a*c+b*c
def A₃ (a b c : ℂ) := -(a*b*c)
def cub (a b c t : ℂ) := (t-a)*(t-b)*(t-c)
def rev (a b c h : ℂ) := (1-a*h^2)*(1-b*h^2)*(1-c*h^2)

theorem cub_expansion (a b c t : ℂ) :
    cub a b c t = t^3 + A₁ a b c*t^2 + A₂ a b c*t + A₃ a b c := by
  unfold cub A₁ A₂ A₃
  ring

theorem rev_expansion (a b c h : ℂ) :
    rev a b c h = 1 + A₁ a b c*h^2 + A₂ a b c*h^4 + A₃ a b c*h^6 := by
  unfold rev A₁ A₂ A₃
  ring

def value (a b c t y h g : ℂ) :=
  (t+(t^2+2*A₁ a b c*t+A₂ a b c)*h^2+(2*A₃ a b c+A₂ a b c*t)*h^4+
    2*y*h*g)/(1-t*h^2)^2

@[simp] theorem base_value (a b c t y g : ℂ) : value a b c t y 0 g = t := by simp [value]

theorem flipped (a b c t y h g : ℂ) : value a b c t (-y) h g = value a b c t y (-h) g := by
  unfold value
  ring

theorem rotate (a b c t y h g : ℂ) : value a b c t y h g = value b c a t y h g := by
  unfold value A₁ A₂ A₃
  ring

def lift (t s h u v w : ℂ) := (s*v+h*u*w)/(1-t*h^2)

theorem finite_square {a b c t s h u v w : ℂ}
    (ht : s^2 = t-a) (hu : u^2 = (t-b)*(t-c)) (hv : v^2 = (1-b*h^2)*(1-c*h^2))
    (hw : w^2 = 1-a*h^2) (hn : 1-t*h^2 ≠ 0) :
    value a b c t (s*u) h (v*w) - a = lift t s h u v w ^ 2 := by
  unfold value lift
  rw [div_pow,div_sub' (pow_ne_zero _ hn)]
  congr 1
  rw [add_sq,mul_pow,mul_pow,mul_pow,ht,hu,hv,hw]
  unfold A₁ A₂ A₃
  ring

theorem finite_sign (t s h u v w : ℂ) :
    lift t (-s) h u v w = -lift t s (-h) u v w := by unfold lift;ring

theorem finite_sum (t s h u v w : ℂ) :
    (lift t s h u v w + lift t s (-h) u v w)/2 = s*v/(1-t*h^2) ∧
    (lift t s h u v w - lift t s (-h) u v w)/2 = h*u*w/(1-t*h^2) := by
  unfold lift
  constructor <;> ring

def limit (a b c r d g h : ℂ) :=
  (1 + (1+2*A₁ a b c*r^2 + A₂ a b c*r^4)*d^2*r^2 +
    (2*A₃ a b c*r^2 + A₂ a b c)*d^4*r^8 + 2*g*h*d*r)/(1-d^2*r^2)^2

theorem infinity {r : ℂ} (hr : r ≠ 0) (a b c d g h : ℂ) :
    r^2 * value a b c (r^2)⁻¹ (g/r^3) (d*r^2) h = limit a b c r d g h := by
  unfold limit value
  rw [show (r^2)⁻¹ * (d*r^2)^2 = d^2*r^2 by field_simp,← mul_div_assoc]
  congr 1
  field_simp

theorem infinity_cover {r g : ℂ} (hr : r ≠ 0) {a b c : ℂ} (hg : g^2 = rev a b c r) :
    (g/r^3)^2 = cub a b c (r^2)⁻¹ := by
  rw [div_pow,hg]
  unfold rev cub
  field_simp

@[simp] theorem at_infty (a b c d g h : ℂ) : limit a b c 0 d g h = 1 := by simp [limit]

theorem infinity_sign (a b c r d g h : ℂ) :
    limit a b c (-r) d g h = limit a b c r (-d) g h := by unfold limit; ring

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
