module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Resolution of the radial horizon corners

Here `p = r₊/r`, `a = |a_phys|/r₊`, `h = Λ r²/3`,
`x = √Δᵣ/r` and `t = x/(1-p)`. In the two-horizon exterior `0<p<1`.
Eliminating the mass with the event-horizon root also eliminates the apparent
division by `1-p` in the radial derivative. Solving the resulting quadratic
for `t` needs **both** roots near the cosmological end.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial

def denom (p a : ℝ) : ℝ := 1+p+(1+a^2)*p^2

def lead (p a : ℝ) : ℝ := 4-p^3+a^2*p^2*(2-p)

def tail (p a : ℝ) : ℝ := -2-p+a^2*p*(3+2*p+p^2*(1+a^2))

def horizonTest (p a t : ℝ) : ℝ :=
  1+2*p-a^2*(1+2*p+p^2*(3+a^2))+t^2*p^2*(3+a^2)

/-- The mass-free quartic after the open event root has been divided out. -/
theorem after_event {p a h x t : ℝ} (hpp : p < 1) (hx : x = (1-p)*t)
    (hD : x^2 = (1-p)*(1-a^2*p-h*denom p a)) :
    h * denom p a = 1-a^2*p-(1-p)*t^2 := by
  rw [hx] at hD
  apply (mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hpp)) :
    (1-p)*_ = (1-p)*_ → _)
  nlinarith only [hD]

/-- The radial derivative is regular in the horizon separation parameter. -/
theorem quadratic {p a h x t R : ℝ} (hpp : p < 1)
    (hx : x = (1-p)*t)
    (hreg : h * denom p a = 1-a^2*p-(1-p)*t^2)
    (hR : 4*x*R = 1-(a*p)^2-h*(3+(a*p)^2)+x^2) :
    lead p a*t^2-4*denom p a*R*t+tail p a = 0 := by
  rw [hx] at hR
  apply (mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hpp)) :
    (1-p)*_ = (1-p)*_ → _)
  unfold lead tail denom at *
  linear_combination -(1+p+(1+a^2)*p^2) * hR + (3+(a*p)^2) * hreg

/-- The nonnegative surface gravity at the event horizon becomes a polynomial
constraint on the compactified radial chart. -/
theorem horizon_nonnegative {p a h t : ℝ} (hp : 0 ≤ p) (hpp : p < 1)
    (he : 0 ≤ 1-a^2-h*p^2*(3+a^2))
    (hreg : h*denom p a = 1-a^2*p-(1-p)*t^2) :
    0 ≤ horizonTest p a t := by
  have hN : 0 ≤ denom p a := by unfold denom; positivity
  have e : (1-p)*horizonTest p a t =
      denom p a * (1-a^2-h*p^2*(3+a^2)) := by
    unfold horizonTest denom at *
    linear_combination p^2*(3+a^2)*hreg
  exact nonneg_of_mul_nonneg_right (e ▸ mul_nonneg hN he) (sub_pos.mpr hpp)

/-- A quadratic-root enclosure must cover both branches, also when the
discriminant vanishes. -/
theorem root_cases {F G b t : ℝ} (hF : 0 < F)
    (h : F*t^2-2*b*t+G = 0) :
    0 ≤ b^2-F*G ∧
    (t = (b+Real.sqrt (b^2-F*G))/F ∨ t = (b-Real.sqrt (b^2-F*G))/F) := by
  have e : (F*t-b)^2 = b^2-F*G := by linear_combination F*h
  constructor
  · rw [← e]; positivity
  · have es : Real.sqrt (b^2-F*G) = |F*t-b| := by rw [← e, Real.sqrt_sq_eq_abs]
    rcases le_total b (F*t) with hl | hl
    · left; rw [es, abs_of_nonneg (sub_nonneg.mpr hl)]
      apply (eq_div_iff hF.ne').2; ring
    · right; rw [es, abs_of_nonpos (sub_nonpos.mpr hl)]
      apply (eq_div_iff hF.ne').2; ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial
