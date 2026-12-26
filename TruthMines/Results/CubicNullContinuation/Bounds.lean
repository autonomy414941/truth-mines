/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.Flux
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TruthMines.Results.CubicNullContinuation

/-- Bounding the normal part leaves a free multiple of the value square. -/
theorem normal_lower {t k v w : ℝ} (ht : 16 ≤ t) (hk : k ≤ t)
    (hv : |v| ≤ 1/2) (hw : |w| ≤ 1/2) (u p : ℝ) :
    p^2 + (1+k)*u^2 ≤ normalForm t v w u p := by
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  obtain ⟨hw1,hw2⟩ := abs_le.mp hw
  have ht0 : 0 ≤ t := by linarith
  have h1 : 6 ≤ 4*t+4-2*v := by linarith
  have h2 : 2*t^2+5+k ≤ (4+2*v)*t^2-(v^2+5)*t := by
    have hh : v^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh ht0, mul_nonneg
      (show 0 ≤ 1+2*v by linarith) (sq_nonneg t)]
  have cross (b x : ℝ) (h : |b| ≤ 8) : -4*u^2-4*x^2 ≤ b*u*x := by
    have h' := mul_le_mul_of_nonneg_right h (abs_nonneg (u*x))
    rw [← abs_mul, ← mul_assoc] at h'
    have h'' : 2*|u*x| ≤ u^2+x^2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|u|-|x|), sq_abs u, sq_abs x]
    linarith [neg_le_abs (b*u*x)]
  have h3 := cross (4*v-2*w-4) (p-t*u) (by rw [abs_le]; constructor <;> linarith)
  unfold normalForm
  linear_combination
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (p-t*u)) + h3 +
    mul_le_mul_of_nonneg_right h2 (sq_nonneg u) + sq_nonneg (p-2*t*u)

/-- The mixed angular error from the scalar part of the symbol uses precisely
the r³ lower bound, even when the derivative of d is nonzero on the boundary. -/
theorem tangential_lower {r δ k q a b : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (u x y : ℝ) (hq : δ*r^3*(x^2+y^2) ≤ q) (hk : a^2+b^2 ≤ δ*k) :
    r^3*q ≤ k*u^2 + 2*r^3*q - 2*r^3*u*(a*x+b*y) := by
  apply le_of_mul_le_mul_left _ hδ
  linear_combination
    δ*r^3 * hq + u^2 * hk + sq_nonneg (δ*r^3*x-a*u) + sq_nonneg (δ*r^3*y-b*u)

structure Control (g : Matrix2) (d v w : Profile) (p : Point) (δ t : ℝ) : Prop where
  pos : 0 < p.1
  delta : 0 < δ
  large : 16 ≤ t
  small : |p.1 * ev p d| ≤ 1/2
  slow : |p.1 * ev p (dr (radial*d))| ≤ 1/2
  drift : (ev p (driftX g d))^2 + (ev p (driftY g d))^2 ≤ δ*t
  speed : |p.1 * (ev p (dx v) + ev p (dy w))| ≤ 1/2
  positive : ∀ x y, δ*p.1^3*(x^2+y^2) ≤ bend g d p x y

variable {g : Matrix2} {d v w : Profile} {p : Point} {δ t : ℝ}

theorem Control.wave_lower (h : Control g d v w p δ t) (u : Profile) :
    t * divAt t p (fr t g d u) (ft t d u (gx g u)) (ft t d u (gy g u)) +
      t * energy g d u p ≤ p.1^4 * (ev p (wave g u))^2 := by
  rw [wave_identity t p g d u]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith [h.large])
  unfold energy
  simp only [val_ev]
  have hn := normal_lower h.large le_rfl h.small h.slow (ev p u) (p.1 * ev p (dr u))
  have ha := tangential_lower h.pos h.delta (ev p u) _ _
    (h.positive (ev p (dx u)) (ev p (dy u))) h.drift
  linear_combination hn + ha

theorem Control.transport_lower (h : Control g d v w p δ t) (z : Profile) :
    divAt t p (trFlux z) (radial * trFlux z * v) (radial * trFlux z * w) +
      t * (p.1^4 * (ev p z)^2) ≤ p.1^6 * (ev p (transport v w z))^2 := by
  rw [transport_identity]
  apply add_le_add (le_add_of_nonneg_left (sq_nonneg _))
  exact mul_le_mul_of_nonneg_right
    (by linarith [h.large, (abs_le.mp h.speed).2]) (by positivity)

theorem Control.energy_nonneg (h : Control g d v w p δ t) (u : Profile) :
    0 ≤ energy g d u p := by
  have hp := h.pos
  have hd := h.delta
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (by positivity) ((show 0 ≤ δ*p.1^3*((dx u).val p ^ 2 + (dy u).val p ^ 2)
      by positivity).trans (h.positive _ _)))

end TruthMines.Results.CubicNullContinuation
