module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weyl height estimates in a regular horizon-axis quadrant

Bounds on the reflected-coordinate derivatives with the correct vanishing
orders yield two uniform quadratic-sector bounds on the centered Weyl
height. The north endpoint sign convention takes the height to be positive
along the regular axis and negative in the horizon direction.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

open Set

private theorem hasDerivAt_scaled_sq (k t : ℝ) :
    HasDerivAt (fun y : ℝ => k*y^2) (2*k*t) t := by
  convert ((hasDerivAt_id t).pow 2).const_mul k using 1
  · funext y; rfl
  · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]; ring

private theorem quadratic_increment {f d : ℝ → ℝ} {r s a A : ℝ}
    (hs : s ∈ Icc 0 r) (hC : ContinuousOn f (Icc 0 r))
    (hD : ∀ t ∈ Ioo 0 r, HasDerivAt f (d t) t)
    (hL : ∀ t ∈ Ioo 0 r, 2*a*t ≤ d t)
    (hU : ∀ t ∈ Ioo 0 r, d t ≤ 2*A*t) :
    a*s^2 ≤ f s-f 0 ∧ f s-f 0 ≤ A*s^2 := by
  have h0 : 0 ∈ Icc 0 r := ⟨le_rfl, hs.1.trans hs.2⟩
  have hCa (k : ℝ) : ContinuousOn (fun t : ℝ => f t-k*t^2) (Icc 0 r) :=
    hC.sub (((continuous_id.pow 2).const_mul k).continuousOn)
  have hDa (k t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) r)) :
      HasDerivAt (fun t : ℝ => f t-k*t^2) (d t-2*k*t) t :=
    (hD t (by simpa only [interior_Icc] using ht)).sub (hasDerivAt_scaled_sq k t)
  have hdiff (k : ℝ) : DifferentiableOn ℝ (fun t : ℝ => f t-k*t^2) (interior (Icc 0 r)) :=
    fun t ht => (hDa k t ht).differentiableAt.differentiableWithinAt
  have hlo : MonotoneOn (fun t : ℝ => f t-a*t^2) (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hCa a) (hdiff a) ?_
    intro t ht
    rw [(hDa a t ht).deriv]
    exact sub_nonneg.mpr (hL t (by simpa only [interior_Icc] using ht))
  have hhi : AntitoneOn (fun t : ℝ => f t-A*t^2) (Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) (hCa A) (hdiff A) ?_
    intro t ht
    rw [(hDa A t ht).deriv]
    exact sub_nonpos.mpr (hU t (by simpa only [interior_Icc] using ht))
  have h₁ := hlo h0 hs hs.1
  have h₂ := hhi h0 hs hs.1
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at h₁ h₂
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Integrate signed linear bounds from the accessible half-axes in a
closed regular quadrant. This does not assume an expansion of the
regular coordinates in square roots of Weyl coordinates. -/
theorem weylHeight_quadratic_bounds {z : ℝ × ℝ → ℝ} {r u v a A b B : ℝ}
    (hu : u ∈ Icc 0 r) (hv : v ∈ Icc 0 r) (h0 : z (0,0)=0)
    (hCu : ContinuousOn (fun s => z (s,v)) (Icc 0 r))
    (hCv : ContinuousOn (fun t => z (0,t)) (Icc 0 r))
    {du dv : ℝ → ℝ}
    (hDu : ∀ s ∈ Ioo 0 r, HasDerivAt (fun s => z (s,v)) (du s) s)
    (hDv : ∀ t ∈ Ioo 0 r, HasDerivAt (fun t => z (0,t)) (dv t) t)
    (hLu : ∀ s ∈ Ioo 0 r, -(2*B*s) ≤ du s)
    (hUu : ∀ s ∈ Ioo 0 r, du s ≤ -(2*b*s))
    (hLv : ∀ t ∈ Ioo 0 r, 2*a*t ≤ dv t)
    (hUv : ∀ t ∈ Ioo 0 r, dv t ≤ 2*A*t) :
    a*v^2-B*u^2 ≤ z (u,v) ∧ z (u,v) ≤ A*v^2-b*u^2 := by
  have Hu := quadratic_increment (a := -B) (A := -b) hu hCu hDu
    (fun s hs => by linarith only [hLu s hs]) (fun s hs => by linarith only [hUu s hs])
  have Hv := quadratic_increment hv hCv hDv hLv hUv
  rw [h0, sub_zero] at Hv
  constructor
  · linarith only [Hu.1,Hv.1]
  · linarith only [Hu.2,Hv.2]

/-- A smooth twist differential linear in the vanishing axial generator
gives one axis value and a quadratic error in the regular rotation
coordinate. The derivative along the axis is exactly zero. -/
theorem twist_eq_axis_and_quadratic_error {U A : ℝ × ℝ → ℝ} {r u v C : ℝ}
    (hu : u ∈ Icc 0 r) (hv : v ∈ Icc 0 r)
    (hCu : ContinuousOn (fun s => U (s,v)) (Icc 0 r))
    (hCv : ContinuousOn (fun t => U (0,t)) (Icc 0 r))
    (hAx : ∀ s ∈ Ioo 0 r, HasDerivAt (fun s => U (s,v)) (s*A (s,v)) s)
    (hHz : ∀ t ∈ Ioo 0 r, HasDerivAt (fun t => U (0,t)) 0 t)
    (hRate : ∀ s ∈ Ioo 0 r, |A (s,v)| ≤ 2*C) :
    U (0,v)=U (0,0) ∧ |U (u,v)-U (0,0)| ≤ C*u^2 := by
  have H := quadratic_increment (d := fun _ => 0) (a := 0) (A := 0)
    hv hCv hHz (fun _ _ => by simp) (fun _ _ => by simp)
  have hv0 : U (0,v)=U (0,0) := sub_eq_zero.mp (by simpa using le_antisymm H.2 H.1)
  have H' := quadratic_increment (a := -C) (A := C) hu hCu hAx
    (fun t ht => by
      have Hl := mul_le_mul_of_nonneg_left (abs_le.mp (hRate t ht)).1 ht.1.le
      linarith only [Hl])
    (fun t ht => by
      have Hu := mul_le_mul_of_nonneg_left (abs_le.mp (hRate t ht)).2 ht.1.le
      linarith only [Hu])
  refine ⟨hv0,?_⟩
  rw [← hv0,abs_le]
  exact ⟨by linarith only [H'.1], H'.2⟩

end TruthMines.Core.Geometry.Lorentzian.Ernst
