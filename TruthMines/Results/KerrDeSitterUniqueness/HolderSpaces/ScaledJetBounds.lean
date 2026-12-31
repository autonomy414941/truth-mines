/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.ZeroJetBounds
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffineAverage
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Rescaling genuine Hölder jets on a ball

This is the quantitative estimate used to control the Taylor remainder
after a change to unit scale.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal translation and dilation of an argument. -/
def scaledAt (a : E) (r : ℝ) (f : E → F) (z : E) : F :=
  f (r • z+a)

theorem scaledAt_smooth {n : ℕ} {f : E → F} (hf : ContDiff ℝ n f) (a : E) (r : ℝ) :
    ContDiff ℝ n (scaledAt a r f) :=
  hf.comp ((contDiff_id.const_smul r).add contDiff_const)

theorem iteratedFDeriv_scaledAt {n : ℕ} {f : E → F} (hf : ContDiff ℝ n f)
    (a : E) (r : ℝ) (z : E) :
    iteratedFDeriv ℝ n (scaledAt a r f) z = r^n • iteratedFDeriv ℝ n f (r • z+a) := by
  have h := congrFun (iteratedFDeriv_comp_const_smul r
    (hf.comp (contDiff_id.add contDiff_const) : ContDiff ℝ n (fun y => f (y+a)))) z
  simp only [Function.comp_def] at h
  rw [iteratedFDeriv_comp_add_right] at h
  exact h

private theorem dist_scaled (a : E) {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    dist (r • x+a) (r • y+a) = r*dist x y := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hr]

/-- Once all the lower jets vanish at a center, a top-order supremum
bound and a top-order Hölder bound give a simultaneous estimate for
every jet on a ball of radius at least one. -/
theorem holderJetBoundsOn_ball_of_zero_jets {n : ℕ} {α : ℝ≥0} {f : E → F}
    (hf : ContDiff ℝ n f) (hα : α ≤ 1) (a : E) {R B H : ℝ} (hR : 1 ≤ R)
    (hB : 0 ≤ B) (_hH : 0 ≤ H) (hz : ∀ j < n, iteratedFDeriv ℝ j f a = 0)
    (hb : ∀ x ∈ closedBall a R, ‖iteratedFDeriv ℝ n f x‖ ≤ B)
    (hh : ∀ x ∈ closedBall a R, ∀ y ∈ closedBall a R,
      ‖iteratedFDeriv ℝ n f x-iteratedFDeriv ℝ n f y‖ ≤ H * dist x y^(α:ℝ)) :
    HolderJetBoundsOn n α (max (2*B*R^n) H) f (closedBall a R) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hbound : ∀ j ≤ n, ∀ x ∈ closedBall a R, ‖iteratedFDeriv ℝ j f x‖ ≤ B*R^n := by
    intro j hj x hx
    exact (norm_iteratedFDeriv_le_of_zero_jets hf a hR0 hB hz hb hj hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.sub_le _ _)) hB)
  have hc : B*R^n ≤ max (2*B*R^n) H :=
    (by nlinarith [mul_nonneg hB (pow_nonneg hR0 n)] : B*R^n ≤ 2*B*R^n).trans (le_max_left _ _)
  refine ⟨fun _ _ => hf.contDiffAt,fun j hj x hx => (hbound j hj x hx).trans hc,?_⟩
  intro j hj x hx y hy
  rcases eq_or_lt_of_le hj with rfl | hj
  · exact (hh x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  · have hD : ∀ z ∈ closedBall a R, ‖fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤ B*R^n := by
      intro z hz'
      rw [fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map]
      exact hbound (j+1) (by omega) z hz'
    have hL := (convex_closedBall a R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable_iteratedFDeriv (by exact_mod_cast hj) z) hD hy hx
    have hL' : ‖iteratedFDeriv ℝ j f x-iteratedFDeriv ℝ j f y‖ ≤ (B*R^n)*dist x y := by
      simpa only [dist_eq_norm] using hL
    by_cases hd : dist x y ≤ 1
    · have hh' : dist x y ≤ dist x y^(α:ℝ) :=
        Real.self_le_rpow_of_le_one dist_nonneg hd (by exact_mod_cast hα)
      exact (hL'.trans (mul_le_mul_of_nonneg_left hh' (mul_nonneg hB (pow_nonneg hR0 _)))).trans
        (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg dist_nonneg _))
    · have hh' : 1 ≤ dist x y^(α:ℝ) :=
        Real.one_le_rpow (le_of_not_ge hd) α.coe_nonneg
      calc
        _ ≤ 2*B*R^n := (_root_.norm_sub_le _ _).trans (by linarith [hbound j hj.le x hx,hbound j hj.le y hy])
        _ ≤ (max (2*B*R^n) H)*dist x y^(α:ℝ) :=
          (le_max_left _ _).trans (le_mul_of_one_le_right
            (le_trans (by positivity : 0 ≤ 2*B*R^n) (le_max_left _ _)) hh')

/-- Uniform bounds for a rescaled zero-jet remainder. In the top order
the scale is exactly rⁿ, and differences have the extra rᵅ factor. -/
theorem scaledAt_zero_jet_bounds {n : ℕ} {α : ℝ≥0} {f : E → F}
    (hf : ContDiff ℝ n f) (hα : α ≤ 1) (a : E) {r R B H : ℝ}
    (hr : 0 ≤ r) (hR : 1 ≤ R) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hz : ∀ j < n, iteratedFDeriv ℝ j f a = 0)
    (hb : ∀ x ∈ closedBall a (r*R), ‖iteratedFDeriv ℝ n f x‖ ≤ B)
    (hh : ∀ x ∈ closedBall a (r*R), ∀ y ∈ closedBall a (r*R),
      ‖iteratedFDeriv ℝ n f x-iteratedFDeriv ℝ n f y‖ ≤ H*dist x y^(α:ℝ)) :
    HolderJetBoundsOn n α
      (max (2*(r^n*B)*R^n) (r^n*H*r^(α:ℝ))) (scaledAt a r f) (closedBall 0 R) := by
  have hmap : MapsTo (fun z : E => r • z+a) (closedBall 0 R) (closedBall a (r*R)) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hz hr
  apply holderJetBoundsOn_ball_of_zero_jets (scaledAt_smooth hf a r) hα 0 hR
    (mul_nonneg (pow_nonneg hr _) hB) (by positivity)
  · intro j hj
    rw [iteratedFDeriv_scaledAt (hf.of_le (by exact_mod_cast hj.le)),smul_zero,zero_add,hz j hj,smul_zero]
  · intro z hz'
    rw [iteratedFDeriv_scaledAt hf,norm_smul,Real.norm_of_nonneg (pow_nonneg hr _)]
    exact mul_le_mul_of_nonneg_left (hb _ (hmap hz')) (pow_nonneg hr _)
  · intro x hx y hy
    rw [iteratedFDeriv_scaledAt hf,iteratedFDeriv_scaledAt hf,← smul_sub,norm_smul,
      Real.norm_of_nonneg (pow_nonneg hr _)]
    refine (mul_le_mul_of_nonneg_left (hh _ (hmap hx) _ (hmap hy)) (pow_nonneg hr _)).trans_eq ?_
    rw [dist_scaled a hr,Real.mul_rpow hr dist_nonneg]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
