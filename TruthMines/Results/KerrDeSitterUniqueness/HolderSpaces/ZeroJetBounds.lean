/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.LocalBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! # Quantitative Taylor remainder bounds from vanishing jets

Successive applications of the mean-value inequality give estimates for
all lower jets, with constants independent of the center and radius.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the lower jets vanish at the center and the top jet is bounded
on a ball, integration down the derivative orders bounds every lower jet. -/
theorem norm_iteratedFDeriv_le_of_zero_jets {n : ℕ} {f : E → F}
    (hf : ContDiff ℝ n f) (a : E) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hz : ∀ j < n, iteratedFDeriv ℝ j f a = 0)
    (hb : ∀ x ∈ closedBall a R, ‖iteratedFDeriv ℝ n f x‖ ≤ B)
    {j : ℕ} (hj : j ≤ n) {x : E} (hx : x ∈ closedBall a R) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ B*R^(n-j) := by
  have h : ∀ k ≤ n, ∀ y ∈ closedBall a R,
      ‖iteratedFDeriv ℝ (n-k) f y‖ ≤ B*R^k := by
    intro k
    induction k with
    | zero => simpa using fun (_hk : 0 ≤ n) => hb
    | succ k ih =>
      intro hk y hy
      let l := n-(k+1)
      have hln : l < n := by dsimp [l]; omega
      have hl : l+1 = n-k := by dsimp [l]; omega
      have hd := hf.differentiable_iteratedFDeriv (by exact_mod_cast hln)
      have hnorm (z : E) (hz' : z ∈ closedBall a R) :
          ‖fderiv ℝ (iteratedFDeriv ℝ l f) z‖ ≤ B*R^k := by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        rw [show ‖iteratedFDeriv ℝ (l+1) f z‖ = ‖iteratedFDeriv ℝ (n-k) f z‖ from
          congrArg (fun t : ℕ => ‖iteratedFDeriv ℝ t f z‖) hl]
        exact ih (by omega) z hz'
      have hmean := (convex_closedBall a R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hd z) hnorm (mem_closedBall_self hR) hy
      rw [hz l hln, sub_zero] at hmean
      exact hmean.trans (by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy)
          (mul_nonneg hB (pow_nonneg hR _)))
  have he := congrArg (fun t : ℕ => ‖iteratedFDeriv ℝ t f x‖) (Nat.sub_sub_self hj)
  rw [← he]
  exact h (n-j) (Nat.sub_le _ _) x hx

/-- At any lower order, a top derivative Hölder bound is recovered
from the zero top jet at the center, in addition to the vanishing lower jets. -/
theorem norm_iteratedFDeriv_le_of_zero_holder_jets {n : ℕ} {α : ℝ≥0} {f : E → F}
    (hf : ContDiff ℝ n f) (a : E) {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hz : ∀ j ≤ n, iteratedFDeriv ℝ j f a = 0)
    (hh : ∀ x ∈ closedBall a R,
      ‖iteratedFDeriv ℝ n f x-iteratedFDeriv ℝ n f a‖ ≤ H*dist x a^(α:ℝ))
    {j : ℕ} (hj : j ≤ n) {x : E} (hx : x ∈ closedBall a R) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ (H*R^(α:ℝ))*R^(n-j) := by
  apply norm_iteratedFDeriv_le_of_zero_jets hf a hR
    (mul_nonneg hH (Real.rpow_nonneg hR _)) (fun k hk => hz k hk.le) _ hj hx
  intro y hy
  have hy' := hh y hy
  rw [hz n le_rfl,sub_zero] at hy'
  exact hy'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hy α.coe_nonneg) hH)

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
