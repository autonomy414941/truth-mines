/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Composition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth coefficient estimates and uniform local Hölder bounds -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set Metric
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounded derivatives one order beyond the Hölder order suffice to
construct a bounded Hölder function. -/
theorem hasBoundedHolder_of_derivative_bound {m : ℕ} {α : ℝ≥0} {f : E → F}
    (hα : α ≤ 1) (hf : ContDiff ℝ (m+1 : ℕ) f) (C : ℝ≥0)
    (hb : ∀ n ≤ m+1, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    HasBoundedHolder m α f := by
  refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ m), 2*C, ?_, ?_⟩
  · intro n hn x
    exact (hb n (by omega) x).trans (by push_cast; linarith [C.coe_nonneg])
  · apply BoundedHolder.holderWith_of_lipschitz_bounded _ (hb m (Nat.le_succ m)) hα
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m))
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_iteratedFDeriv, Function.comp_apply,
      LinearIsometryEquiv.norm_map]
    exact hb (m+1) le_rfl x

/-- A smooth compactly supported function belongs to every ordinary bounded
Hölder space with exponent at most one. -/
theorem hasBoundedHolder_of_compactSupport {m : ℕ} {α : ℝ≥0} {f : E → F}
    (hα : α ≤ 1) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    HasBoundedHolder m α f := by
  obtain ⟨C, hC, hb⟩ := hs.exists_bound_iteratedFDeriv hf (m+1)
  apply hasBoundedHolder_of_derivative_bound hα (hf.of_le (by simp)) C.toNNReal
  simpa only [Real.coe_toNNReal C hC] using hb

/-- A common-radius family of local bounds gives global jet bounds. At
nearby points both jets are represented by the same local formula; for
farther points the supremum bounds suffice. -/
theorem HolderJetBoundsOn.of_local {m : ℕ} {α : ℝ≥0} {f : E → F}
    {s : Set E} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ∃ g : E → F, EqOn f g (ball x r) ∧
      HolderJetBoundsOn m α C g (ball x r)) :
    HolderJetBoundsOn m α (max C (2*C / r^(α:ℝ))) f s := by
  have hm : 0 ≤ max C (2*C/r^(α:ℝ)) := hC.trans (le_max_left _ _)
  have hder (x : E) (hx : x ∈ s) (n : ℕ) (hn : n ≤ m) :
      ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
    obtain ⟨g, he, hg⟩ := h x hx
    have hm : x ∈ ball x r := mem_ball_self hr
    have he' : f =ᶠ[𝓝 x] g := (Filter.mem_of_superset (isOpen_ball.mem_nhds hm) he)
    rw [(he'.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    exact hg.norm_le n hn x hm
  refine ⟨?_, fun n hn x hx => (hder x hx n hn).trans (le_max_left _ _), ?_⟩
  · intro x hx
    obtain ⟨g, he, hg⟩ := h x hx
    have hm : x ∈ ball x r := mem_ball_self hr
    have he' : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (isOpen_ball.mem_nhds hm) he
    exact (hg.smooth x hm).congr_of_eventuallyEq he'
  · intro n hn x hx y hy
    by_cases hxy : dist y x < r
    · obtain ⟨g, he, hg⟩ := h x hx
      have hx' : x ∈ ball x r := mem_ball_self hr
      have hy' : y ∈ ball x r := hxy
      have he₁ : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (isOpen_ball.mem_nhds hx') he
      have he₂ : f =ᶠ[𝓝 y] g := Filter.mem_of_superset (isOpen_ball.mem_nhds hy') he
      rw [(he₁.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, (he₂.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
      exact (hg.norm_sub_le n hn x hx' y hy').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · have hd : r ≤ dist x y := by rw [dist_comm]; exact le_of_not_gt hxy
      have hpow : r^(α:ℝ) ≤ dist x y ^ (α:ℝ) :=
        Real.rpow_le_rpow hr.le hd α.coe_nonneg
      have hp : 0 < r^(α:ℝ) := Real.rpow_pos_of_pos hr _
      calc
        _ ≤ 2*C := (_root_.norm_sub_le _ _).trans (by linarith [hder x hx n hn,hder y hy n hn])
        _ = (2*C/r^(α:ℝ)) * r^(α:ℝ) := by field_simp
        _ ≤ _ := mul_le_mul (le_max_right _ _) hpow hp.le hm

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
