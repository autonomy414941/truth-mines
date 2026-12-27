module

public import TruthMines.Results.VacuumCumulativeContinuation.CubicTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Radial compactification with exact signed derivative cost -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {t : ℝ} {U : Set Vec3} {f G : Vec3 → ℝ}

variable {r s : ℝ} {x : Vec3}

def taper (r s : ℝ) (x : Vec3) : ℝ :=
  Real.smoothTransition ((s^2-r^2)⁻¹ * (s^2-‖x‖^2))

theorem taper_reg (r s : ℝ) : ContDiff ℝ 1 (taper r s) :=
  (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff).comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

theorem taper_one (hr : 0 < r) (hs : r < s) (hx : ‖x‖ ≤ r) : taper r s x = 1 := by
  have hc : 0 < s^2-r^2 := sub_pos.mpr (pow_lt_pow_left₀ hs hr.le (by decide))
  apply Real.smoothTransition.one_of_one_le
  rw [← div_eq_inv_mul,le_div_iff₀ hc,one_mul]
  exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hx _) _

theorem taper_zero (hr : 0 < r) (hs : r < s) (hx : s ≤ ‖x‖) : taper r s x = 0 := by
  have hc : 0 < s^2-r^2 := sub_pos.mpr (pow_lt_pow_left₀ hs hr.le (by decide))
  apply Real.smoothTransition.zero_of_nonpos
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.le)
    (sub_nonpos.mpr (pow_le_pow_left₀ (hr.trans hs).le hx _))

private theorem taper_radial (hr : 0 < r) (hs : r < s) (x : Vec3) :
    ∃ c : ℝ, 0 ≤ c ∧ fderiv ℝ (taper r s) x = (-c) • (innerSL ℝ x) := by
  let a := (s^2-r^2)⁻¹
  let b := a * (s^2-‖x‖^2)
  let d := deriv Real.smoothTransition b
  have hd : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
  have ha : 0 ≤ a := inv_nonneg.mpr (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hs.le _))
  refine ⟨d*(a*2),by positivity,?_⟩
  have h₀ : HasFDerivAt (fun y : Vec3 => ‖y‖ ^ 2) ((2:ℝ) • (innerSL ℝ x)) x := by
    have h := (show ContDiff ℝ 1 (fun y : Vec3 => ‖y‖^2) from
      contDiff_norm_sq ℝ).differentiable one_ne_zero x
    simpa only [fderiv_norm_sq,Pi.smul_apply,two_smul] using h.hasFDerivAt
  have h₁ := ((h₀.const_sub (s^2)).const_smul a)
  have h₂ : HasDerivAt Real.smoothTransition d b :=
    ((show ContDiff ℝ 1 Real.smoothTransition from
      Real.smoothTransition.contDiff).differentiable one_ne_zero b).hasDerivAt
  have hh := (h₂.comp_hasFDerivAt (f := fun y : Vec3 => a • (s^2-‖y‖^2)) x h₁).fderiv
  change fderiv ℝ (taper r s) x = _ at hh
  rw [hh,smul_neg,smul_neg,smul_smul,smul_smul,neg_smul,mul_assoc]

theorem taper_cost (hr : 0 < r) (hs : r < s) (x : Vec3) :
    r * ‖fderiv ℝ (taper r s) x‖ ≤ -fderiv ℝ (taper r s) x x := by
  rcases lt_or_ge ‖x‖ r with hx | hx
  · have h : taper r s =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)]
        with y hy using taper_one hr hs (le_of_lt hy)
    rw [h.fderiv_eq, fderiv_const_apply]
    simp
  obtain ⟨c,hc,he⟩ := taper_radial hr hs x
  have hl : ‖innerSL ℝ x‖ ≤ ‖x‖ := ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg _) fun y => norm_inner_le_norm (𝕜 := ℝ) x y
  rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hc,
    smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  refine (mul_le_mul hx (mul_le_mul_of_nonneg_left hl hc)
    (by positivity) (norm_nonneg _)).trans_eq ?_
  ring

end TruthMines.Results.VacuumCumulativeContinuation
