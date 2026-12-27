module

public import TruthMines.Results.VacuumPastContinuation.GraphRange
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial and angular rates of the scale factor -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

def dist0 (x : Space) := ‖x‖

theorem dist0_diff (hx : x ≠ 0) : DifferentiableAt ℝ dist0 x :=
  differentiableAt_id.norm ℝ hx

theorem dist0_bound (x v : Space) : |fderiv ℝ dist0 x v| ≤ ‖v‖ := by
  have h : LipschitzWith 1 dist0 := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  rw [← Real.norm_eq_abs]
  have hh : ‖fderiv ℝ dist0 x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ h
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hh)

theorem dist0_radial (hx : x ≠ 0) : fderiv ℝ dist0 x x = ‖x‖ := by
  have hd := (dist0_diff hx).hasFDerivAt.hasLineDerivAt x
  have he : (fun t : ℝ => dist0 (x+t • x)) =ᶠ[𝓝 0] (fun t : ℝ => (1+t)*‖x‖) := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
    rw [dist0,show x+t • x = (1+t) • x by rw [add_smul,one_smul],
      norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+t)]
  have h := (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const ‖x‖).congr_of_eventuallyEq he
  simpa only [one_mul] using hd.unique h

theorem Margin.ratio_bound (W : Margin G) (h : Near S x) (v : Space) :
    |fderiv ℝ W.ratio x v| * ‖x‖ ≤ 2*S.amplitude*‖v‖ := by
  have hr := ((W.ratio_smooth h).differentiableAt (by simp)).hasFDerivAt
  have he : W.ratio * dist0 =ᶠ[𝓝 x] W.graph := by
    filter_upwards [eventually_ne_nhds h.1] with y hy
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)
  have hd := congrArg (fun L : Space →L[ℝ] ℝ => L v)
    (((hr.mul (dist0_diff h.1).hasFDerivAt).fderiv.symm).trans he.fderiv_eq)
  change W.ratio x * (fderiv ℝ dist0 x v) + ‖x‖ * (fderiv ℝ W.ratio x v) =
    fderiv ℝ W.graph x v at hd
  obtain ⟨hl,hu⟩ := W.ratio_range h
  have h' : ‖x‖ * fderiv ℝ W.ratio x v =
      fderiv ℝ W.graph x v - W.ratio x * fderiv ℝ dist0 x v := by linarith
  rw [mul_comm,← abs_of_nonneg (norm_nonneg x),← abs_mul,h']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (S.base_pos.trans_le hl)]
  have hb := mul_le_mul hu (dist0_bound x v) (abs_nonneg _) S.amp_pos.le
  have hg : |fderiv ℝ W.graph x v| ≤ S.amplitude*‖v‖ := W.gradient h v
  linarith

open Real

theorem transition_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r : ℝ, |deriv smoothTransition r| ≤ M := by
  have h := smoothTransition.contDiff (n := (⊤:ℕ∞))
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (h.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 L,le_max_left _ _,fun r => ?_⟩
  have hn : (0:ℝ) ≤ max 1 L := zero_le_one.trans (le_max_left _ _)
  by_cases hr : r ∈ Icc (0:ℝ) 1
  · exact (hL r hr).trans (le_max_right _ _)
  have hh : ∃ a, smoothTransition =ᶠ[𝓝 r] fun _ => a := by
    by_cases hl : r < 0
    · exact ⟨0,(gt_mem_nhds hl : ∀ᶠ x in 𝓝 r, x < 0).mono fun _ h' =>
        smoothTransition.zero_of_nonpos h'.le⟩
    have hu : 1 < r := lt_of_not_ge fun hu => hr ⟨le_of_not_gt hl,hu⟩
    exact ⟨1,(lt_mem_nhds hu : ∀ᶠ x in 𝓝 r, 1 < x).mono fun _ h' =>
      smoothTransition.one_of_one_le h'.le⟩
  obtain ⟨a,ha⟩ := hh
  rw [ha.deriv_eq,deriv_const,abs_zero]
  exact hn

end Travel

end TruthMines.Results.VacuumPastContinuation
