module

public import TruthMines.Results.VacuumCurvatureContinuation.Fourth
public import TruthMines.Results.VacuumCurvatureContinuation.Operator
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Integrability of the averaged segment kernel -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Average

open TruthMines.VacuumShrinkingEndContinuation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f g : Space → ℝ} {x : Space} {a b : ℝ}

theorem line_norm {G : ℝ → Z} (hg : ContinuousOn g ball) (hx : x ∈ ball)
    {u : Space} (hu : u ∈ ball)
    (he : ∀ s ∈ Icc (0:ℝ) 1, ‖G s‖ ≤ b * g (mix s x u)) :
    ‖∫ s in Icc (0:ℝ) 1, G s‖ ≤ b * ∫ s in (0:ℝ)..1, g (mix s x u) := by
  have hc : ContinuousOn (fun s => g (mix s x u)) (Icc (0:ℝ) 1) :=
    hg.comp (by unfold mix; fun_prop) (fun _ h => mix_ball hx hu h)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hc.const_mul b).integrableOn_compact isCompact_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact he _ hs

theorem line_kernel (hg : ContinuousOn g ball) (hx : x ∈ ball) :
    (∫ s in (0:ℝ)..1, ∫ u in ball, g (mix s x u)) ≤ 4 * (cBall^2 * four g) := by
  have hc : ContinuousOn (fun q : ℝ × Space => g (mix q.1 x q.2))
      (Icc (0:ℝ) 1 ×ˢ ball) :=
    hg.comp (by unfold mix; fun_prop) (fun _ h => mix_ball hx h.2 h.1)
  have hd := continuousOn_setIntegral_closedBall isCompact_Icc 0 1 hc
  have hm (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      (∫ u in ball, g (mix s x u)) ≤ (cBall^2 * four g)*s^(-3/4:ℝ) := by
    have h₁ : s ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hs
    have h₂ : ContinuousOn (fun u => g (mix s x u)) ball :=
      hg.comp (by unfold mix; fun_prop) (fun _ h => mix_ball hx h h₁)
    rw [mul_assoc]
    exact (mass_four h₂).trans (mul_le_mul_of_nonneg_left
      (sample_bound_four hg hx h₁ hs.1) (sq_nonneg _))
  refine (kernel_bound zero_lt_one hd (by norm_num : (-1:ℝ) < -3/4) hm).trans_eq ?_
  rw [Real.one_rpow]
  ring

def lineCost := vol⁻¹ * cBall^2

theorem cost_positive : 0 < lineCost := mul_pos (inv_pos.mpr vol_pos) (pow_pos cBall_pos _)

theorem mean_norm {G : Space → Z} (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hx : x ∈ ball) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ u ∈ ball, ‖G u‖ ≤ a*f u + b*∫ s in (0:ℝ)..1, g (mix s x u)) :
    ‖vol⁻¹ • ∫ u in ball, G u‖ ≤ lineCost * (a * four f + 4*b * four g) := by
  let L := fun u s => g (mix s x u)
  have hL : ContinuousOn L.uncurry (ball ×ˢ Icc (0:ℝ) 1) :=
    hg.comp (by unfold mix; fun_prop) (fun _ h => mix_ball hx h.1 h.2)
  have hc : ContinuousOn (fun u => ∫ s in (0:ℝ)..1, L u s) ball :=
    continuousOn_intervalIntegral_compact ball_compact zero_le_one hL
  have hfi := (hf.const_mul a).integrableOn_compact (μ := volume) ball_compact
  have hgi := (hc.const_mul b).integrableOn_compact (μ := volume) ball_compact
  have hj : ‖∫ u in ball, G u‖ ≤
      ∫ u in ball, (a*f u + b*∫ s in (0:ℝ)..1, L u s) := by
    apply norm_integral_le_of_norm_le (hfi.add hgi)
    filter_upwards [ae_restrict_mem ball_compact.measurableSet] with u hu
    exact he u hu
  rw [integral_add hfi hgi,integral_const_mul,integral_const_mul,swap_time zero_le_one hL] at hj
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vol_pos)]
  have hm := hj.trans (add_le_add (mul_le_mul_of_nonneg_left (mass_four hf) ha)
    (mul_le_mul_of_nonneg_left (line_kernel hg hx) hb))
  refine (mul_le_mul_of_nonneg_left hm (inv_pos.mpr vol_pos).le).trans_eq ?_
  unfold lineCost
  ring

end Average

end TruthMines.Results.VacuumCurvatureContinuation
