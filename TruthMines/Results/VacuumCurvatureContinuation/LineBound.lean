module

public import TruthMines.Results.VacuumCurvatureContinuation.ScaleSample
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

def lineCost := vol⁻¹ * cBall

theorem cost_positive : 0 < lineCost := mul_pos (inv_pos.mpr vol_pos) cBall_pos

theorem mean_norm {G : Space → Z} (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hx : x ∈ ball) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ u ∈ ball, ‖G u‖ ≤ a*f u + b*∫ s in (0:ℝ)..1, g (mix s x u)) :
    ‖vol⁻¹ • ∫ u in ball, G u‖ ≤ lineCost * (a * two f + b * scales g) := by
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
  have hm := hj.trans (add_le_add (mul_le_mul_of_nonneg_left (mass_two hf) ha)
    (mul_le_mul_of_nonneg_left (line_scales hg hx) hb))
  refine (mul_le_mul_of_nonneg_left hm (inv_pos.mpr vol_pos).le).trans_eq ?_
  unfold lineCost
  ring

end Average

end TruthMines.Results.VacuumCurvatureContinuation
