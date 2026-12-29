module

public import TruthMines.Results.VacuumCurvatureContinuation.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Spatial scale transfer at a fixed terminal time -/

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

open TruthMines.VacuumShrinkingEndContinuation
namespace Average

variable {R t s C a : ℝ} {f g : V → ℝ}

theorem trace_scale (hg : ContinuousOn g (cone R)) (ht : t ∈ Time.span R)
    (hs : s ∈ Icc (-R) t) (ha : a ∈ Ioc (0:ℝ) 2) :
    (∫ r in a..2, (-t)*traceRms g t r s) ≤ cost g s := by
  have he := Time.earlier ht hs
  have hp := neg_pos.mpr ht.2
  have hq := neg_pos.mpr he.2
  have hu := ratio_mem ht.2 hs.2
  rw [intervalIntegral.integral_const_mul]
  unfold traceRms
  rw [intervalIntegral.integral_comp_mul_left _ hu.1.ne',smul_eq_mul,← mul_assoc,
    show (-t)*(ratio t s)⁻¹ = -s by rw [ratio,inv_div,mul_div_cancel₀ _ hp.ne']]
  exact mul_le_mul_of_nonneg_left (part_scales (profile_cont hg he)
    (mul_nonneg hu.1.le ha.1.le) (mul_le_mul_of_nonneg_left ha.2 hu.1.le)
    (mul_le_of_le_one_left (by norm_num) hu.2)) hq.le

theorem scale_transfer (hf : ContinuousOn f (cone R)) (hg : ContinuousOn g (cone R))
    (ht : t ∈ Time.span R) (hc : 0 ≤ C)
    (he : ∀ r : ℝ, 0 < r →
      peakRms (profile f t) r ≤ C + ∫ s in (-R)..t, traceRms g t r s) :
    cost f t ≤ 2*((-t)*C) + Time.total R (cost g) t := by
  have hp := neg_pos.mpr ht.2
  have hf' := profile_cont hf ht
  have h₂ : (0:ℝ) < 2 := by norm_num
  unfold cost moment scales
  rw [← intervalIntegral.integral_const_mul]
  apply remove_strip h₂ ((peak_integrable hf' le_rfl h₂.le).const_mul _)
  intro a ha
  have hj : ContinuousOn (fun p : ℝ × ℝ => traceRms g t p.1 p.2)
      (Icc a 2 ×ˢ Icc (-R) t) :=
    trace_cont (isCompact_Icc.prod isCompact_Icc) hg continuousOn_const continuousOn_fst
      continuousOn_snd (fun _ h => Time.earlier ht h.2) (fun _ _ => ht.2)
        (fun _ h => ha.1.trans_le h.1.1)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (sub_le_self 2 ha.1.le)
    (mul_nonneg hp.le hc)) le_rfl)
  refine rectangle_le (F := fun r s => (-t)*traceRms g t r s) ha.2 ht.1
    (hj.const_mul _) ((peak_integrable hf' ha.1.le ha.2).const_mul _)
    (Time.local_int (cost_cont hg) ht) ?_ (fun _ hs => trace_scale hg ht hs ha)
  intro r hr
  rw [intervalIntegral.integral_const_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (he _ (ha.1.trans_le hr.1)) hp.le

end Average

end TruthMines.Results.VacuumCurvatureContinuation
