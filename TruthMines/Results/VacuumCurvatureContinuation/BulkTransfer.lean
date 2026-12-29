module

public import TruthMines.Results.VacuumCurvatureContinuation.RadialGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Time integrability of the whole-ball square mean -/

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

variable {R t b C : ℝ} {f g : V → ℝ}

theorem cross_cont (hg : ContinuousOn g (cone R)) (hb : b ∈ Time.span R) :
    ContinuousOn (crossTime g).uncurry (Icc (-R) b ×ˢ Icc (-R) b) := by
  let K := Icc (-R) b ×ˢ Icc (-R) b
  have hc : ContinuousOn (fun p : ℝ × ℝ => ratio p.1 p.2) K :=
    continuousOn_fst.neg.div continuousOn_snd.neg
      fun _ h => (neg_pos.mpr (Time.earlier hb h.2).2).ne'
  refine ContinuousOn.mul (gate_cont.comp_continuousOn hc) ?_
  refine peak_cont (F := fun p : ℝ × ℝ => profile g p.2) (r := fun p => ratio p.1 p.2)
    (isCompact_Icc.prod isCompact_Icc)
    (on_profile hg continuousOn_snd (fun _ h => Time.earlier hb h.2)) hc ?_
  intro p h
  exact div_pos (neg_pos.mpr (Time.earlier hb h.1).2) (neg_pos.mpr (Time.earlier hb h.2).2)

theorem cross_extend (hg : ContinuousOn g (cone R)) (hb : b ∈ Time.span R)
    (ht : t ∈ Icc (-R) b) :
    (∫ s in (-R)..t, traceRms g t 1 s) ≤ ∫ s in (-R)..b, crossTime g t s := by
  have hc : ContinuousOn (crossTime g t) (Icc (-R) b) :=
    (cross_cont hg hb).comp (f := fun s => (t,s)) (by fun_prop) fun _ h => ⟨ht,h⟩
  have he : (∫ s in (-R)..t, traceRms g t 1 s) = ∫ s in (-R)..t, crossTime g t s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    rw [traceRms,mul_one,crossTime,gated,gate_one
      (ratio_mem (Time.earlier hb ht).2 hs.2).2,one_mul]
  rw [he]
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
    (hc.intervalIntegrable_of_Icc hb.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact mul_nonneg (le_max_left _ _)
    (peak_nn (profile_cont hg (Time.earlier hb (Ioc_subset_Icc_self hs))) _)

theorem bulk_transfer (hf : ContinuousOn f (cone R)) (hg : ContinuousOn g (cone R))
    (hc : 0 ≤ C) (h : Time.Budget R (cost g))
    (he : ∀ t ∈ Time.span R, peakRms (profile f t) 1 ≤ C + ∫ s in (-R)..t, traceRms g t 1 s) :
    Time.Budget R (bulk f) := by
  obtain ⟨B,hB⟩ := h.finite
  refine ⟨h.positive,bulk_cont hf,fun _ _ => two_nn _,R*C+B,fun b hb => ?_⟩
  have h₁ (t : ℝ) (ht : t ∈ Icc (-R) b) :
      bulk f t ≤ C + ∫ s in (-R)..b, crossTime g t s := by
    have hs := Time.earlier hb ht
    have hm := at_origin (profile_cont hf hs) le_rfl
    rw [one_pow,Real.sqrt_one,mul_one] at hm
    exact hm.trans ((he _ hs).trans (add_le_add le_rfl (cross_extend hg hb ht)))
  refine (rectangle_le hb.1 hb.1 (cross_cont hg hb) (Time.local_int (bulk_cont hf) hb)
    (Time.local_int h.smooth hb) h₁ (fun _ hs => gate_change hg hb hs)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hb.2]) hc) (hB _ hb)

end Average

end TruthMines.Results.VacuumCurvatureContinuation
