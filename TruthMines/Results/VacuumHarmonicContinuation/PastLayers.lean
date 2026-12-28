module

public import TruthMines.Results.VacuumHarmonicContinuation.PastThreshold
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating the past excursion inequality in the level variable -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

variable {a b t l m : ℝ} {f : ℝ → ℝ}

theorem layers (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ f t) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Ici 0)) (hk' : ∀ x ∈ Ici 0, 0 ≤ k x) :
    0 ≤ ∫ t in a..b, ∫ x in (0:ℝ)..peak a f t, k x * (f t - x) := by
  obtain ⟨A,hA⟩ := (isCompact_Icc.image_of_continuousOn (peak_cont hf)).bddAbove
  let Z := Icc (0:ℝ) A ×ˢ Icc a b
  let D := {z : ℝ × ℝ | z ∈ Z ∧ z.1 ≤ peak a f z.2}
  let F (z : ℝ × ℝ) := k z.1 * (f z.2-z.1)
  have hd : IsClosed D :=
    (isClosed_Icc.prod isClosed_Icc).isClosed_le continuousOn_fst
      ((peak_cont hf).comp continuousOn_snd fun _ hz => hz.2)
  have hc : ContinuousOn F Z :=
    (hk.comp continuousOn_fst (fun _ h => h.1.1)).mul
      ((hf.comp continuousOn_snd (fun _ h => h.2)).sub continuousOn_fst)
  have hi : Integrable (D.indicator F)
      ((volume.restrict (Icc (0:ℝ) A)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hd.measurableSet
  have hswap := integral_integral_swap (f := fun x t => D.indicator F (x,t)) hi
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  have hh : (∫ t in Icc a b, ∫ x in (0:ℝ)..peak a f t, k x * (f t - x)) =
      ∫ t in Icc a b, ∫ x in Icc (0:ℝ) A, D.indicator F (x,t) := by
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro t ht
    have h₁ := (hn t ht).trans (peak_self hf ht)
    have h₂ : peak a f t ≤ A := hA ⟨t,ht,rfl⟩
    have he : (fun x => D.indicator F (x,t)) =
        (Icc 0 (peak a f t)).indicator (fun x => k x*(f t-x)) := by
      funext x
      have h₃ : (x,t) ∈ D ↔ x ∈ Icc 0 (peak a f t) := by
        exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h => ⟨⟨⟨h.1,h.2.trans h₂⟩,ht⟩,h.2⟩⟩
      simp only [indicator,h₃,F]
    dsimp only
    rw [he,setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc_right h₂),
      intervalIntegral.integral_of_le h₁,integral_Icc_eq_integral_Ioc]
  rw [hh,← hswap]
  refine setIntegral_nonneg measurableSet_Icc (fun x hx => ?_)
  have he : (fun t => D.indicator F (x,t)) = fun t => k x * excess a b f x t := by
    funext t
    have hz : (x,t) ∈ D ↔ t ∈ {s | s ∈ Icc a b ∧ x ≤ peak a f s} :=
      ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hx,h.1⟩,h.2⟩⟩
    by_cases h : (x,t) ∈ D
    · rw [indicator_of_mem h,excess,indicator_of_mem (hz.mp h)]
    rw [indicator_of_notMem h,excess,indicator_of_notMem (mt hz.mpr h),mul_zero]
  rw [he,integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact mul_nonneg (hk' x hx.1) (threshold hab hf x)

end Past

end TruthMines.Results.VacuumHarmonicContinuation
