module

public import TruthMines.Results.VacuumCurvatureContinuation.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exchanging the scale and time integrals on compact rectangles -/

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

variable {a b c d C : ℝ} {F : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem rectangle_le (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F.uncurry (Icc a b ×ˢ Icc c d))
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume c d)
    (hi : ∀ x ∈ Icc a b, f x ≤ C + ∫ y in c..d, F x y)
    (hj : ∀ y ∈ Icc c d, (∫ x in a..b, F x y) ≤ g y) :
    (∫ x in a..b, f x) ≤ (b-a)*C + ∫ y in c..d, g y := by
  have hc : ContinuousOn (fun x => ∫ y in c..d, F x y) (Icc a b) :=
    continuousOn_intervalIntegral_compact isCompact_Icc hcd hF
  have hd : ContinuousOn (fun y => ∫ x in a..b, F x y) (Icc c d) :=
    continuousOn_intervalIntegral_compact (F := fun q => F q.2 q.1) isCompact_Icc hab
      (hF.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩))
  have he : (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
    simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
      ← integral_Icc_eq_integral_Ioc]
    apply integral_integral_swap
    rw [Measure.prod_restrict]
    exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine (intervalIntegral.integral_mono_on hab hf
    ((hc.const_add C).intervalIntegrable_of_Icc hab) hi).trans ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hc.intervalIntegrable_of_Icc hab),intervalIntegral.integral_const,smul_eq_mul,he]
  exact add_le_add le_rfl (intervalIntegral.integral_mono_on hcd
    (hd.intervalIntegrable_of_Icc hcd) hg hj)

theorem remove_strip (hb : 0 < b) (hf : IntervalIntegrable f volume 0 b)
    (he : ∀ a ∈ Ioc (0:ℝ) b, (∫ x in a..b, f x) ≤ C) :
    (∫ x in (0:ℝ)..b, f x) ≤ C := by
  have hi : IntegrableOn f (uIcc 0 b) volume := by
    rw [uIcc_of_le hb.le,integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hf
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hb.le] at hc
  apply le_of_tendsto ((hc 0 (left_mem_Icc.mpr hb.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hb)))
  filter_upwards [Ioc_mem_nhdsGT hb] with a ha
  exact he _ ha

end Average

end TruthMines.Results.VacuumCurvatureContinuation
