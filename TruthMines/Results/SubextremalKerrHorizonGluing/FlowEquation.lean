module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricFlow

/-!
# The inhomogeneous transport equation in a Banach space
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


open MeasureTheory

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a : X → ℝ} {A : X × ℝ → Y →L[ℝ] Y} {F : X × ℝ → Y} {y : X → Y}
    (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (hF : ContDiff ℝ ∞ F)

theorem flow_integral (y : X → Y) (x : X) (t : ℝ) :
    flow ha hA hF y (x,t) = y x + ∫ s : ℝ in (a x)..t,
      A (x,s) (flow ha hA hF y (x,s)) + F (x,s) := by
  let g := fun s => A (x,s) (flow ha hA hF y (x,s)) + F (x,s)
  have he := source_spec (sample ha hA (x,t)) (sample ha hF (x,t)) (y x) last
  refine he.trans (congrArg (y x + ·) ?_)
  have hi := intervalIntegral.smul_integral_comp_mul_add
    (a := (0:ℝ)) (b := (1:ℝ)) g (t-a x) (a x)
  rw [mul_zero, zero_add, mul_one, sub_add_cancel, ← intervalIntegral.integral_smul] at hi
  refine Eq.trans ?_ hi
  refine intervalIntegral.integral_congr fun r hr => ?_
  change r ∈ uIcc (0 : ℝ) 1 at hr
  rw [uIcc_of_le zero_le_one] at hr
  have h := flow_on_segment ha hA hF y x t (time r)
  rw [coe_time hr] at h
  rw [sample_apply, sample_apply, coe_time hr, smul_apply]
  unfold g
  rw [h, smul_add]
  rfl

@[simp] theorem flow_init (y : X → Y) (x : X) :
    flow ha hA hF y (x,a x) = y x := by
  rw [flow_integral, intervalIntegral.integral_same, add_zero]

theorem flow_deriv (hy : ContDiff ℝ ∞ y) (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => flow ha hA hF y (x,s))
      (A (x,t) (flow ha hA hF y (x,t)) + F (x,t)) t := by
  let g := fun s => A (x,s) (flow ha hA hF y (x,s)) + F (x,s)
  have hc : Continuous (fun s : ℝ => (x,s)) := continuous_const.prodMk continuous_id
  have hg : Continuous g := ((hA.continuous.comp hc).clm_apply
    ((flow_smooth ha hA hF hy).continuous.comp hc)).add (hF.continuous.comp hc)
  have hm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    hg.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (mem_univ t)
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (a x) t)
    hm hg.continuousAt
  exact (hd.const_add (y x)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => flow_integral ha hA hF y x r)

end TruthMines.SubextremalKerrHorizonGluing.Parametric
