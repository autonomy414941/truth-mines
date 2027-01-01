module

public import TruthMines.Results.MomentSlicing.Extension

/-!
# Passing to unbounded inputs before estimating a single scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d n m : ℕ} [NeZero d] {A : Slab d n} {V : Submodule ℝ (Space d)}
  {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L R : ℝ}

def read (μ : Measure (Space d)) (L : ℝ) (f : Test d) := ∫ x, f (L⁻¹ • x) ∂μ

lemma read_limit (μ : Measure (Space d)) [IsProbabilityMeasure μ] (L : ℝ) {f : Test d} {B : ℝ}
    (hf : vanishes f B) :
    Tendsto (fun U : ℝ => ∫ z, dilate (U/L) f z.val ∂trunc μ U) atTop (𝓝 (read μ L f)) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space d) B).exists_bound_of_continuousOn
    f.continuous.continuousOn
  have hb (x : Space d) : ‖f x‖ ≤ max C 0 := by
    rcases le_or_gt ‖x‖ B with h|h
    · exact (hC x (mem_closedBall.mpr (by rwa [dist_zero_right]))).trans (le_max_left ..)
    rw [hf _ h,norm_zero]
    exact le_max_right ..
  have hc (U : ℝ) : Continuous (fun z : Disk d => dilate (U/L) f z.val) := by fun_prop
  simp_rw [fun U => trunc_integral μ U (hc U)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => max C 0)
    (Eventually.of_forall fun U => by fun_prop) (Eventually.of_forall fun U =>
      ae_of_all _ fun x => hb _) (integrable_const _)
  refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ‖x‖] with U h
  rw [div_eq_inv_mul,mul_smul,unclip h]

theorem whole_scale (hinv : LocalInverse A m V) (hμ : First μ) (hν : First ν)
    (i : ℕ) (hL : 0 < L) (hR : 0 < R) {f : Test d} (hf : vanishes f (5*R))
    {D : ℝ} (hD : 0 < D) (h : ∀ x y, |f x - f y| ≤ D * dist x y) :
    scale i^m * |read μ L (A.smooth (scale i) f) - read ν L (A.smooth (scale i) f)| ≤
      64^(m+1) * R^m * D * (average μ ν V / L) := by
  have hs := A.smooth_vanishes (scale_pos i) hf
  have ha := ((read_limit μ L hs).sub (read_limit ν L hs)).abs.const_mul (scale i ^ m)
  have hb := (((first_loss_limit hμ).add (first_loss_limit hν)).const_add (average μ ν V)).div_const L
  simp only [add_zero] at hb
  refine le_of_tendsto_of_tendsto ha (hb.const_mul (64^(m+1) * R^m * D)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U hU
  refine (hinv (trunc μ U) (trunc ν U) i (div_pos hU hL) hR hf hD h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (trunc_sliced V hμ hν hU) hL.le

end TruthMines.MomentSlicing
