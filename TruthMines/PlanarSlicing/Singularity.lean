module

public import TruthMines.PlanarSlicing.LineTest
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Uniform local integrability in the plane

All logarithms in the approximation argument are integrated against
plane volume. The laws being compared need no regularity.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

def invBudget := ∫ u in ball (0:ℂ) 8, ‖u‖⁻¹

lemma invBudget_nonneg : 0 ≤ invBudget := integral_nonneg (fun _ => by positivity)

lemma inv_ball : IntegrableOn (fun u : ℂ => ‖u‖⁻¹) (ball (0:ℂ) 8) := by
  apply (integrableOn_fun_norm_addHaar volume (f := fun t => t⁻¹)).mpr
  refine (integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne).congr_fun ?_ measurableSet_Ioo
  intro t ht
  simp [Complex.finrank_real_complex, ht.1.ne']

lemma patch_inv {x : ℂ} (hx : ‖x‖ ≤ 2) :
    Integrable (fun y => ‖x-y‖⁻¹) patch ∧ (∫ y, ‖x-y‖⁻¹ ∂patch) ≤ invBudget := by
  let f := (ball (0:ℂ) 8).indicator (fun u => ‖u‖⁻¹)
  have hi : Integrable f := (integrable_indicator_iff measurableSet_ball).mpr inv_ball
  have hj : Integrable (fun y => f (x-y)) :=
    ((volume.measurePreserving_sub_left x).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (fun y => f (x-y)) =ᵐ[patch] fun y => ‖x-y‖⁻¹ := by
    filter_upwards [patch_ae] with y hy
    exact indicator_of_mem (by
      rw [mem_ball, dist_zero_right]
      exact (norm_sub_le ..).trans_lt (by linarith)) _
  refine ⟨(hj.mono_measure Measure.restrict_le_self).congr he, ?_⟩
  rw [← integral_congr_ae he]
  refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun y =>
    indicator_nonneg (fun _ _ => by positivity) _) hj).trans ?_
  rw [integral_sub_left_eq_self, integral_indicator measurableSet_ball]
  exact le_rfl

def logBudget := patch.real univ * 8 + invBudget

lemma log_le_inv (t : ℝ) (ht : 0 ≤ t) (h8 : t ≤ 8) : |log t| ≤ 8 + t⁻¹ := by
  rcases ht.eq_or_lt with rfl|ht
  · norm_num
  have H := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at H
  exact abs_le.mpr ⟨by linarith, by linarith [log_le_sub_one_of_pos ht, inv_pos.mpr ht]⟩

lemma patch_log {x : ℂ} (hx : ‖x‖ ≤ 2) :
    Integrable (fun y => log ‖x-y‖) patch ∧ (∫ y, |log ‖x-y‖| ∂patch) ≤ logBudget := by
  obtain ⟨hi,hb⟩ := patch_inv hx
  have hm := (integrable_const (8:ℝ)).add hi
  have h : ∀ᵐ y ∂patch, ‖log ‖x-y‖‖ ≤ 8 + ‖x-y‖⁻¹ := by
    filter_upwards [patch_ae] with y hy
    rw [Real.norm_eq_abs]
    exact log_le_inv _ (norm_nonneg _) ((norm_sub_le ..).trans (by linarith))
  have hj : Integrable (fun y => log ‖x-y‖) patch :=
    hm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) h
  refine ⟨hj, (integral_mono_ae hj.abs hm (by
    filter_upwards [h] with y hy
    rw [Real.norm_eq_abs] at hy
    exact hy)).trans ?_⟩
  simp only [Pi.add_apply, integral_add (integrable_const _) hi, integral_const, smul_eq_mul]
  exact add_le_add le_rfl hb

end TruthMines.PlanarSlicing
