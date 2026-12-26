module

public import TruthMines.Results.PlanarSlicing.Density

/-!
# Translating the circular average onto the logarithm

The new singularity moves with the direction. Integrate first on the
patch, using the same logarithmic budget at every center within distance
two of the origin.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable {s : ℝ} {z : ℂ}

lemma step_le (hs : 0 < s) (h1 : s ≤ 1) (hz : ‖z‖ = 1) : ‖s • z‖ ≤ 1 := by
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hz, mul_one]

lemma log_moving (hs : 0 < s) (h1 : s ≤ 1) (x : Disk) :
    Integrable (fun p : ℂ × ℂ => log ‖(x:ℂ)+s • p.1-p.2‖) (directions.prod patch) := by
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => log ‖(x:ℂ)+s • p.1-p.2‖)
      (directions.prod patch) := by apply Measurable.aestronglyMeasurable; fun_prop
  have hx (z : ℂ) (hz : ‖z‖ = 1) : ‖(x:ℂ)+s • z‖ ≤ 2 :=
    (norm_add_le ..).trans (by linarith [disk_bound x, step_le hs h1 hz])
  apply (integrable_prod_iff hm).mpr
  refine ⟨unit_ae.mono fun z hz => (patch_log (hx z hz)).1, ?_⟩
  apply Integrable.of_bound hm.norm.integral_prod_right' logBudget
  filter_upwards [unit_ae] with z hz
  simp only [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact (patch_log (hx z hz)).2

namespace Obstacle

variable (b : Obstacle)

lemma envelope_mul {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {X : A → ℂ} {f : A → ℝ} (hm : Measurable X) (hi : Integrable f μ) :
    Integrable (fun a => b.envelope (X a) * f a) μ := by
  have h := b.envelope_continuous.measurable.comp hm
  apply (hi.abs.const_mul 4).mono' (h.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  exact ae_of_all _ fun a => by
    rw [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, abs_mul, abs_of_nonneg (b.envelope_nonneg _)]
    exact mul_le_mul_of_nonneg_right (b.envelope_bound _) (abs_nonneg _)

lemma patch_full {d : ℂ} (hd : ‖d‖ ≤ 1) (f : ℂ → ℝ) :
    (∫ y, b.envelope (y+d) * f y ∂patch) = ∫ y, b.envelope (y+d) * f y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [mem_closedBall, dist_zero_right, not_le] at hy
  have h := norm_sub_le (y+d) d
  rw [add_sub_cancel_right] at h
  have hv : 4 ≤ ‖y+d‖ := by linarith
  rw [b.envelope_vanish _ hv, zero_mul]

lemma translate (x : Disk) {d : ℂ} (hd : ‖d‖ ≤ 1) :
    (∫ y, b.envelope (y+d) * log ‖(x:ℂ)-y‖ ∂patch) =
    ∫ y, b.envelope y * log ‖(x:ℂ)+d-y‖ ∂patch := by
  have he := b.patch_full (d := 0) (by simp) (fun y => log ‖(x:ℂ)+d-y‖)
  simp only [add_zero] at he
  rw [b.patch_full hd, he, ← integral_add_right_eq_self
    (fun y => b.envelope y * log ‖(x:ℂ)+d-y‖) d]
  simp only [add_sub_add_right_eq_sub]

end Obstacle

end TruthMines.Results.PlanarSlicing
