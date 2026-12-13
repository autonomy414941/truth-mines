module

public import TruthMines.PlanarSlicing.Translation

/-!
# An exact potential identity

Taking a circular difference of the envelope and then integrating
against the logarithm gives a convolution with a compactly supported
kernel. Its value at zero is immaterial for plane volume.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

def kernel (s : ℝ) (u : ℂ) := log (max s ‖u‖) - log ‖u‖

namespace Obstacle

variable (b : Obstacle) {s : ℝ}

lemma mean_log_int (s : ℝ) (x : Disk) :
    Integrable (fun y => b.mean s y * log ‖(x:ℂ)-y‖) patch ∧
    (∫ y, b.mean s y * log ‖(x:ℂ)-y‖ ∂patch) =
      ∫ z, ∫ y, b.envelope (y+s • z) * log ‖(x:ℂ)-y‖ ∂patch ∂directions := by
  let f (z y : ℂ) := b.envelope (y+s • z) * log ‖(x:ℂ)-y‖
  have hf : Integrable (Function.uncurry f) (directions.prod patch) :=
    b.envelope_mul (X := fun p : ℂ × ℂ => p.2+s • p.1) (by fun_prop)
      ((patch_log (disk_two x)).1.comp_snd directions)
  constructor
  · simpa only [Function.uncurry_apply_pair, f, integral_mul_const, mean] using hf.integral_prod_right
  · rw [integral_integral_swap hf]
    simp only [f, integral_mul_const, mean]

lemma mean_log (hs : 0 < s) (h1 : s ≤ 1) (x : Disk) :
    (∫ y, b.mean s y * log ‖(x:ℂ)-y‖ ∂patch) =
    ∫ y, b.envelope y * log (max s ‖(x:ℂ)-y‖) ∂patch := by
  let f (z y : ℂ) := b.envelope y * log ‖(x:ℂ)+s • z-y‖
  have hf : Integrable (Function.uncurry f) (directions.prod patch) :=
    b.envelope_mul measurable_snd (log_moving hs h1 x)
  rw [(b.mean_log_int s x).2]
  refine Eq.trans (integral_congr_ae (g := fun z => ∫ y, f z y ∂patch)
    (unit_ae.mono fun z hz => b.translate x (step_le hs h1 hz))) ?_
  rw [integral_integral_swap hf]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [f, integral_const_mul, show ∀ z : ℂ, (x:ℂ)+s • z-y = (x:ℂ)-y+s • z from
    fun _ => by ring, angular_log _ hs]

lemma potential_identity (hs : 0 < s) (h1 : s ≤ 1) (x : Disk) :
    s^2 * potential (b.density s) x =
    ∫ u, b.envelope ((x:ℂ)-u) * kernel s u := by
  have hi := (b.mean_log_int s x).1
  have hj : Integrable (fun y => b.envelope y * log ‖(x:ℂ)-y‖) patch :=
    b.envelope_mul measurable_id (patch_log (disk_two x)).1
  have hk : Integrable (fun y => b.envelope y * log (max s ‖(x:ℂ)-y‖)) patch := by
    have hc := b.envelope_continuous
    apply patch_int
    fun_prop (disch := intros; exact (lt_of_lt_of_le hs (le_max_left ..)).ne')
  calc
    _ = ∫ y, b.mean s y * log ‖(x:ℂ)-y‖ - b.envelope y * log ‖(x:ℂ)-y‖ ∂patch := by
      rw [potential, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      unfold density
      field_simp
    _ = ∫ y, b.envelope y * kernel s ((x:ℂ)-y) ∂patch := by
      rw [integral_sub hi hj, b.mean_log hs h1, ← integral_sub hk hj]
      simp only [kernel, mul_sub]
    _ = ∫ y, b.envelope y * kernel s ((x:ℂ)-y) := by
      simpa only [add_zero] using b.patch_full (d := 0) (by simp)
        (fun y => kernel s ((x:ℂ)-y))
    _ = _ := by
      rw [← integral_sub_left_eq_self (fun u => b.envelope ((x:ℂ)-u) * kernel s u) volume (x:ℂ)]
      simp only [sub_sub_cancel]

end Obstacle

end TruthMines.PlanarSlicing
