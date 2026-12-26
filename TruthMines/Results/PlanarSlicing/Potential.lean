module

public import TruthMines.Results.PlanarSlicing.Average
public import TruthMines.Results.PlanarSlicing.Singularity

/-!
# Uniform approximation of the plane logarithmic potential
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

def potential (g : ℂ → ℝ) (x : Disk) :=
  ∫ y, g y * log ‖(x:ℂ)-y‖ ∂patch

lemma disk_two (x : Disk) : ‖(x:ℂ)‖ ≤ 2 := (disk_bound x).trans (by norm_num)

lemma potential_int (hg : Bounded g) (x : Disk) :
    Integrable (fun y => g y * log ‖(x:ℂ)-y‖) patch := by
  have hm := hg.continuous.measurable
  apply (((patch_log (disk_two x)).1.abs).const_mul 2).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop)
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg.bound _) (abs_nonneg _)

lemma approximation (hh : 0 < h) (hg : Bounded g) (x : Disk) :
    |regularized h g x - potential g x| ≤ 4*h * invBudget := by
  have hm := hg.continuous
  have hs : Continuous (shift h) := by unfold shift radius; fun_prop
  have hi : Integrable (fun y => g y * log (shift h ((x:ℂ)-y))) patch := by
    apply patch_int
    fun_prop (disch := intros; exact (shift_pos hh _).ne')
  obtain ⟨hj,hb⟩ := patch_inv (disk_two x)
  rw [regularized, potential, ← integral_sub hi (potential_int hg x), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.const_mul (4*h)) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne (x:ℂ))] with y hy
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact (mul_le_mul (hg.bound y) (shift_error hh (sub_ne_zero.mpr hy.symm))
      (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end TruthMines.Results.PlanarSlicing
