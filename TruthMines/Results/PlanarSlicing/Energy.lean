module

public import TruthMines.Results.PlanarSlicing.Line

/-!
# Scale-independent angular energy

A pointwise bound on a conjugate integral gives an angular mean-square
bound on the slope, uniformly in the point, the smoothing scale, and
the bounded density.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

structure Bounded (g : ℂ → ℝ) : Prop where
  continuous : Continuous g
  bound : ∀ y, |g y| ≤ 2

def field (h : ℝ) (g : ℂ → ℝ) (z : ℂ) (t : ℝ) :=
  ∫ y, g y * slope h (t-⟪y,z⟫) ∂patch

lemma poisson_le (hh : 0 < h) (s : ℝ) : poisson h s ≤ h⁻¹ := by
  rw [poisson, div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

lemma slope_le (hh : 0 < h) (s : ℝ) : |slope h s| ≤ h⁻¹ := by
  rw [slope, abs_div, abs_of_nonneg (by positivity : 0 ≤ h^2+s^2),
    div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [sq_nonneg (h-|s|), sq_abs s]

private lemma square_split (f : ℂ → ℂ → ℝ) (hm : Measurable (Function.uncurry f))
    {C : ℝ} (hb : ∀ z, ‖z‖ = 1 → ∀ y, |f z y| ≤ C) :
    (∫ z, (∫ y, f z y ∂patch)^2 ∂directions) =
    ∫ p : ℂ × ℂ, ∫ z, f z p.1 * f z p.2 ∂directions ∂patch.prod patch := by
  have H : Integrable (fun p : ℂ × ℂ × ℂ => f p.1 p.2.1 * f p.1 p.2.2)
      (directions.prod (patch.prod patch)) := by
    refine Integrable.of_bound ((hm.comp (measurable_fst.prodMk (measurable_fst.comp
      measurable_snd))).mul (hm.comp (measurable_fst.prodMk (measurable_snd.comp
      measurable_snd)))).aestronglyMeasurable (C*C) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae unit_ae] with p hp
    change ‖f p.1 p.2.1 * f p.1 p.2.2‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb _ hp _) (hb _ hp _) (abs_nonneg _)
      ((abs_nonneg _).trans (hb _ hp p.2.1))
  rw [← integral_integral_swap H]
  simp_rw [integral_prod_mul (f _) (f _), sq]

private lemma replace_slopes (hh : 0 < h) (hg : Bounded g) (x : ℂ) :
    (∫ z, field h g z ⟪x,z⟫ ^ 2 ∂directions) =
    ∫ z, (∫ y, g y * partner h (x-y) z ∂patch)^2 ∂directions := by
  have hm := hg.continuous.measurable
  let f (z y : ℂ) := g y * slope h ⟪x-y,z⟫
  let k (z y : ℂ) := g y * partner h (x-y) z
  have h1 := square_split f (by unfold Function.uncurry f slope; fun_prop)
    (C := 2*h⁻¹) (by
      intro z _ y
      simp only [f, abs_mul]
      exact mul_le_mul (hg.bound _) (slope_le hh _) (abs_nonneg _) (by norm_num))
  have h2 := square_split k (by unfold Function.uncurry k partner poisson radius; fun_prop)
    (C := 2*h⁻¹) (by
      intro z hz y
      simp only [k, abs_mul]
      exact mul_le_mul (hg.bound _) ((partner_le hh _ hz).trans (poisson_le hh _))
        (abs_nonneg _) (by norm_num))
  have he (z : ℂ) : field h g z ⟪x,z⟫ = ∫ y, f z y ∂patch := by
    simp [field, f, inner_sub_left]
  simp_rw [he]
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [f, k, mul_mul_mul_comm (g p.1) _ (g p.2), integral_const_mul, square_identity hh]

lemma partner_bound (hh : 0 < h) (hg : Bounded g) (hz : ‖z‖ = 1) (x : ℂ) :
    |∫ y, g y * partner h (x-y) z ∂patch| ≤ 2 * (π * 10) := by
  have hi : Integrable (fun y => poisson h (⟪x,z⟫-⟪y,z⟫)) patch := by
    apply Integrable.of_bound (by unfold poisson; apply Measurable.aestronglyMeasurable; fun_prop)
      h⁻¹
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (poisson_pos hh _)]
      exact poisson_le hh _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul 2) (ae_of_all _ fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, ← inner_sub_left]
    exact mul_le_mul (hg.bound _) (partner_le hh _ hz) (abs_nonneg _) (by norm_num)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (poisson_line hh hz _) (by norm_num)

theorem angular_energy (hh : 0 < h) (hg : Bounded g) (x : ℂ) :
    (∫ z, field h g z ⟪x,z⟫ ^ 2 ∂directions) ≤ (2 * (π * 10))^2 := by
  rw [replace_slopes hh hg]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_const ((2 * (π * 10))^2)) ?_).trans (by simp)
  filter_upwards [unit_ae] with z hz
  exact (sq_le_sq.mpr ((partner_bound hh hg hz x).trans (le_abs_self _)))

end TruthMines.Results.PlanarSlicing
