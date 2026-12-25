module

public import TruthMines.Results.PlanarSlicing.Conjugate
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-!
# A uniform bound for line integrals of the Poisson kernel
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

/-- All the plane densities we will need have support in this fixed disk. -/
def patch := (volume : Measure ℂ).restrict (closedBall 0 5)

instance : IsFiniteMeasure patch := by
  constructor
  rw [patch, Measure.restrict_apply_univ]
  exact (isCompact_closedBall _ _).measure_lt_top

lemma patch_ae : ∀ᵐ y ∂patch, ‖y‖ ≤ 5 :=
  (ae_restrict_mem (μ := volume) (measurableSet_closedBall (x := (0:ℂ)) (ε := 5))).mono
    fun y hy => by simpa [mem_closedBall] using hy

lemma patch_preserving (u : ℂ ≃ₗᵢ[ℝ] ℂ) : MeasurePreserving u patch patch := by
  have H := u.measurePreserving.restrict_preimage (s := closedBall 0 5) measurableSet_closedBall
  rw [show (u ⁻¹' closedBall 0 5) = closedBall 0 5 by ext; simp [mem_closedBall]] at H
  exact H

variable {h : ℝ} {z : ℂ}

lemma poisson_mass (hh : 0 < h) : (∫ t, poisson h t) = π := by
  have he (t : ℝ) : poisson h t = h⁻¹ * (1+(h⁻¹*t)^2)⁻¹ := by
    unfold poisson
    field_simp
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => (1+x^2)⁻¹),
    integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hh, smul_eq_mul, inv_mul_cancel_left₀ hh.ne']

lemma poisson_pos (hh : 0 < h) (t : ℝ) : 0 < poisson h t := by unfold poisson; positivity

private def strip (h t : ℝ) (y : ℂ) :=
  poisson h (t-y.re) * (Icc (-5:ℝ) 5).indicator (1 : ℝ → ℝ) y.im

private lemma strip_mass (hh : 0 < h) (t : ℝ) : (∫ y, strip h t y) = π * 10 := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) (strip h t)]
  change (∫ y : ℝ × ℝ, poisson h (t-y.1) * (Icc (-5:ℝ) 5).indicator (1 : ℝ → ℝ) y.2
    ∂(volume.prod volume)) = _
  rw [integral_prod_mul (fun u => poisson h (t-u)) ((Icc (-5:ℝ) 5).indicator (1 : ℝ → ℝ)),
    integral_sub_left_eq_self, poisson_mass hh, integral_indicator_one measurableSet_Icc,
    volume_real_Icc]
  norm_num

theorem poisson_line (hh : 0 < h) (hz : ‖z‖ = 1) (t : ℝ) :
    (∫ y, poisson h (t - ⟪y,z⟫) ∂patch) ≤ π * 10 := by
  let u := (ℝ ∙ ((1:ℂ) - z))ᗮ.reflection
  have he : u 1 = z := Submodule.reflection_sub (norm_one.trans hz.symm)
  have he' (y : ℂ) : ⟪u y,z⟫ = y.re := by
    rw [← he, u.inner_map_map, real_inner_comm, Complex.inner]
    simp
  have hi := Integrable.of_integral_ne_zero
    ((strip_mass hh t).trans_ne (by positivity : π * 10 ≠ 0))
  rw [← (patch_preserving u).integral_comp u.toHomeomorph.measurableEmbedding]
  simp_rw [he']
  have h1 : (∫ y, poisson h (t-y.re) ∂patch) = ∫ y, strip h t y ∂patch := by
    apply integral_congr_ae
    filter_upwards [patch_ae] with y hy
    rw [strip, indicator_of_mem (show y.im ∈ Icc (-5:ℝ) 5 from
      abs_le.mp ((Complex.abs_im_le_norm y).trans hy)), Pi.one_apply, mul_one]
  rw [h1, ← strip_mass hh t]
  apply setIntegral_le_integral hi
  refine ae_of_all _ fun y => mul_nonneg (poisson_pos hh _).le ?_
  exact indicator_nonneg (fun _ _ => zero_le_one) _

end TruthMines.Results.PlanarSlicing
