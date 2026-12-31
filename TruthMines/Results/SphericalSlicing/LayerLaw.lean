module

public import TruthMines.Results.SphericalSlicing.Coordinates
import TruthMines.Core.Probability.GaussianProjection

/-!
# Projected contrast as a one-dimensional Gaussian convolution
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

def crossMean (e : ℂ) (f : Tests ℂ) (t : ℝ) := ∫ y, view e f t y ∂N

lemma crossMean_measurable (e : ℂ) (f : Tests ℂ) : Measurable (crossMean e f) :=
  measurable_integral (view_measurable e f)

private lemma odd_blur (e : ℂ) (f : Tests ℂ) (r t : ℝ) :
    blur 1 r (oddMean e f) t =
      blur 1 r (crossMean e f) t - blur 1 r (crossMean e f) (-t) := by
  have hi (s : ℝ) : Integrable (view e f s) N :=
    int_bounded (f := view e f s) (by unfold view NormedSpace.normalize axes; fun_prop) (view_bound e f s)
  have he (s : ℝ) : oddMean e f s = crossMean e f s - crossMean e f (-s) := by
    rw [oddMean, crossMean, crossMean, ← integral_sub (hi s) (hi (-s))]
    rfl
  have hm := crossMean_measurable e f
  have hb (s : ℝ) : |crossMean e f s| ≤ 1 := abs_mean_le (view_bound _ _ s)
  have h1 : Integrable (fun z => crossMean e f (t+r*z)) N :=
    int_bounded (hm.comp (by fun_prop)) (K := 1) (fun _ => hb _)
  have h2 : Integrable (fun z => crossMean e f (-(t+r*z))) N :=
    int_bounded (hm.comp (by fun_prop)) (K := 1) (fun _ => hb _)
  simp_rw [blur, he]
  rw [integral_sub h1 h2]
  congr 1
  have H := integral_map (μ := N) (φ := fun z => -z)
    (f := fun z => crossMean e f (-t+r*z)) (by fun_prop)
    (hm.comp (by fun_prop)).aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at H
  rw [H]
  simp [add_comm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

private lemma coord_law {u v : E} (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0) :
    (γ).map (fun x => (⟪u,x⟫,⟪v,x⟫)) = ((N).map (fun z => ‖u‖*z)).prod N := by
  rw [TruthMines.Core.Probability.GaussianProjection.map_orthogonal_inner_pair ho, hv, one_pow,
    Real.toNNReal_one, gaussianReal_map_const_mul, mul_zero, mul_one]
  have h : (‖u‖^2).toNNReal = NNReal.mk (‖u‖^2) (sq_nonneg _) := by
    ext; simp
  rw [h]

private lemma cross_law {u v : E} (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    (e : ℂ) (f : Tests ℂ) (t : ℝ) :
    (∫ x, view e f (t+⟪u,x⟫) ⟪v,x⟫ ∂γ) = blur 1 ‖u‖ (crossMean e f) t := by
  let F (z : ℝ × ℝ) := view e f (t+z.1) z.2
  have hm : Measurable F := by unfold F view NormedSpace.normalize axes; fun_prop
  let Q := (N).map (fun z => ‖u‖*z)
  have hQ : IsProbabilityMeasure Q :=
    ⟨by rw [show Q = _ from rfl, Measure.map_apply (by fun_prop) .univ, preimage_univ,
      measure_univ]⟩
  have hi : Integrable F (Q.prod N) := int_bounded hm (K := 1) fun _ => view_bound ..
  change (∫ x, F (⟪u,x⟫,⟪v,x⟫) ∂γ) = _
  rw [← integral_map (μ := γ) (φ := fun x => (⟪u,x⟫,⟪v,x⟫)) (by fun_prop)
    hm.aestronglyMeasurable, coord_law hv ho, integral_prod _ hi]
  have hh : Measurable (fun z => crossMean e f (t+z)) :=
    (crossMean_measurable e f).comp (by fun_prop)
  change (∫ z, crossMean e f (t+z) ∂Q) = _
  rw [show Q = _ from rfl, integral_map (by fun_prop) hh.aestronglyMeasurable]
  rfl

theorem layer_law {p : E × E} (hp : Good p) (a : S) (f : Tests ℂ) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ t : ℝ,
      gap (layer a t) (layer a (-t)) (fun x => f.val (slice p x)) =
      blur 1 ‖away p a‖ (oddMean e f) (t*‖raw p a‖) := by
  obtain ⟨e,u,v,he,hu,hv,ho,hq⟩ := coordinates hp a
  refine ⟨e,he,fun t => ?_⟩
  rw [layer_gap a t (f := fun x => f.val (slice p x)) (f.val.continuous.measurable.comp (measurable_slice _)) (B := 1)
    (fun x => (test_bound _ _).trans (slice_bound _ _))]
  have hi (s : ℝ) : Integrable (fun x => view e f (s+⟪u,x⟫) ⟪v,x⟫) γ :=
    int_bounded (f := fun x => view e f (s+⟪u,x⟫) ⟪v,x⟫)
      (by unfold view NormedSpace.normalize axes; fun_prop) (K := 1) (fun _ => view_bound ..)
  rw [odd_blur, ← hu, ← cross_law hv ho, ← cross_law hv ho, ← integral_sub (hi _) (hi _)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases ht : t = 0
  · simp [ht]
  simp only [project_sheet p a ht, project_sheet p a (neg_ne_zero.mpr ht),
    hq, neg_mul, view]

end TruthMines.SphericalSlicing.Sharp
