module

public import TruthMines.Results.SphericalSlicing.Spin
public import TruthMines.Results.PhaseOverlap.Sharpness

/-!
# A Gaussian on a translated hyperplane, projected to the sphere

The fallback direction when the input vanishes is harmless. It can
only occur at offset zero, where the base contrast cancels identically.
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

open TruthMines.PhaseOverlap (direction direction_measurable)

def flat (a : S) (x : E) := x - ⟪(a:E),x⟫ • (a:E)

def sheet (a : S) (t : ℝ) (x : E) := t • (a:E) + flat a x

lemma flat_orth (a : S) (x : E) : ⟪(a:E),flat a x⟫ = 0 := by
  simp [flat, inner_sub_right, real_inner_smul_right]

lemma flat_bound (a : S) (x : E) : ‖flat a x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [flat, residual_sq (by simp)]
  exact sub_le_self _ (sq_nonneg _)

lemma sheet_height (a : S) (t : ℝ) (x : E) : ⟪(a:E),sheet a t x⟫ = t := by
  simp [sheet, inner_add_right, real_inner_smul_right, flat_orth]

lemma sheet_ne (a : S) {t : ℝ} (ht : t ≠ 0) (x : E) : sheet a t x ≠ 0 := by
  intro he
  apply ht
  rw [← sheet_height a t x, he, inner_zero_right]

lemma sheet_bound (a : S) {t : ℝ} (ht : 0 ≤ t) (x : E) : ‖sheet a t x‖ ≤ t + ‖x‖ := by
  refine (norm_add_le ..).trans (add_le_add ?_ (flat_bound a x))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  simp

lemma raw_smul (p : E × E) (x : E) (t : ℝ) : raw p (t • x) = t • raw p x := by
  apply Complex.ext <;> simp only [raw_re, raw_im, Complex.smul_re, Complex.smul_im,
    real_inner_smul_left, smul_eq_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def rise (a : S) (t : ℝ) (x : E) := direction a (sheet a t x)

omit [FiniteDimensional ℝ E] in
lemma measurable_rise (a : S) (t : ℝ) : Measurable (rise a t) := by
  apply (direction_measurable a).comp
  unfold sheet flat
  apply Continuous.measurable
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rise_eq (a : S) {t : ℝ} (ht : t ≠ 0) (x : E) : (rise a t x : E) = η (sheet a t x) :=
  ite_eq_right (sheet_ne a ht x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma project_sheet (p : E × E) (a : S) {t : ℝ} (ht : t ≠ 0) (x : E) :
    slice p (rise a t x) = η (raw p (sheet a t x)) := by
  rw [slice, rise_eq a ht, show η (sheet a t x) = ‖sheet a t x‖⁻¹ • sheet a t x from rfl,
    raw_smul, NormedSpace.normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (sheet_ne a ht x)))]

def layer (a : S) (t : ℝ) := (γ).map (rise a t)

instance (a : S) (t : ℝ) : IsProbabilityMeasure (layer a t) :=
  ⟨by rw [layer, Measure.map_apply (measurable_rise a t) .univ, preimage_univ, measure_univ]⟩

lemma layer_gap (a : S) (t : ℝ) {f : S → ℝ} (hm : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) :
    gap (layer a t) (layer a (-t)) f =
      ∫ x, f (rise a t x) - f (rise a (-t) x) ∂γ := by
  have hi (s : ℝ) : Integrable (fun x => f (rise a s x)) γ :=
    int_bounded (hm.comp (measurable_rise _ _)) (K := B) (fun _ => hb _)
  rw [gap, layer, layer, integral_map (measurable_rise _ _).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_rise _ _).aemeasurable hm.aestronglyMeasurable,
    integral_sub (hi _) (hi _)]

end TruthMines.SphericalSlicing.Sharp
