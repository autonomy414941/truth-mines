module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Complementary chart weights

The slopes t and 1/t share the mass with weights proportional to 1
and t². Assigning half the weight at zero makes the complement rule
hold even for the totalized inversion on ℝ.
-/

@[expose] public section

open Set MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

def weight (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if t = 0 then 1 / 2 else (1 + t ^ 2)⁻¹)

lemma weight_measurable : Measurable weight := by
  apply Measurable.ennreal_ofReal
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

lemma weight_add (t : ℝ) : weight t + weight t⁻¹ = 1 := by
  by_cases ht : t = 0
  · norm_num [weight, ht, ← ENNReal.ofReal_add]
  simp only [weight, ht, inv_eq_zero, ite_false]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have he : (1 + t ^ 2)⁻¹ + (1 + t⁻¹ ^ 2)⁻¹ = 1 := by
    have hu : 0 < 1 + t ^ 2 := by positivity
    have hv : 0 < 1 + t⁻¹ ^ 2 := by positivity
    field_simp
    ring
  rw [he, ENNReal.ofReal_one]

private lemma invert (F : ℝ → ℝ≥0∞) :
    (∫⁻ t, F t) = ∫⁻ t, ENNReal.ofReal (t⁻¹ ^ 2) * F t⁻¹ := by
  have hs : MeasurableSet ({(0 : ℝ)}ᶜ : Set ℝ) := (measurableSet_singleton _).compl
  have hd : ∀ t ∈ ({(0 : ℝ)}ᶜ : Set ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹)
      (-(t⁻¹ ^ 2)) ({(0 : ℝ)}ᶜ : Set ℝ) t := by
    intro t ht
    have h := hasDerivAt_inv (show t ≠ 0 from ht)
    rw [inv_pow]
    simpa using h.hasDerivWithinAt (s := ({(0 : ℝ)}ᶜ : Set ℝ))
  have hi : (fun x : ℝ => x⁻¹) '' ({(0 : ℝ)}ᶜ : Set ℝ) = {(0 : ℝ)}ᶜ := by
    ext x
    simp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hs hd
    (Function.Injective.injOn inv_injective) F
  simpa only [hi, restrict_compl_singleton, abs_neg, abs_of_nonneg (sq_nonneg (_ : ℝ))] using h

/-- Two chart tests combine into the angular integral. -/
lemma weight_merge {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ t, weight t ^ 2 * F t) + (∫⁻ t, weight t ^ 2 * F t⁻¹) =
      ∫⁻ t, weight t * F t := by
  rw [invert (fun t => weight t ^ 2 * F t⁻¹),
    ← lintegral_add_left (show Measurable (fun t => weight t ^ 2 * F t) from (weight_measurable.pow_const (2 : ℕ)).mul hf)]
  apply lintegral_congr_ae
  have h : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with t ht
  have he : ENNReal.ofReal (t⁻¹ ^ 2) * weight t⁻¹ = weight t := by
    simp only [weight, ht, inv_eq_zero, ite_false]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
    ring
  rw [inv_inv, ← mul_assoc, ← add_mul, sq, sq (weight t⁻¹), ← mul_assoc, he,
    ← mul_add, weight_add, mul_one]

end TruthMines.PhaseOverlap
