module

public import TruthMines.Results.ReciprocalIsotropy.Windows
import TruthMines.Core.Probability.GaussianProjection

/-!
# Orthogonality and equal regression conditional on gradient magnitude

The invariant determinant gives vanishing cross terms. Without that factor,
the same rotation argument equates the regression coefficients of all of
the ratios, tested against an arbitrary function of the height.
-/

@[expose] public section

open MeasureTheory Set Real Finset ProbabilityTheory
open scoped RealInnerProductSpace
open TruthMines.Core.Probability.GaussianProjection

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "ν" => Measure.prod (stdGaussian E) (stdGaussian E)

variable (A : Arrangement ι E)

/-- Regression slope of the i-th ratio on the score for a fixed first sample. -/
def coeff (i : ι) (x : E) := ⟪A.v i, A.field x⟫ * ⟪A.v i, x⟫⁻¹ * A.height x

@[fun_prop] lemma measurable_coeff (i : ι) : Measurable (A.coeff i) := by unfold coeff; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma eta_bound : ∃ K : ℝ, 0 < K ∧ ∀ x, A.Regular x → ∀ i, |A.eta i x| ≤ K := by
  obtain ⟨K, hK, h⟩ := A.chamber_bound
  refine ⟨K, hK, fun x hx i => ?_⟩
  rw [eta, abs_div, abs_norm]
  exact (div_le_iff₀ (norm_pos_iff.mpr (A.field_ne hx))).mpr (h x hx i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma eta_mul (i j : ι) (x : E) :
    A.eta i x * A.eta j x = ⟪A.v i, x⟫⁻¹ * ⟪A.v j, x⟫⁻¹ * A.height x := by
  simp only [eta, height, div_eq_mul_inv, ← inv_pow]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma coeff_sum (i : ι) (x : E) :
    A.coeff i x = ∑ j, (A.w j * ⟪A.v i, A.v j⟫) * (A.eta i x * A.eta j x) := by
  simp only [A.eta_mul, coeff]
  conv_lhs => lhs; lhs; rhs; unfold field
  simp only [inner_sum, real_inner_smul_right, sum_mul, div_eq_mul_inv]
  exact sum_congr rfl fun j _ => by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sum_coeff {x : E} (hx : A.Regular x) : ∑ i, A.w i * A.coeff i x = 1 := by
  have hn := (sq_pos_of_pos (norm_pos_iff.mpr (A.field_ne hx))).ne'
  calc
    _ = ⟪A.field x, A.field x⟫ * A.height x := by
      conv_rhs => lhs; lhs; unfold field
      simp only [sum_inner, real_inner_smul_left, sum_mul, coeff, div_eq_mul_inv]
      exact sum_congr rfl fun j _ => by ring
    _ = 1 := by rw [real_inner_self_eq_norm_sq, height, mul_inv_cancel₀ hn]

lemma eta_integrable (i j : ι) {f : ℝ → ℝ} (hi : Integrable (fun x => f (A.height x)) γ) :
    Integrable (fun x => A.eta i x * A.eta j x * f (A.height x)) γ := by
  obtain ⟨K, -, h⟩ := A.eta_bound
  refine hi.bdd_mul (c := K * K) (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [A.ae_regular] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul (h x hx i) (h x hx j) (abs_nonneg _) ((abs_nonneg _).trans (h x hx i))

lemma coeff_integrable (i : ι) {f : ℝ → ℝ} (hi : Integrable (fun x => f (A.height x)) γ) :
    Integrable (fun x => A.coeff i x * f (A.height x)) γ := by
  simp_rw [A.coeff_sum, sum_mul, mul_assoc (A.w _ * _)]
  exact integrable_finsetSum _ fun j _ => (A.eta_integrable i j hi).const_mul _

lemma ratio_window {x : E} (hx : A.Regular x) (i : ι) (n : ℕ) :
    (∫ y, A.ratio (x, y) i * cut n (A.score (x, y)) ∂γ) =
      A.coeff i x * ∫ y, window n (A.score (x, y)) ∂γ := by
  have h := gaussian_regression (A.v i) (A.field_ne hx) (measurable_cut n) (cut_bound n)
  simp only [ratio, score, window, div_eq_inv_mul _ ⟪A.v i, x⟫, mul_assoc, integral_const_mul]
  rw [h]
  unfold coeff height
  ring

variable [Nonempty ι]

theorem off_diagonal {i j : ι} (hij : i ≠ j) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, A.eta i x * A.eta j x * f (A.height x) ∂γ) = 0 := by
  let D := fun x => ⟪A.v i, x⟫⁻¹ * ⟪A.v j, x⟫⁻¹
  simp_rw [A.eta_mul, mul_assoc (⟪A.v i, _⟫⁻¹ * ⟪A.v j, _⟫⁻¹)]
  refine A.zero_test (D := D) (by unfold D; fun_prop) ?_ (f := fun t => t * f t) (by fun_prop)
  intro n
  have hi := A.integrable_test (L := D) (by unfold D; fun_prop) (A.integrable_cross hij)
    (measurable_window n) (window_integrable n) (window_bound n)
  have he := A.transfer (D := D) (n := n) hi (fun x _ => by simp only [integral_const_mul])
  exact ⟨he.1, he.2.trans (A.cross_average hij (measurable_window n) hi)⟩

private lemma diff_window (i j : ι) (n : ℕ) :
    Integrable (fun x => (A.coeff i x - A.coeff j x) * damp (A.height x) * A.code x ^ n) γ ∧
    (∫ x, (A.coeff i x - A.coeff j x) * damp (A.height x) * A.code x ^ n ∂γ) = 0 := by
  let F := fun z => (A.ratio z i - A.ratio z j) * cut n (A.score z)
  have hi (k : ι) := A.integrable_ratio k (measurable_cut n) (cut_integrable n) (cut_bound n)
  have hF : Integrable F ν := by
    simp only [F, sub_mul]
    exact (hi i).sub (hi j)
  have hz : (∫ z, F z ∂ν) = 0 := by
    simpa only [one_mul, F] using A.regression i j (measurable_cut n)
      (d := fun _ => 1) measurable_const (fun _ _ => rfl) (by simpa only [one_mul] using hF)
  have h (x : E) (hx : A.Regular x) : (∫ y, F (x, y) ∂γ) =
      (A.coeff i x - A.coeff j x) * ∫ y, window n (A.score (x, y)) ∂γ := by
    have hu (k : ι) : Integrable (fun y => A.ratio (x, y) k * cut n (A.score (x, y))) γ :=
      ((IsGaussian.integrable_dual γ (innerSL ℝ (A.v k))).div_const ⟪A.v k, x⟫).mul_bdd
        (g := fun y => cut n (A.score (x, y)))
        (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun _ => cut_bound n _)
    simp only [F, sub_mul]
    rw [integral_sub (hu i) (hu j), A.ratio_window hx, A.ratio_window hx]
  have he := A.transfer (D := fun x => A.coeff i x - A.coeff j x) hF h
  exact ⟨he.1, he.2.trans hz⟩

theorem coeff_mean (i : ι) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f (A.height x)) γ) :
    (∫ x, A.coeff i x * f (A.height x) ∂γ) = ∫ x, f (A.height x) ∂γ := by
  have h (j : ι) :
      (∫ x, A.coeff j x * f (A.height x) ∂γ) = ∫ x, A.coeff i x * f (A.height x) ∂γ := by
    have h₀ := A.zero_test (D := fun x => A.coeff j x - A.coeff i x) (by fun_prop)
      (A.diff_window j i) hf
    simp_rw [sub_mul] at h₀
    rw [integral_sub (A.coeff_integrable j hi) (A.coeff_integrable i hi)] at h₀
    exact sub_eq_zero.mp h₀
  have H : (∫ x, ∑ j, A.w j * (A.coeff j x * f (A.height x)) ∂γ) = ∫ x, f (A.height x) ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [A.ae_regular] with x hx
    simp only [← mul_assoc, ← sum_mul, A.sum_coeff hx, one_mul]
  rw [integral_finsetSum _ (fun j _ => (A.coeff_integrable j hi).const_mul _)] at H
  simpa only [integral_const_mul, h, ← sum_mul, A.mass, one_mul] using H

theorem diagonal (i : ι) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f (A.height x)) γ) :
    (∫ x, A.eta i x * A.eta i x * f (A.height x) ∂γ) =
      (A.w i)⁻¹ * ∫ x, f (A.height x) ∂γ := by
  classical
  have h := A.coeff_mean i hf hi
  simp_rw [A.coeff_sum, sum_mul, mul_assoc (A.w _ * _)] at h
  rw [integral_finsetSum _ (fun j _ => (A.eta_integrable i j hi).const_mul _)] at h
  simp_rw [integral_const_mul] at h
  rw [sum_eq_single i, real_inner_self_eq_norm_sq, A.unit, one_pow, mul_one] at h
  · rw [← h, inv_mul_cancel_left₀ (A.pos i).ne']
  · exact fun j _ hj => by rw [A.off_diagonal (Ne.symm hj) hf, mul_zero]
  · simp

end TruthMines.ReciprocalIsotropy.Arrangement
