module

public import TruthMines.Results.ReciprocalIsotropy.Imbalance

/-!
# Sharp local stability of reciprocal polarization

The unconditional and height-weighted variances give the leading
terms of the reciprocal gaps. The relative error is controlled by the
square root of the geometric defect divided by a lower bound for the
weights. In particular no chamber constant enters the error term.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : Arrangement ι E) {μ : Measure E}

lemma height_integrable (hμ : μ = stdGaussian E ∨ μ = surface E) (n : ℕ) :
    Integrable (fun x => A.height x ^ n) μ := by
  rcases hμ with rfl | rfl
  · exact A.height_moment n
  refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1 ?_
  filter_upwards [A.ae_surface_height] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_one₀ hx.1 hx.2

lemma variance_integrable (hμ : μ = stdGaussian E ∨ μ = surface E) (n : ℕ) :
    Integrable (fun x => (1 - A.potential x * A.height x) ^ 2 * A.height x ^ n) μ := by
  obtain ⟨K, hK⟩ := A.interaction_bound A.gramOff
  refine (A.height_integrable hμ n).bdd_mul (c := K ^ 2)
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [A.regular_of_measure hμ] with x hx
  rw [← A.interaction_gramOff hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (abs_le.mp (hK x hx)).1 (abs_le.mp (hK x hx)).2

variable [Nonempty ι]

lemma centered (hμ : μ = stdGaussian E ∨ μ = surface E) (n : ℕ) :
    Integrable (fun x => (A.potential x * A.height x - 1) * A.height x ^ n) μ ∧
    (∫ x, (A.potential x * A.height x - 1) * A.height x ^ n ∂μ) = 0 := by
  classical
  rw [A.potential_eq_form]
  exact A.form_identity _ hμ (by simpa using A.mass) (fun t => t ^ n)
    (by fun_prop) (A.height_integrable hμ n)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma reciprocal_error {m : ℝ} (hm : 0 < m) (hw : ∀ i, m ≤ A.w i)
    {x : E} (hx : A.Regular x) :
    |(A.potential x * A.height x)⁻¹ - 1| ≤ 2 * √A.imbalance / m := by
  have hp := mul_pos (A.potential_pos hx) (A.height_pos hx)
  rw [← one_div, div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact A.relative_error hm hw hx

/-- All natural height weights, including the unweighted ratio (n = 0)
and ordinary reciprocal polarization (n = 1). -/
theorem weighted_stability (hμ : μ = stdGaussian E ∨ μ = surface E)
    {m : ℝ} (hm : 0 < m) (hw : ∀ i, m ≤ A.w i) (n : ℕ) :
    let V := 4 * factor n * A.imbalance * ∫ x, A.height x ^ n ∂μ
    Integrable (fun x => (A.potential x * A.height x)⁻¹ * A.height x ^ n) μ ∧
    |(∫ x, (A.potential x * A.height x)⁻¹ * A.height x ^ n ∂μ) -
      (∫ x, A.height x ^ n ∂μ) - V| ≤ 2 * √A.imbalance / m * V := by
  let δ := 2 * √A.imbalance / m
  let X x := A.potential x * A.height x
  let Y x := (1 - X x) ^ 2 * A.height x ^ n
  have hhi := A.height_integrable hμ n
  have hvi : Integrable Y μ := A.variance_integrable hμ n
  have hci : Integrable (fun x => (X x - 1) * A.height x ^ n) μ := (A.centered hμ n).1
  have hi : Integrable (fun x => (X x)⁻¹ * A.height x ^ n) μ := by
    refine hhi.bdd_mul (c := δ + 1) (by unfold X; apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [A.regular_of_measure hμ] with x hx
    have hp : 0 < X x := mul_pos (A.potential_pos hx) (A.height_pos hx)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) (A.reciprocal_error hm hw hx))
  refine ⟨hi, ?_⟩
  rw [← A.polarization_variance hμ n]
  let R x := (X x)⁻¹ * A.height x ^ n - A.height x ^ n + (X x - 1) * A.height x ^ n - Y x
  have hR : Integrable R μ := ((hi.sub hhi).add hci).sub hvi
  have he : (∫ x, R x ∂μ) = (∫ x, (X x)⁻¹ * A.height x ^ n ∂μ) -
      (∫ x, A.height x ^ n ∂μ) - ∫ x, Y x ∂μ := by
    have hs : Integrable (fun x => (X x)⁻¹ * A.height x ^ n - A.height x ^ n) μ := hi.sub hhi
    have ha : Integrable (fun x => (X x)⁻¹ * A.height x ^ n - A.height x ^ n +
      (X x - 1) * A.height x ^ n) μ := hs.add hci
    unfold R
    rw [integral_sub ha hvi, integral_add hs hci, integral_sub hi hhi,
      show (∫ x, (X x - 1) * A.height x ^ n ∂μ) = 0 from (A.centered hμ n).2]
    ring
  change |(∫ x, (X x)⁻¹ * A.height x ^ n ∂μ) - (∫ x, A.height x ^ n ∂μ) -
    (∫ x, Y x ∂μ)| ≤ δ * ∫ x, Y x ∂μ
  rw [← he, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm R).trans (integral_mono_ae hR.norm (hvi.const_mul _) ?_)
  filter_upwards [A.regular_of_measure hμ] with x hx
  have hp : 0 < X x := mul_pos (A.potential_pos hx) (A.height_pos hx)
  have hy : 0 ≤ Y x := mul_nonneg (sq_nonneg _) (pow_nonneg (A.height_pos hx).le _)
  have hr : R x = ((X x)⁻¹ - 1) * Y x := by
    unfold R Y
    field_simp
    ring
  rw [hr, Real.norm_eq_abs, abs_mul, abs_of_nonneg hy]
  exact mul_le_mul_of_nonneg_right (A.reciprocal_error hm hw hx) hy

/-- The gap has leading term three times the geometric defect times
the second moment of one projection. -/
theorem reciprocal_stability (hμ : μ = stdGaussian E ∨ μ = surface E)
    {m : ℝ} (hm : 0 < m) (hw : ∀ i, m ≤ A.w i) :
    Integrable (fun x => (A.potential x)⁻¹) μ ∧
    |(∫ x, (A.potential x)⁻¹ ∂μ) - (∫ x, A.height x ∂μ) -
        3 * A.imbalance * (∫ x, A.height x ∂μ)| ≤
      2 * √A.imbalance / m * (3 * A.imbalance * (∫ x, A.height x ∂μ)) := by
  have he : (fun x => (A.potential x * A.height x)⁻¹ * A.height x ^ 1) =ᵐ[μ]
      fun x => (A.potential x)⁻¹ := by
    filter_upwards [A.regular_of_measure hμ] with x hx
    rw [pow_one, mul_inv, mul_assoc, inv_mul_cancel₀ (A.height_pos hx).ne', mul_one]
  obtain ⟨hi, hb⟩ := A.weighted_stability hμ hm hw 1
  refine ⟨hi.congr he, ?_⟩
  rw [integral_congr_ae he] at hb
  norm_num [factor] at hb
  exact hb

end TruthMines.ReciprocalIsotropy.Arrangement
