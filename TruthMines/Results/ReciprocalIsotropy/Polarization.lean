module

public import TruthMines.Results.ReciprocalIsotropy.Quadratic

/-!
# Sharp distributional matrix polarization

For both sampling measures the model is the reciprocal square of a single
unit projection. Equality for one strictly concave test forces an identity
at every point outside the arrangement.
-/

@[expose] public section

open MeasureTheory Set Real Finset ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (A : Arrangement ι E) (Q : ι → ι → ℝ)

lemma isOpen_regular : IsOpen {x | A.Regular x} := by
  simp only [Regular, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact isOpen_ne.preimage (show Continuous (fun x => ⟪A.v i, x⟫) by fun_prop)

lemma continuousOn_form : ContinuousOn (A.form Q) {x | A.Regular x} := by
  have hn : ∀ i, ∀ x ∈ {x | A.Regular x}, ⟪A.v i, x⟫ ≠ 0 := fun i _ hx => hx i
  unfold form
  fun_prop (disch := exact hn _)

lemma continuousOn_field : ContinuousOn A.field {x | A.Regular x} := by
  have hn : ∀ i, ∀ x ∈ {x | A.Regular x}, ⟪A.v i, x⟫ ≠ 0 := fun i _ hx => hx i
  unfold field
  fun_prop (disch := exact hn _)

variable [Nonempty ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E}

lemma form_rigidity (hμ : μ = stdGaussian E ∨ μ = surface E) :
    (∀ᵐ x ∂μ, A.form Q x = (A.height x)⁻¹) ↔
      ∀ x, A.Regular x → A.form Q x = ‖A.field x‖ ^ 2 := by
  have he (x : E) : (A.height x)⁻¹ = ‖A.field x‖ ^ 2 := by rw [height, inv_inv]
  simp_rw [he]
  refine ⟨fun h => ?_, fun h => (A.regular_of_measure hμ).mono h⟩
  have hv : ∀ᵐ x ∂(volume : Measure E), A.form Q x = ‖A.field x‖ ^ 2 := by
    refine volume_ae_of_conical (A.ne_zero (Classical.arbitrary ι)) hμ
      (measurableSet_eq_fun (A.measurable_form Q) (by fun_prop)) ?_ h
    intro x r hr
    have hs : A.form Q (r • x) = r⁻¹ ^ 2 * A.form Q x := by
      simp only [form, real_inner_smul_right, mul_sum, div_eq_mul_inv, mul_inv]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    rw [hs, A.field_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_right_inj' (pow_ne_zero 2 (inv_ne_zero hr.ne'))
  exact fun _ hx => Measure.eqOn_open_of_ae_eq (Filter.EventuallyEq.restrict hv)
    A.isOpen_regular (A.continuousOn_form Q) (A.continuousOn_field.norm.pow 2) hx

/-- All trace-one coefficient matrices, including indefinite ones for a test
on the whole line. No moment assumption on the form itself. -/
theorem matrix_polarization (hμ : μ = stdGaussian E ∨ μ = surface E)
    (hQ : ∑ i, Q i i = 1) {u : E} (hu : ‖u‖ = 1)
    {φ : ℝ → ℝ} (hf : Measurable φ) {J : Set ℝ} (hJ : Set.Ioi 0 ⊆ J)
    (hp : ∀ᵐ x ∂μ, A.form Q x ∈ J) (hc : ConcaveOn ℝ J φ)
    (h₁ : Integrable (fun x => φ (A.form Q x)) μ)
    (h₂ : Integrable (fun x => φ (⟪u, x⟫ ^ 2)⁻¹) μ) :
    (∫ x, φ (A.form Q x) ∂μ) ≤ ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ ∧
      (StrictConcaveOn ℝ J φ →
        ((∫ x, φ (A.form Q x) ∂μ) = ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ ↔
          ∀ x, A.Regular x → A.form Q x = ‖A.field x‖ ^ 2)) := by
  have : IsFiniteMeasure μ := by rcases hμ with rfl | rfl <;> infer_instance
  have he : μ.map A.height = μ.map (fun x => ⟪u, x⟫ ^ 2) := by
    rcases hμ with rfl | rfl
    · exact A.height_law hu
    · exact A.surface_height_law hu
  have hm : Measurable (fun t : ℝ => φ t⁻¹) := by fun_prop
  have hi : Integrable (fun x => φ (A.height x)⁻¹) μ := by
    change Integrable ((fun t : ℝ => φ t⁻¹) ∘ A.height) μ
    rw [
      ← integrable_map_measure hm.aestronglyMeasurable A.measurable_height.aemeasurable, he,
      integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
    exact h₂
  have he' : (∫ x, φ (A.height x)⁻¹ ∂μ) = ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ := by
    rw [← integral_map A.measurable_height.aemeasurable hm.aestronglyMeasurable, he,
      integral_map (by fun_prop) hm.aestronglyMeasurable]
  rw [← he', ← A.form_rigidity Q hμ]
  exact reciprocal_comparison A.measurable_height
    ((A.regular_of_measure hμ).mono fun _ hx => A.height_pos hx)
    hJ hp (A.form_identity Q hμ hQ) hc h₁ hi

theorem polarization (hμ : μ = stdGaussian E ∨ μ = surface E)
    {u : E} (hu : ‖u‖ = 1) {φ : ℝ → ℝ} (hf : Measurable φ)
    (hc : ConcaveOn ℝ (Set.Ioi 0) φ)
    (h₁ : Integrable (fun x => φ (A.potential x)) μ)
    (h₂ : Integrable (fun x => φ (⟪u, x⟫ ^ 2)⁻¹) μ) :
    (∫ x, φ (A.potential x) ∂μ) ≤ ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ ∧
      (StrictConcaveOn ℝ (Set.Ioi 0) φ →
        ((∫ x, φ (A.potential x) ∂μ) = ∫ x, φ (⟪u, x⟫ ^ 2)⁻¹ ∂μ ↔
          ∀ x, A.Regular x → A.potential x = ‖A.field x‖ ^ 2)) := by
  classical
  have hp : ∀ᵐ x ∂μ, A.potential x ∈ Set.Ioi (0 : ℝ) :=
    (A.regular_of_measure hμ).mono fun _ hx => A.potential_pos hx
  rw [A.potential_eq_form] at hp h₁ ⊢
  exact A.matrix_polarization _ hμ (by simpa using A.mass) hu hf (Subset.refl _) hp hc h₁ h₂

end TruthMines.ReciprocalIsotropy.Arrangement
