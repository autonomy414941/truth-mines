module

public import TruthMines.Results.ReciprocalIsotropy.Averaging

/-!
# Conditional fourth moments for Gaussian input

The angular identity is stable under every positive dilation. Integrating
in the radius gives the same equality of biased laws for Gaussian input.
In both cases the law biased by a squared interaction and normalized to
mass one is twice the original height law minus its uniform contraction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : Arrangement ι E) (Q : ι → ι → ℝ)

local notation "γ" => stdGaussian E

private def residual (f : ℝ → ℝ) (x : E) :=
  A.interaction Q x ^ 2 * f (A.height x) +
  2 * A.defect Q * (∫ t, f (A.height x * t) ∂uniform) -
  4 * A.defect Q * f (A.height x)

private lemma measurable_residual {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (A.residual Q f) := by
  have hm : Measurable (fun p : E × ℝ => f (A.height p.1 * p.2)) := by fun_prop
  exact ((by fun_prop : Measurable (fun x => A.interaction Q x ^ 2 * f (A.height x))).add
    (measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable)).sub
      (by fun_prop)

private lemma integral_residual {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, A.Regular x) {f : ℝ → ℝ} (hf : Measurable f) {K : ℝ}
    (hb : ∀ t, ‖f t‖ ≤ K) :
    (∫ x, A.residual Q f x ∂μ) =
      (∫ t, f t ∂(observed μ A.height (fun x => A.interaction Q x ^ 2) +
        observed (μ.prod uniform) (fun p => A.height p.1 * p.2) (fun _ => 2 * A.defect Q))) -
      (∫ t, f t ∂observed μ A.height (fun _ => 4 * A.defect Q)) := by
  have hD := A.integrable_interaction_sq Q hμ
  have hd := A.defect_nonneg Q
  have hρ := observed_finite (H := A.height) hD
  have hτ := observed_finite (H := fun p : E × ℝ => A.height p.1 * p.2)
    (integrable_const (μ := μ.prod uniform) (2 * A.defect Q))
  have hi {ν : Measure ℝ} [IsFiniteMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hb)
  have hJ : Measurable (fun p : E × ℝ => A.height p.1 * p.2) := by fun_prop
  have hp : Integrable (fun p => f (A.height p.1 * p.2)) (μ.prod uniform) :=
    Integrable.of_bound (hf.comp hJ).aestronglyMeasurable K (ae_of_all _ fun _ => hb _)
  have hh : Integrable (fun x => f (A.height x)) μ :=
    Integrable.of_bound (hf.comp A.measurable_height).aestronglyMeasurable K
      (ae_of_all _ fun _ => hb _)
  have h₁ := hD.mul_bdd hh.aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have h₂ := hp.integral_prod_left.const_mul (2 * A.defect Q)
  have h₃ := hh.const_mul (4 * A.defect Q)
  have h₁₂ : Integrable (fun x => A.interaction Q x ^ 2 * f (A.height x) +
      2 * A.defect Q * (∫ t, f (A.height x * t) ∂uniform)) μ := h₁.add h₂
  unfold residual
  rw [integral_sub h₁₂ h₃, integral_add h₁ h₂, integral_add_measure hi hi,
    observed_integral A.measurable_height (by fun_prop) (fun _ => sq_nonneg _) hf,
    observed_integral hJ measurable_const (fun _ => by positivity) hf,
    observed_integral A.measurable_height measurable_const (fun _ => by positivity) hf,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_prod _ hp]

variable [Nonempty ι] {Q}

theorem gaussian_bias (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0) :
    observed γ A.height (fun x => A.interaction Q x ^ 2) +
      observed ((stdGaussian E).prod uniform) (fun p => A.height p.1 * p.2)
        (fun _ => 2 * A.defect Q) =
      observed γ A.height (fun _ => 4 * A.defect Q) := by
  have hρ := observed_finite (H := A.height) (A.integrable_interaction_sq Q A.ae_regular)
  have hτ := observed_finite (H := fun p : E × ℝ => A.height p.1 * p.2)
    (integrable_const (μ := (stdGaussian E).prod uniform) (2 * A.defect Q))
  have hν := observed_finite (H := A.height) (integrable_const (μ := γ) (4 * A.defect Q))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply sub_eq_zero.mp
  rw [← A.integral_residual Q A.ae_regular f.continuous.measurable f.norm_coe_le_norm]
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine gaussian_zero_of_shells (A.ne_zero i)
    (A.measurable_residual Q f.continuous.measurable) fun r hr => ?_
  let g t := f (r ^ 2 * t)
  have hg : Measurable g := by unfold g; fun_prop
  have he (x : E) : A.residual Q f (r • x) = A.residual Q g x := by
    simp only [residual, A.interaction_smul Q x hr, A.height_smul, g, mul_assoc]
  simp_rw [he]
  rw [A.integral_residual Q A.ae_surface_regular hg (fun _ => f.norm_coe_le_norm _),
    A.surface_bias hs hd, sub_self]

end TruthMines.ReciprocalIsotropy.Arrangement
