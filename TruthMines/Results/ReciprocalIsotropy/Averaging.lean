module

public import TruthMines.Results.ReciprocalIsotropy.Variance

/-!
# From powers to arbitrary functions of the height

The multiplier (2n+1)/(n+1) is 2 minus the nth moment of a uniform
variable on the unit interval. This identifies the law biased by a
squared reciprocal interaction, without computing a density.
-/

@[expose] public section

open MeasureTheory Set Real Finset

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {H D : α → ℝ}

def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioc]

private lemma uniform_moment (n : ℕ) : (∫ x, x ^ n ∂uniform) = 1 / ((n : ℝ) + 1) := by
  rw [uniform, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

private lemma observed_support (hH : Measurable H) (h : ∀ᵐ x ∂μ, H x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂observed μ H D, t ∈ Icc (0 : ℝ) 1 := by
  rw [observed, ae_map_iff hH.aemeasurable (p := fun t => t ∈ Icc (0 : ℝ) 1) measurableSet_Icc]
  exact withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (D x)) h

lemma observed_finite (hi : Integrable D μ) : IsFiniteMeasure (observed μ H D) := by
  have := isFiniteMeasure_withDensity_ofReal hi.2
  unfold observed
  infer_instance

private lemma integral_dilate_pow [IsFiniteMeasure μ] (n : ℕ) :
    (∫ p, (H p.1 * p.2) ^ n ∂μ.prod uniform) =
      (∫ x, H x ^ n ∂μ) * (1 / ((n : ℝ) + 1)) := by
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x => H x ^ n) (fun t => t ^ n), uniform_moment]

lemma uniform_support (h : ∀ᵐ x ∂μ, H x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ p ∂μ.prod uniform, H p.1 * p.2 ∈ Icc (0 : ℝ) 1 := by
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae ht] with p hp hq
  exact ⟨mul_nonneg hp.1 hq.1.le, (mul_le_of_le_one_left hq.1.le hp.2).trans hq.2⟩

namespace Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : Arrangement ι E) [Nonempty ι] {Q : ι → ι → ℝ}

local notation "σ" => surface E

/-- An equality of finite measures giving the full dependence of the
squared interaction on the height. The second term uses an independent
uniform contraction of the height. -/
theorem surface_bias (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0) :
    observed σ A.height (fun x => A.interaction Q x ^ 2) +
      observed ((surface E).prod uniform) (fun p => A.height p.1 * p.2)
        (fun _ => 2 * A.defect Q) =
      observed σ A.height (fun _ => 4 * A.defect Q) := by
  let ρ := observed σ A.height (fun x => A.interaction Q x ^ 2)
  let J := fun p : E × ℝ => A.height p.1 * p.2
  let τ := observed ((surface E).prod uniform) J (fun _ => 2 * A.defect Q)
  have hJ : Measurable J := by unfold J; fun_prop
  have hD : Measurable (fun x => A.interaction Q x ^ 2) := by fun_prop
  have hd₀ := A.defect_nonneg Q
  have hρ : IsFiniteMeasure ρ := observed_finite (A.integrable_interaction_sq Q A.ae_surface_regular)
  have hτ : IsFiniteMeasure τ := observed_finite (integrable_const _)
  have hsρ : ∀ᵐ t ∂ρ, t ∈ Icc (0 : ℝ) 1 :=
    observed_support A.measurable_height A.ae_surface_height
  have hsτ : ∀ᵐ t ∂τ, t ∈ Icc (0 : ℝ) 1 :=
    observed_support hJ (uniform_support A.ae_surface_height)
  have he : observed (ρ + τ) id (fun _ => 1) = ρ + τ := by simp [observed]
  change ρ + τ = _
  rw [← he]
  refine observed_eq_of_moments measurable_id (ae_add_measure_iff.mpr ⟨hsρ, hsτ⟩)
    measurable_const (fun _ => zero_le_one) (integrable_const _) A.measurable_height
    A.ae_surface_height measurable_const (fun _ => by positivity) (integrable_const _) ?_
  intro n
  have hi {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1) :
      Integrable (fun t => t ^ n) ν := by
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1 ?_
    filter_upwards [hν] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 _)]
    exact pow_le_one₀ ht.1 ht.2
  simp only [one_mul, id_eq]
  rw [integral_add_measure (hi hsρ) (hi hsτ)]
  unfold ρ τ
  rw [observed_integral A.measurable_height hD (fun _ => sq_nonneg _) (by fun_prop),
    observed_integral hJ measurable_const (fun _ => by positivity) (by fun_prop),
    A.surface_variance hs hd, integral_const_mul, integral_const_mul]
  unfold J
  rw [integral_dilate_pow, factor]
  field_simp
  ring

end Arrangement
end TruthMines.ReciprocalIsotropy
