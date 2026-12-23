module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Logic.Function.DependsOn

/-!
# Specifications and Gibbs measures

Let `V` be a set of sites and `S` a measurable space of spins. A specification
(`IsSpecification`) is a consistent family of probability measures `γ Λ η` on `V → S`, for finite
`Λ ⊆ V` and boundary conditions `η`. A probability measure `μ` on `V → S` is a Gibbs measure for `γ`
(`IsGibbsMeasure`) if it does not change when the configuration in a finite set `Λ` is resampled
from `γ Λ`.

Main results:

* `isGibbsMeasure_iff_condExp`: `μ` is a Gibbs measure exactly if it satisfies the
  **Dobrushin–Lanford–Ruelle equations**, that is, if `γ Λ` gives the conditional probabilities
  under `μ` given the configuration off `Λ`;
* `IsGibbsMeasure.eq_of_forall_local`: there is at most one Gibbs measure if, for every local event,
  the probabilities under `γ Λ η` come close to a constant, uniformly in `η`;
* `IsSpecification.exists_isGibbsMeasure_tendsto`, `IsSpecification.exists_isGibbsMeasure`: if `S`
  is finite, `V` is countable and the probabilities of local events are continuous in the boundary
  condition, then the limits of the measures in finite volume are Gibbs measures, so that **Gibbs
  measures exist**;
* `IsSpecification.tendsto_of_unique`: under the same conditions, if there is only one Gibbs
  measure, then the measures in finite volume converge to it for all boundary conditions.

An event is local if it depends on finitely many coordinates, in the sense of Mathlib's `DependsOn`.
The specifications here are not required to come from an interaction. For Gibbs measures of a
finite-range interaction which satisfies Dobrushin's condition, see
`TruthMines.Core.MeasureTheory.GaugeTheory.DobrushinComparison`.

References: R. L. Dobrushin, *Theory Probab. Appl.* 13 (1968) 197–224; O. E. Lanford and D. Ruelle,
*Comm. Math. Phys.* 13 (1969) 194–215; H.-O. Georgii, *Gibbs Measures and Phase Transitions*, de
Gruyter, 2nd ed., 2011.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure Filter Topology

variable {V S : Type*} [MeasurableSpace S]

/-! ## Definitions -/

/-- A specification: a family of probability measures `γ Λ η` on configurations `V → S`, for finite
`Λ ⊆ V` and boundary conditions `η`. -/
structure IsSpecification (γ : Finset V → (V → S) → Measure (V → S)) : Prop where
  isProbabilityMeasure (Λ : Finset V) (η : V → S) : IsProbabilityMeasure (γ Λ η)
  /-- The measure depends measurably on the configuration off `Λ`, and only on it. -/
  measurable_apply (Λ : Finset V) {A : Set (V → S)} : MeasurableSet A →
    Measurable[cylinderEvents (Λ : Set V)ᶜ] fun η ↦ γ Λ η A
  /-- The configuration off `Λ` is the boundary condition. -/
  apply_inter (Λ : Finset V) (η : V → S) {A B : Set (V → S)} : MeasurableSet A →
    MeasurableSet[cylinderEvents (Λ : Set V)ᶜ] B → γ Λ η (A ∩ B) = B.indicator (γ Λ · A) η
  /-- Consistency: resampling a smaller volume does not change the measure. -/
  lintegral_apply {Λ Λ' : Finset V} (h : Λ ⊆ Λ') (η : V → S) {A : Set (V → S)} : MeasurableSet A →
    ∫⁻ σ, γ Λ σ A ∂γ Λ' η = γ Λ' η A

/-- A Gibbs measure for a family `γ` of measures in finite volume. -/
structure IsGibbsMeasure (γ : Finset V → (V → S) → Measure (V → S)) (μ : Measure (V → S)) :
    Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  lintegral_apply (Λ : Finset V) {A : Set (V → S)} : MeasurableSet A → ∫⁻ η, γ Λ η A ∂μ = μ A

variable {γ : Finset V → (V → S) → Measure (V → S)} {μ ν : Measure (V → S)} {A : Set (V → S)}

theorem IsSpecification.measurable_apply' (hγ : IsSpecification γ) (Λ : Finset V)
    (hA : MeasurableSet A) : Measurable fun η ↦ γ Λ η A :=
  (hγ.measurable_apply Λ hA).mono cylinderEvents_le_pi le_rfl

theorem IsSpecification.integral_real (hγ : IsSpecification γ) (Λ : Finset V)
    (hA : MeasurableSet A) (μ : Measure (V → S)) :
    ∫ η, (γ Λ η).real A ∂μ = (∫⁻ η, γ Λ η A ∂μ).toReal := by
  have := hγ.isProbabilityMeasure
  exact integral_toReal (hγ.measurable_apply' Λ hA).aemeasurable
    (.of_forall fun η ↦ measure_lt_top _ _)

theorem IsGibbsMeasure.integral_real (hγ : IsSpecification γ) (hμ : IsGibbsMeasure γ μ)
    (Λ : Finset V) (hA : MeasurableSet A) : ∫ η, (γ Λ η).real A ∂μ = μ.real A := by
  rw [hγ.integral_real Λ hA, hμ.lintegral_apply Λ hA, measureReal_def]

/-- **The DLR equations.** A probability measure is a Gibbs measure exactly if, for every finite
`Λ`, the conditional probabilities given the configuration off `Λ` are those of `γ Λ`. -/
theorem isGibbsMeasure_iff_condExp (hγ : IsSpecification γ) [IsProbabilityMeasure μ] :
    IsGibbsMeasure γ μ ↔ ∀ (Λ : Finset V) (A : Set (V → S)), MeasurableSet A →
      μ[A.indicator fun _ ↦ (1 : ℝ) | cylinderEvents (Λ : Set V)ᶜ] =ᵐ[μ]
        fun η ↦ (γ Λ η).real A := by
  have hp := hγ.isProbabilityMeasure
  have hint (Λ : Finset V) {A : Set (V → S)} (hA : MeasurableSet A) :
      Integrable (fun η ↦ (γ Λ η).real A) μ :=
    .of_bound (hγ.measurable_apply' Λ hA).ennreal_toReal.aestronglyMeasurable 1
      (.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  constructor
  · intro hμ Λ A hA
    refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi
      ((integrable_const 1).indicator hA) (fun B _ _ ↦ (hint Λ hA).integrableOn)
      (fun B hB _ ↦ ?_)
      (hγ.measurable_apply Λ hA).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable).symm
    have hB' : MeasurableSet B := cylinderEvents_le_pi _ hB
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_restrict_apply hA,
      ← hμ.integral_real hγ Λ (hA.inter hB'), ← integral_indicator hB']
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    simp only [measureReal_def, hγ.apply_inter Λ η hA hB]
    by_cases hη : η ∈ B <;> simp [hη]
  · refine fun h ↦ ⟨inferInstance, fun Λ A hA ↦ ?_⟩
    have h₁ := integral_congr_ae (h Λ A hA)
    rw [integral_condExp cylinderEvents_le_pi, integral_indicator_const _ hA, smul_eq_mul, mul_one,
      hγ.integral_real Λ hA, measureReal_def] at h₁
    refine ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ne_of_lt ?_)).1 h₁).symm
    exact (lintegral_mono fun η ↦ prob_le_one).trans_lt (by simp)

/-! ## Local events -/

/-- The probabilities of local events determine a probability measure on configurations. -/
theorem measure_ext_of_local [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (F : Finset V) (A : Set (V → S)), DependsOn (· ∈ A) (F : Set V) → MeasurableSet A →
      μ A = ν A) : μ = ν := by
  refine ext_of_generate_finite (measurableCylinders fun _ : V ↦ S)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun A hA ↦ ?_) (by simp)
  obtain ⟨F, B, hB, rfl⟩ := (mem_measurableCylinders _).1 hA
  refine h F _ (fun σ σ' hσ ↦ ?_) (MeasurableSet.cylinder F hB)
  have : F.restrict σ = F.restrict σ' := funext fun x ↦ hσ x x.2
  simp only [mem_cylinder, this]

/-- If the measures in finite volume converge on local events, uniformly in the boundary condition,
there is at most one Gibbs measure. -/
theorem IsGibbsMeasure.eq_of_forall_local (hγ : IsSpecification γ)
    (h : ∀ (F : Finset V) (A : Set (V → S)), DependsOn (· ∈ A) (F : Set V) → MeasurableSet A →
      ∃ c : ℝ, ∀ ε > 0, ∃ Λ, ∀ η, |(γ Λ η).real A - c| ≤ ε)
    (hμ : IsGibbsMeasure γ μ) (hν : IsGibbsMeasure γ ν) : μ = ν := by
  have := hγ.isProbabilityMeasure
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  refine measure_ext_of_local fun F A hF hA ↦ ?_
  obtain ⟨c, hc⟩ := h F A hF hA
  have key {ρ : Measure (V → S)} (hρ : IsGibbsMeasure γ ρ) : ρ.real A = c := by
    have := hρ.isProbabilityMeasure
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    obtain ⟨Λ, hΛ⟩ := hc ε hε
    have hi : Integrable (fun η ↦ (γ Λ η).real A) ρ :=
      .of_bound (hγ.measurable_apply' Λ hA).ennreal_toReal.aestronglyMeasurable 1
        (.of_forall fun η ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    have h₁ : ∫ η, ((γ Λ η).real A - c) ∂ρ = ρ.real A - c := by
      rw [integral_sub hi (integrable_const c), hρ.integral_real hγ Λ hA]
      simp
    rw [← h₁]
    have h₂ := norm_integral_le_of_norm_le_const (μ := ρ) (C := ε)
      (f := fun η ↦ (γ Λ η).real A - c) (.of_forall hΛ)
    simpa using h₂
  exact (measureReal_eq_measureReal_iff).1 ((key hμ).trans (key hν).symm)

/-! ## Existence by compactness -/

section Existence

variable [TopologicalSpace S] [DiscreteTopology S]

omit [MeasurableSpace S] in
/-- A function of finitely many discrete coordinates is continuous. -/
theorem continuous_of_dependsOn {X : Type*} [TopologicalSpace X] {f : (V → S) → X} {F : Finset V}
    (hf : DependsOn f (F : Set V)) : Continuous f := by
  classical
  rcases isEmpty_or_nonempty (V → S) with h | ⟨⟨σ₀⟩⟩
  · exact continuous_of_const fun σ ↦ (h.false σ).elim
  · have : f = (fun ρ : F → S ↦ f fun x ↦ if h : x ∈ F then ρ ⟨x, h⟩ else σ₀ x) ∘ F.restrict := by
      funext σ
      exact hf fun x hx ↦ by simp [Finset.mem_coe.1 hx]
    rw [this]
    exact continuous_of_discreteTopology.comp (by fun_prop)

variable [Finite S] [MeasurableSingletonClass S]

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- Local events are measurable if the spin space is finite. -/
theorem measurableSet_of_local {F : Finset V} (hA : DependsOn (· ∈ A) (F : Set V)) :
    MeasurableSet A := by
  have h : A = F.restrict ⁻¹' (F.restrict '' A) := by
    refine (Set.subset_preimage_image _ _).antisymm ?_
    rintro σ ⟨σ', hσ', h⟩
    exact (hA fun x hx ↦ congrFun h ⟨x, hx⟩).mp hσ'
  rw [h]
  exact (Finset.measurable_restrict F) (Set.toFinite _).measurableSet

variable [Countable V]

/-- **Limits of measures in finite volume are Gibbs measures.** Let `S` be finite, and suppose that
the probabilities of local events under `γ Λ η` are continuous in `η`. Along every ultrafilter for
which the volumes increase to `V`, the measures in finite volume with any boundary conditions
converge on local events to a Gibbs measure. -/
theorem IsSpecification.exists_isGibbsMeasure_tendsto (hγ : IsSpecification γ)
    (hc : ∀ (Λ F : Finset V) (A : Set (V → S)), DependsOn (· ∈ A) (F : Set V) →
      Continuous fun η ↦ (γ Λ η).real A)
    {κ : Type*} (U : Ultrafilter κ) {Λs : κ → Finset V} (hΛ : Tendsto Λs U atTop)
    (ηs : κ → V → S) :
    ∃ μ, IsGibbsMeasure γ μ ∧ ∀ (F : Finset V) (A : Set (V → S)),
      DependsOn (· ∈ A) (F : Set V) →
        Tendsto (fun k ↦ (γ (Λs k) (ηs k)).real A) U (𝓝 (μ.real A)) := by
  have hp := hγ.isProbabilityMeasure
  have : BorelSpace S := ⟨by
    rw [borel_eq_top_of_discrete]
    exact eq_top_iff.2 fun s _ ↦ s.toFinite.measurableSet⟩
  let νs : κ → ProbabilityMeasure (V → S) := fun k ↦ ⟨γ (Λs k) (ηs k), hp _ _⟩
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map νs) (by simp)
  have hμ : Tendsto νs U (𝓝 μ) := hμ
  have hlim (F : Finset V) (A : Set (V → S)) (hA : DependsOn (· ∈ A) (F : Set V)) :
      Tendsto (fun k ↦ (γ (Λs k) (ηs k)).real A) U (𝓝 ((μ : Measure (V → S)).real A)) := by
    have hcl : IsClopen A := by
      let _ : TopologicalSpace Prop := ⊥
      have : DiscreteTopology Prop := ⟨rfl⟩
      simpa using (isClopen_discrete {True}).preimage (continuous_of_dependsOn hA)
    exact (NNReal.continuous_coe.tendsto _).comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ hcl)
  refine ⟨μ, ⟨μ.2, fun Λ A hA ↦ ?_⟩, hlim⟩
  -- Both sides are probability measures, and they agree on local events.
  have hm : Measurable (γ Λ) := Measure.measurable_of_measurable_coe _ fun A hA ↦
    hγ.measurable_apply' Λ hA
  have hbp : IsProbabilityMeasure ((μ : Measure (V → S)).bind (γ Λ)) :=
    ⟨by rw [Measure.bind_apply .univ hm.aemeasurable]; simp⟩
  rw [← Measure.bind_apply hA hm.aemeasurable]
  congr 1
  refine measure_ext_of_local fun F A hF hA ↦ (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_def, Measure.bind_apply hA hm.aemeasurable, ← hγ.integral_real Λ hA]
  let f : BoundedContinuousFunction (V → S) ℝ :=
    .ofNormedAddCommGroup (fun η ↦ (γ Λ η).real A) (hc Λ F A hF) 1 fun η ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have h₁ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) f
  refine tendsto_nhds_unique h₁ ((hlim F A hF).congr' ?_)
  filter_upwards [hΛ.eventually_ge_atTop Λ] with k hk
  change _ = ∫ η, (γ Λ η).real A ∂γ (Λs k) (ηs k)
  rw [hγ.integral_real Λ hA, hγ.lintegral_apply hk _ hA, measureReal_def]

/-- **Existence of Gibbs measures** for a finite spin space, if the probabilities of local events
are continuous in the boundary condition. -/
theorem IsSpecification.exists_isGibbsMeasure [Nonempty S] (hγ : IsSpecification γ)
    (hc : ∀ (Λ F : Finset V) (A : Set (V → S)), DependsOn (· ∈ A) (F : Set V) →
      Continuous fun η ↦ (γ Λ η).real A) : ∃ μ, IsGibbsMeasure γ μ := by
  classical
  obtain ⟨μ, hμ, -⟩ := hγ.exists_isGibbsMeasure_tendsto hc (Ultrafilter.of atTop) (Λs := id)
    (Ultrafilter.of_le _) fun _ _ ↦ Classical.arbitrary S
  exact ⟨μ, hμ⟩

/-- If there is only one Gibbs measure, the measures in finite volume converge to it for all
boundary conditions, which may depend on the volume. -/
theorem IsSpecification.tendsto_of_unique (hγ : IsSpecification γ)
    (hc : ∀ (Λ F : Finset V) (A : Set (V → S)), DependsOn (· ∈ A) (F : Set V) →
      Continuous fun η ↦ (γ Λ η).real A)
    (hμ : ∀ ν, IsGibbsMeasure γ ν → ν = μ) (η : Finset V → V → S) {F : Finset V}
    (hA : DependsOn (· ∈ A) (F : Set V)) :
    Tendsto (fun Λ ↦ (γ Λ (η Λ)).real A) atTop (𝓝 (μ.real A)) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU ↦ ?_
  obtain ⟨ν, hν, h⟩ := hγ.exists_isGibbsMeasure_tendsto hc U (Λs := id) hU η
  exact hμ ν hν ▸ h F A hA

end Existence

end TruthMines.Core.Probability.StatMech
