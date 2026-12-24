module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import TruthMines.Core.Probability.StatMech.Gibbs.Specification

/-!
# Measures in finite volume given by weights

Let `S` be a finite set of spins and `Λ` a finite set of sites. For a weight `w σ > 0`, the measure
`weightMeasure w Λ η` is the law of a random configuration `σ : V → S` which agrees with `η` off `Λ`
and has a probability proportional to `w σ`. The configuration with the values `τ` in `Λ` is
`extendSpin Λ η τ`.

* `isSpecification_weightMeasure`: these measures form a specification if, for `Λ ⊆ Λ'`, the part of
  the weight for `Λ'` which does not belong to `Λ` does not change if the configuration is changed
  in `Λ`. Consistency follows from the symmetry of the resampling in `Λ`: the old and the new
  configuration can be exchanged (`sum_extendSpin_swap`).
* `dependsOn_weightMeasure_real`: the probability of a local event depends on finitely many
  coordinates of the boundary condition if the weight is local.

The Potts model and the Ising model in a magnetic field are of this form.

Reference: H.-O. Georgii, *Gibbs Measures and Phase Transitions*, de Gruyter, 2nd ed., 2011,
Chapter 2.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure

variable {V S : Type*} {Λ Λ' : Finset V} {x : V}

/-! ## Changing a configuration in a finite set -/

open Classical in
/-- The configuration which is `τ` on `Λ` and `η` off `Λ`. -/
noncomputable def extendSpin (Λ : Finset V) (η : V → S) (τ : Λ → S) : V → S :=
  fun x ↦ if h : x ∈ Λ then τ ⟨x, h⟩ else η x

theorem extendSpin_of_mem {η : V → S} {τ : Λ → S} (hx : x ∈ Λ) :
    extendSpin Λ η τ x = τ ⟨x, hx⟩ := dite_eq_left hx

theorem extendSpin_of_notMem {η : V → S} {τ : Λ → S} (hx : x ∉ Λ) :
    extendSpin Λ η τ x = η x := dite_eq_right hx

theorem extendSpin_congr {η η' : V → S} (h : ∀ x ∉ Λ, η x = η' x) (τ : Λ → S) :
    extendSpin Λ η τ = extendSpin Λ η' τ := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [extendSpin_of_mem hx, extendSpin_of_mem hx]
  · rw [extendSpin_of_notMem hx, extendSpin_of_notMem hx, h x hx]

theorem extendSpin_extendSpin (η : V → S) (τ ρ : Λ → S) :
    extendSpin Λ (extendSpin Λ η τ) ρ = extendSpin Λ η ρ :=
  extendSpin_congr (fun _ hx ↦ extendSpin_of_notMem hx) ρ

theorem extendSpin_restrict (Λ : Finset V) (σ : V → S) : extendSpin Λ σ (Λ.restrict σ) = σ := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [extendSpin_of_mem hx, Finset.restrict]
  · rw [extendSpin_of_notMem hx]

open Classical in
/-- Resampling in `Λ ⊆ Λ'` is symmetric: the old and the new configuration can be exchanged. -/
theorem sum_extendSpin_swap [Fintype S] {M : Type*} [AddCommMonoid M] (h : Λ ⊆ Λ')
    (η : V → S) (K : (V → S) → (V → S) → M) :
    ∑ τ : Λ' → S, ∑ ρ : Λ → S, K (extendSpin Λ' η τ) (extendSpin Λ (extendSpin Λ' η τ) ρ) =
      ∑ τ : Λ' → S, ∑ ρ : Λ → S, K (extendSpin Λ (extendSpin Λ' η τ) ρ) (extendSpin Λ' η τ) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  -- The new values on `Λ'`, and the old values on `Λ`.
  let e (x : (Λ' → S) × (Λ → S)) : (Λ' → S) × (Λ → S) :=
    (Λ'.restrict (extendSpin Λ (extendSpin Λ' η x.1) x.2), Λ.restrict (extendSpin Λ' η x.1))
  have h₁ (x : (Λ' → S) × (Λ → S)) :
      extendSpin Λ' η (e x).1 = extendSpin Λ (extendSpin Λ' η x.1) x.2 := by
    rw [← extendSpin_restrict Λ' (extendSpin Λ (extendSpin Λ' η x.1) x.2)]
    refine extendSpin_congr (fun y hy ↦ ?_) _
    rw [extendSpin_of_notMem fun hy' ↦ hy (h hy'), extendSpin_of_notMem hy]
  have h₂ (x : (Λ' → S) × (Λ → S)) :
      extendSpin Λ (extendSpin Λ' η (e x).1) (e x).2 = extendSpin Λ' η x.1 := by
    rw [h₁, extendSpin_extendSpin]
    exact extendSpin_restrict _ _
  have he (x : (Λ' → S) × (Λ → S)) : e (e x) = x := by
    refine Prod.ext ?_ ?_
    · change Λ'.restrict (extendSpin Λ (extendSpin Λ' η (e x).1) (e x).2) = x.1
      rw [h₂]
      funext y
      exact extendSpin_of_mem y.2
    · change Λ.restrict (extendSpin Λ' η (e x).1) = x.2
      rw [h₁]
      funext y
      exact extendSpin_of_mem y.2
  refine Finset.sum_bij' (fun x _ ↦ e x) (fun x _ ↦ e x) (by simp) (by simp)
    (fun x _ ↦ he x) (fun x _ ↦ he x) fun x _ ↦ ?_
  rw [h₂, h₁]

/-! ## Measurability -/

section Measurable

variable [MeasurableSpace S]

theorem measurable_extendSpin (Λ : Finset V) (τ : Λ → S) :
    Measurable[cylinderEvents (Λ : Set V)ᶜ] fun η : V → S ↦ extendSpin Λ η τ := by
  rw [@measurable_pi_iff]
  intro x
  by_cases hx : x ∈ Λ
  · simp only [extendSpin_of_mem hx, measurable_const]
  · simp only [extendSpin_of_notMem hx]
    exact measurable_cylinderEvent_apply (by simpa using hx)

/-- An event which is measurable for the coordinates in `Δ` depends only on them. -/
theorem dependsOn_of_measurableSet_cylinderEvents {Δ : Set V} {B : Set (V → S)}
    (hB : MeasurableSet[cylinderEvents Δ] B) : DependsOn (· ∈ B) Δ := by
  have hle : cylinderEvents (X := fun _ : V ↦ S) Δ ≤ MeasurableSpace.comap Δ.domRestrict ⊤ := by
    refine iSup₂_le fun x hx ↦ ?_
    rintro _ ⟨s, -, rfl⟩
    exact ⟨{ρ | ρ ⟨x, hx⟩ ∈ s}, trivial, rfl⟩
  obtain ⟨B', -, rfl⟩ := hle _ hB
  intro σ σ' h
  have : Δ.domRestrict σ = Δ.domRestrict σ' := funext fun x ↦ h x x.2
  simp only [Set.mem_preimage, this]

end Measurable

/-! ## The measures -/

section Weights

variable [Fintype S] [MeasurableSpace S] {w : (V → S) → ℝ}

open Classical in
/-- The law of a random configuration which agrees with `η` off `Λ`, with probabilities proportional
to the weight `w`. -/
noncomputable def weightMeasure (w : (V → S) → ℝ) (Λ : Finset V) (η : V → S) : Measure (V → S) :=
  ∑ τ : Λ → S, ENNReal.ofReal (w (extendSpin Λ η τ) /
    ∑ τ' : Λ → S, w (extendSpin Λ η τ')) • dirac (extendSpin Λ η τ)

omit [MeasurableSpace S] in
open Classical in
theorem sum_weight_pos (hw : ∀ σ, 0 < w σ) (Λ : Finset V) (η : V → S) :
    0 < ∑ τ : Λ → S, w (extendSpin Λ η τ) :=
  Finset.sum_pos (fun _ _ ↦ hw _) ⟨Λ.restrict η, Finset.mem_univ _⟩

open Classical in
/-- The probability of an event under `weightMeasure`. -/
theorem measureReal_weightMeasure (hw : ∀ σ, 0 < w σ) (Λ : Finset V) (η : V → S)
    {A : Set (V → S)} (hA : MeasurableSet A) : (weightMeasure w Λ η).real A =
      (∑ τ : Λ → S, A.indicator w (extendSpin Λ η τ)) /
        ∑ τ : Λ → S, w (extendSpin Λ η τ) := by
  have h₀ (τ : Λ → S) : 0 ≤ w (extendSpin Λ η τ) / ∑ τ' : Λ → S, w (extendSpin Λ η τ') :=
    div_nonneg (hw _).le (Finset.sum_nonneg fun _ _ ↦ (hw _).le)
  rw [measureReal_def, weightMeasure, finsetSum_apply, ENNReal.toReal_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Measure.smul_apply, dirac_apply' _ hA, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (h₀ τ)]
    by_cases hτ : extendSpin Λ η τ ∈ A <;> simp [Set.indicator, hτ]
  · intro τ _
    rw [Measure.smul_apply, dirac_apply' _ hA, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases hτ : extendSpin Λ η τ ∈ A <;> simp [Set.indicator, hτ]

open Classical in
/-- The mean of a function under `weightMeasure`. -/
theorem integral_weightMeasure (hw : ∀ σ, 0 < w σ) (Λ : Finset V) (η : V → S) {f : (V → S) → ℝ}
    (hf : Measurable f) : ∫ σ, f σ ∂weightMeasure w Λ η =
      (∑ τ : Λ → S, w (extendSpin Λ η τ) * f (extendSpin Λ η τ)) /
        ∑ τ : Λ → S, w (extendSpin Λ η τ) := by
  have hZ := sum_weight_pos hw Λ η
  have hi (τ : Λ → S) : Integrable f (dirac (extendSpin Λ η τ)) :=
    integrable_dirac' hf.stronglyMeasurable (by simp)
  rw [weightMeasure, integral_finsetSum_measure fun τ _ ↦
    (hi τ).smul_measure ENNReal.ofReal_ne_top, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (div_nonneg (hw _).le hZ.le), smul_eq_mul]
  ring

theorem isProbabilityMeasure_weightMeasure (hw : ∀ σ, 0 < w σ) (Λ : Finset V) (η : V → S) :
    IsProbabilityMeasure (weightMeasure w Λ η) := by
  classical
  have h := measureReal_weightMeasure hw Λ η MeasurableSet.univ
  simp only [Set.indicator_univ] at h
  rw [div_self (sum_weight_pos hw Λ η).ne'] at h
  exact ⟨by rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h⟩

/-- **Relabelling the sites** by a bijection `φ`. -/
theorem integral_weightMeasure_map {V' : Type*} {w : (V' → S) → ℝ} (hw : ∀ σ, 0 < w σ) (φ : V ≃ V')
    (Λ : Finset V) (η : V' → S) {f : (V' → S) → ℝ} (hf : Measurable f) :
    ∫ σ, f σ ∂weightMeasure w (Λ.map φ.toEmbedding) η =
      ∫ σ, f (σ ∘ φ.symm) ∂weightMeasure (fun σ ↦ w (σ ∘ φ.symm)) Λ (η ∘ φ) := by
  classical
  have hf' : Measurable fun σ : V → S ↦ f (σ ∘ φ.symm) :=
    hf.comp (.of_eval fun x ↦ measurable_pi_apply (φ.symm x))
  rw [integral_weightMeasure hw _ η hf, integral_weightMeasure (fun _ ↦ hw _) Λ _ hf']
  let e₀ : Λ ≃ Λ.map φ.toEmbedding := φ.subtypeEquiv fun x ↦ by simp
  let e : (Λ → S) ≃ (Λ.map φ.toEmbedding → S) := e₀.arrowCongr (.refl S)
  have he (τ : Λ → S) :
      extendSpin (Λ.map φ.toEmbedding) η (e τ) = extendSpin Λ (η ∘ φ) τ ∘ φ.symm := by
    funext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [Function.comp_apply, φ.symm_apply_apply]
    by_cases hx : x ∈ Λ
    · have hy : φ x ∈ Λ.map φ.toEmbedding := Finset.mem_map_of_mem φ.toEmbedding hx
      rw [extendSpin_of_mem hx, extendSpin_of_mem hy]
      exact congrArg τ ((Equiv.symm_apply_eq e₀).2 rfl)
    · rw [extendSpin_of_notMem hx, extendSpin_of_notMem fun hy ↦ hx (by simpa using hy),
        Function.comp_apply]
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
  simp only [he]

/-- **Monotonicity in the boundary condition** (Holley). If the weight satisfies the lattice
condition, the mean of an increasing function increases with the boundary condition. -/
theorem integral_weightMeasure_mono [DistribLattice S] (hw : ∀ σ, 0 < w σ)
    (hlat : ∀ σ σ', w σ * w σ' ≤ w (σ ⊓ σ') * w (σ ⊔ σ')) (Λ : Finset V) {η η' : V → S}
    (hη : η ≤ η') {f : (V → S) → ℝ} (hf : Monotone f) (hfm : Measurable f) :
    ∫ σ, f σ ∂weightMeasure w Λ η ≤ ∫ σ, f σ ∂weightMeasure w Λ η' := by
  classical
  have hZ := sum_weight_pos hw Λ η
  have hZ' := sum_weight_pos hw Λ η'
  rw [integral_weightMeasure hw Λ η hfm, integral_weightMeasure hw Λ η' hfm]
  set Z := ∑ τ : Λ → S, w (extendSpin Λ η τ)
  set Z' := ∑ τ : Λ → S, w (extendSpin Λ η' τ)
  have hext (τ : Λ → S) : extendSpin Λ η τ ≤ extendSpin Λ η' τ := fun x ↦ by
    by_cases hx : x ∈ Λ
    · rw [extendSpin_of_mem hx, extendSpin_of_mem hx]
    · rw [extendSpin_of_notMem hx, extendSpin_of_notMem hx]
      exact hη x
  have hmono : Monotone fun τ : Λ → S ↦ f (extendSpin Λ η' τ) := fun τ τ' h ↦ hf fun x ↦ by
    by_cases hx : x ∈ Λ
    · rw [extendSpin_of_mem hx, extendSpin_of_mem hx]
      exact h _
    · rw [extendSpin_of_notMem hx, extendSpin_of_notMem hx]
  obtain ⟨c, hc⟩ := (Set.finite_range fun τ : Λ → S ↦ f (extendSpin Λ η' τ)).bddBelow
  have h₁ := holley (μ := fun τ : Λ → S ↦ f (extendSpin Λ η' τ) - c)
    (f := fun τ ↦ w (extendSpin Λ η τ) / Z) (g := fun τ ↦ w (extendSpin Λ η' τ) / Z')
    (fun τ ↦ sub_nonneg.2 (hc ⟨τ, rfl⟩)) (fun τ ↦ div_nonneg (hw _).le hZ.le)
    (fun τ ↦ div_nonneg (hw _).le hZ'.le) (fun τ τ' h ↦ sub_le_sub_right (hmono h) c)
    (by rw [← Finset.sum_div, ← Finset.sum_div, div_self hZ.ne', div_self hZ'.ne'])
    fun τ τ' ↦ by
      have h₂ : extendSpin Λ η (τ ⊓ τ') = extendSpin Λ η τ ⊓ extendSpin Λ η' τ' := by
        funext x
        by_cases hx : x ∈ Λ
        · simp [extendSpin_of_mem hx]
        · simpa [extendSpin_of_notMem hx] using hη x
      have h₃ : extendSpin Λ η' (τ ⊔ τ') = extendSpin Λ η τ ⊔ extendSpin Λ η' τ' := by
        funext x
        by_cases hx : x ∈ Λ
        · simp [extendSpin_of_mem hx]
        · simpa [extendSpin_of_notMem hx] using hη x
      rw [h₂, h₃, div_mul_div_comm, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hlat _ _) (by positivity)
  have h₄ : (∑ τ : Λ → S, w (extendSpin Λ η τ) * f (extendSpin Λ η τ)) / Z ≤
      (∑ τ : Λ → S, w (extendSpin Λ η τ) * f (extendSpin Λ η' τ)) / Z :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ ↦
      mul_le_mul_of_nonneg_left (hf (hext τ)) (hw _).le) hZ.le
  have h₅ (u : (Λ → S) → ℝ) (Y : ℝ) (hY : 0 < Y) (hu : ∑ τ, u τ = Y) :
      ∑ τ, (f (extendSpin Λ η' τ) - c) * (u τ / Y) =
        (∑ τ, u τ * f (extendSpin Λ η' τ)) / Y - c := by
    have h₆ : ∑ τ, u τ / Y = 1 := by rw [← Finset.sum_div, hu, div_self hY.ne']
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h₆, mul_one, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [h₅ _ Z hZ rfl, h₅ _ Z' hZ' rfl] at h₁
  linarith

/-- The probability of a local event depends on finitely many coordinates of the boundary condition,
if the weight is local. -/
theorem dependsOn_weightMeasure_real [DecidableEq V] (hw : ∀ σ, 0 < w σ) (Λ F : Finset V)
    {D : Finset V} (hD : DependsOn w (D : Set V)) {A : Set (V → S)} (hAm : MeasurableSet A)
    (hA : DependsOn (· ∈ A) (F : Set V)) :
    DependsOn (fun η ↦ (weightMeasure w Λ η).real A) (F ∪ D : Finset V) := fun η η' h ↦ by
  classical
  have hσ (τ : Λ → S) : ∀ x ∈ (F : Set V) ∪ D, extendSpin Λ η τ x = extendSpin Λ η' τ x :=
    fun x hx ↦ by
      by_cases hxΛ : x ∈ Λ
      · rw [extendSpin_of_mem hxΛ, extendSpin_of_mem hxΛ]
      · rw [extendSpin_of_notMem hxΛ, extendSpin_of_notMem hxΛ]
        exact h x (by simpa using hx)
  have hw' (τ : Λ → S) : w (extendSpin Λ η τ) = w (extendSpin Λ η' τ) :=
    hD fun x hx ↦ hσ τ x (.inr hx)
  have hi (τ : Λ → S) : extendSpin Λ η τ ∈ A ↔ extendSpin Λ η' τ ∈ A :=
    (hA fun x hx ↦ hσ τ x (.inl hx)).to_iff
  simp only [measureReal_weightMeasure hw Λ _ hAm, Set.indicator_apply, hw', hi]

open Classical in
/-- **A condition for a specification.** The weights `w Λ` give a specification if, for `Λ ⊆ Λ'`,
the quotient of the weights for `Λ'` and for `Λ` does not change if the configuration is changed in
`Λ`. -/
theorem isSpecification_weightMeasure {w : Finset V → (V → S) → ℝ} (hpos : ∀ Λ σ, 0 < w Λ σ)
    (hm : ∀ Λ, Measurable (w Λ)) (hw : ∀ {Λ Λ' : Finset V}, Λ ⊆ Λ' → ∀ (σ : V → S) (ρ : Λ → S),
      w Λ' (extendSpin Λ σ ρ) * w Λ σ = w Λ' σ * w Λ (extendSpin Λ σ ρ)) :
    IsSpecification fun (Λ : Finset V) (η : V → S) ↦ weightMeasure (w Λ) Λ η := by
  have hreal {Λ : Finset V} {η : V → S} (A : Set (V → S)) : weightMeasure (w Λ) Λ η A =
      ENNReal.ofReal ((weightMeasure (w Λ) Λ η).real A) := by
    have := isProbabilityMeasure_weightMeasure (hpos Λ) Λ η
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmeas (Λ : Finset V) {A : Set (V → S)} (hA : MeasurableSet A) :
      Measurable[cylinderEvents (Λ : Set V)ᶜ] fun η ↦ (weightMeasure (w Λ) Λ η).real A := by
    simp only [measureReal_weightMeasure (hpos _) Λ _ hA]
    refine Measurable.div (Finset.measurable_sum _ fun τ _ ↦ ?_)
      (Finset.measurable_sum _ fun τ _ ↦ ?_)
    · exact ((hm Λ).indicator hA).comp (measurable_extendSpin Λ τ)
    · exact (hm Λ).comp (measurable_extendSpin Λ τ)
  refine ⟨fun Λ ↦ isProbabilityMeasure_weightMeasure (hpos Λ) Λ, fun Λ A hA ↦ ?_,
    fun Λ η A B hA hB ↦ ?_, fun {Λ Λ'} h η A hA ↦ ?_⟩
  · simp only [hreal A]
    exact (hmeas Λ hA).ennreal_ofReal
  · have hB' := cylinderEvents_le_pi _ hB
    have hmem (τ : Λ → S) : extendSpin Λ η τ ∈ B ↔ η ∈ B :=
      (dependsOn_of_measurableSet_cylinderEvents hB fun x hx ↦
        extendSpin_of_notMem (by simpa using hx)).to_iff
    rw [hreal, measureReal_weightMeasure (hpos Λ) Λ η (hA.inter hB')]
    by_cases hη : η ∈ B
    · rw [Set.indicator_of_mem hη, hreal, measureReal_weightMeasure (hpos Λ) Λ η hA]
      simp only [Set.indicator_apply, Set.mem_inter_iff, hmem, hη, and_true]
    · simp only [Set.indicator_apply, Set.mem_inter_iff, hmem, hη, and_false, ite_false,
        Finset.sum_const_zero, zero_div, ENNReal.ofReal_zero]
  · have hprob (Λ : Finset V) := isProbabilityMeasure_weightMeasure (hpos Λ) Λ
    have hm' := (hmeas Λ hA).mono cylinderEvents_le_pi le_rfl
    have hint : Integrable (fun σ ↦ (weightMeasure (w Λ) Λ σ).real A) (weightMeasure (w Λ') Λ' η) :=
      .of_bound hm'.aestronglyMeasurable 1 (.of_forall fun σ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
    simp only [hreal A]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ measureReal_nonneg),
      integral_weightMeasure (hpos Λ') Λ' η hm', measureReal_weightMeasure (hpos Λ') Λ' η hA]
    congr 2
    -- Detailed balance between the old and the new configuration in `Λ`.
    set Z : (V → S) → ℝ := fun σ ↦ ∑ ρ : Λ → S, w Λ (extendSpin Λ σ ρ) with hZ
    have hZpos (σ : V → S) : 0 < Z σ := sum_weight_pos (hpos Λ) Λ σ
    have hZρ (σ : V → S) (ρ : Λ → S) : Z (extendSpin Λ σ ρ) = Z σ := by
      simp only [hZ, extendSpin_extendSpin]
    have h₁ := sum_extendSpin_swap h η fun σ σ' ↦ w Λ' σ * (A.indicator (w Λ) σ' / Z σ)
    have h₂ (σ : V → S) (ρ : Λ → S) : w Λ' (extendSpin Λ σ ρ) *
        (A.indicator (w Λ) σ / Z (extendSpin Λ σ ρ)) =
        A.indicator (w Λ') σ * (w Λ (extendSpin Λ σ ρ) / Z σ) := by
      rw [hZρ]
      by_cases hσ : σ ∈ A
      · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ, ← mul_div_assoc, ← mul_div_assoc,
          hw h]
      · simp [Set.indicator_of_notMem hσ]
    simp only [h₂, ← Finset.mul_sum, ← Finset.sum_div] at h₁
    have h₃ (σ : V → S) : (∑ ρ : Λ → S, w Λ (extendSpin Λ σ ρ)) / Z σ = 1 :=
      div_self (hZpos σ).ne'
    simp only [h₃, mul_one] at h₁
    simp only [measureReal_weightMeasure (hpos _) Λ _ hA]
    exact h₁

end Weights

end TruthMines.Core.Probability.StatMech
