module

public import TruthMines.Core.Probability.StatMech.Gibbs.Specification
public import TruthMines.Core.Probability.StatMech.Potts.OpenEdges

/-!
# The specification of the Potts model

The Potts measures `pottsMeasure G Λ β η` on a locally finite graph form a specification
(`isSpecification_pottsMeasure`). Consistency follows from the symmetry of the resampling in
`Λ ⊆ Λ'`: the old and the new configuration can be exchanged (`sum_extendSpin_swap`), and the part
of the weight for `Λ'` which does not belong to `Λ` is the same for both (`pottsWeight_mul_comm`).

The probability of a local event depends on finitely many coordinates of the boundary condition
(`dependsOn_pottsMeasure_real`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure

variable {V S : Type*} {G : SimpleGraph V} {Λ Λ' : Finset V} {β : ℝ} {η σ : V → S}

/-! ## Changing a configuration in a finite set -/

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

/-! ## The weight -/

section Weight

variable [G.LocallyFinite]

theorem edgesMeeting_mono (h : Λ ⊆ Λ') : edgesMeeting G Λ ⊆ edgesMeeting G Λ' := fun e he ↦ by
  obtain ⟨h₁, y, hy, hye⟩ := mem_edgesMeeting.1 he
  exact mem_edgesMeeting.2 ⟨h₁, y, h hy, hye⟩

open Classical in
theorem dependsOn_pottsWeight (Λ : Finset V) (β : ℝ) :
    DependsOn (pottsWeight (S := S) G Λ β) (endpoints (edgesMeeting G Λ)) := fun σ σ' h ↦ by
  have : (edgesMeeting G Λ).filter (fun e ↦ (e.map σ).IsDiag) =
      (edgesMeeting G Λ).filter fun e ↦ (e.map σ').IsDiag :=
    Finset.filter_congr fun e he ↦ isDiag_map_congr fun x hx ↦ h x ⟨e, he, hx⟩
  rw [pottsWeight, pottsWeight, this]

/-- The part of the weight for `Λ'` which does not belong to `Λ ⊆ Λ'` does not change if the
configuration is changed in `Λ`. -/
theorem pottsWeight_mul_comm (h : Λ ⊆ Λ') (β : ℝ) (σ : V → S) (ρ : Λ → S) :
    pottsWeight G Λ' β (extendSpin Λ σ ρ) * pottsWeight G Λ β σ =
      pottsWeight G Λ' β σ * pottsWeight G Λ β (extendSpin Λ σ ρ) := by
  classical
  have key (σ' : V → S) : pottsWeight G Λ' β σ' = pottsWeight G Λ β σ' *
      Real.exp (β * ((edgesMeeting G Λ' \ edgesMeeting G Λ).filter
        fun e ↦ (e.map σ').IsDiag).card) := by
    rw [pottsWeight, pottsWeight, ← Real.exp_add, ← mul_add, ← Nat.cast_add,
      ← Finset.card_union_of_disjoint]
    · rw [← Finset.filter_union, Finset.union_sdiff_of_subset (edgesMeeting_mono h)]
    · exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
  have hc : (edgesMeeting G Λ' \ edgesMeeting G Λ).filter
      (fun e ↦ (e.map (extendSpin Λ σ ρ)).IsDiag) =
      (edgesMeeting G Λ' \ edgesMeeting G Λ).filter fun e ↦ (e.map σ).IsDiag := by
    refine Finset.filter_congr fun e he ↦
      isDiag_map_congr fun x hx ↦ extendSpin_of_notMem fun hΛ ↦ ?_
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.1 he
    exact h₂ (mem_edgesMeeting.2 ⟨(mem_edgesMeeting.1 h₁).1, x, hΛ, hx⟩)
  rw [key, key σ, hc]
  ring

end Weight

/-! ## The Potts measures as a specification -/

section Potts

variable [G.LocallyFinite] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
open Classical in
theorem sum_pottsWeight_pos (Λ : Finset V) (β : ℝ) (η : V → S) :
    0 < ∑ τ : Λ → S, pottsWeight G Λ β (extendSpin Λ η τ) :=
  Finset.sum_pos (fun _ _ ↦ pottsWeight_pos _ _ _) ⟨Λ.restrict η, Finset.mem_univ _⟩

omit [G.LocallyFinite] [Fintype S] [MeasurableSingletonClass S] in
theorem measurable_extendSpin (Λ : Finset V) (τ : Λ → S) :
    Measurable[cylinderEvents (Λ : Set V)ᶜ] fun η : V → S ↦ extendSpin Λ η τ := by
  rw [@measurable_pi_iff]
  intro x
  by_cases hx : x ∈ Λ
  · simp only [extendSpin_of_mem hx, measurable_const]
  · simp only [extendSpin_of_notMem hx]
    exact measurable_cylinderEvent_apply (by simpa using hx)

theorem measurable_pottsWeight (Λ : Finset V) (β : ℝ) :
    Measurable (pottsWeight (S := S) G Λ β) := by
  classical
  have h : pottsWeight (S := S) G Λ β = fun σ ↦ Real.exp (β *
      ∑ e ∈ edgesMeeting G Λ, if (e.map σ).IsDiag then (1 : ℝ) else 0) := by
    funext σ
    rw [pottsWeight, Finset.sum_boole]
  rw [h]
  refine (Measurable.const_mul (Finset.measurable_sum _ fun e _ ↦
    Measurable.ite ?_ measurable_const measurable_const) β).exp
  induction e with | _ x y
  simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
  exact measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply y)

omit [MeasurableSingletonClass S] in
open Classical in
/-- The mean of a function under the Potts measure. -/
theorem integral_pottsMeasure (Λ : Finset V) (β : ℝ) (η : V → S) {f : (V → S) → ℝ}
    (hf : Measurable f) : ∫ σ, f σ ∂pottsMeasure G Λ β η =
      (∑ τ : Λ → S, pottsWeight G Λ β (extendSpin Λ η τ) * f (extendSpin Λ η τ)) /
        ∑ τ : Λ → S, pottsWeight G Λ β (extendSpin Λ η τ) := by
  have hZ := sum_pottsWeight_pos (G := G) Λ β η
  have hi (τ : Λ → S) : Integrable f (dirac (extendSpin Λ η τ)) :=
    integrable_dirac' hf.stronglyMeasurable (by simp)
  rw [pottsMeasure, integral_finsetSum_measure fun τ _ ↦
    (hi τ).smul_measure ENNReal.ofReal_ne_top, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (div_nonneg (pottsWeight_pos _ _ _).le hZ.le), smul_eq_mul]
  ring

omit [MeasurableSingletonClass S] in
theorem isProbabilityMeasure_pottsMeasure (Λ : Finset V) (β : ℝ) (η : V → S) :
    IsProbabilityMeasure (pottsMeasure G Λ β η) := by
  classical
  have h := measureReal_pottsMeasure (G := G) Λ β η MeasurableSet.univ
  simp only [Set.indicator_univ] at h
  rw [div_self (sum_pottsWeight_pos Λ β η).ne'] at h
  exact ⟨by rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h⟩

omit [G.LocallyFinite] [Fintype S] [MeasurableSingletonClass S] in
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

open Classical in
/-- **The Potts measures in finite volume form a specification.** -/
theorem isSpecification_pottsMeasure (β : ℝ) :
    IsSpecification fun (Λ : Finset V) (η : V → S) ↦ pottsMeasure G Λ β η := by
  have hreal {Λ : Finset V} {η : V → S} (A : Set (V → S)) : pottsMeasure G Λ β η A =
      ENNReal.ofReal ((pottsMeasure G Λ β η).real A) := by
    have := isProbabilityMeasure_pottsMeasure (G := G) Λ β η
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hmeas (Λ : Finset V) {A : Set (V → S)} (hA : MeasurableSet A) :
      Measurable[cylinderEvents (Λ : Set V)ᶜ] fun η ↦ (pottsMeasure G Λ β η).real A := by
    simp only [measureReal_pottsMeasure Λ β _ hA]
    refine Measurable.div (Finset.measurable_sum _ fun τ _ ↦ ?_)
      (Finset.measurable_sum _ fun τ _ ↦ ?_)
    · exact ((measurable_pottsWeight Λ β).indicator hA).comp (measurable_extendSpin Λ τ)
    · exact (measurable_pottsWeight Λ β).comp (measurable_extendSpin Λ τ)
  refine ⟨isProbabilityMeasure_pottsMeasure (β := β), fun Λ A hA ↦ ?_, fun Λ η A B hA hB ↦ ?_,
    fun {Λ Λ'} h η A hA ↦ ?_⟩
  · simp only [hreal A]
    exact (hmeas Λ hA).ennreal_ofReal
  · have hB' := cylinderEvents_le_pi _ hB
    have hmem (τ : Λ → S) : extendSpin Λ η τ ∈ B ↔ η ∈ B :=
      (dependsOn_of_measurableSet_cylinderEvents hB fun x hx ↦
        extendSpin_of_notMem (by simpa using hx)).to_iff
    rw [hreal, measureReal_pottsMeasure Λ β η (hA.inter hB')]
    by_cases hη : η ∈ B
    · rw [Set.indicator_of_mem hη, hreal, measureReal_pottsMeasure Λ β η hA]
      simp only [Set.indicator_apply, Set.mem_inter_iff, hmem, hη, and_true]
    · simp only [Set.indicator_apply, Set.mem_inter_iff, hmem, hη, and_false, ite_false,
        Finset.sum_const_zero, zero_div, ENNReal.ofReal_zero]
  · have hprob := isProbabilityMeasure_pottsMeasure (G := G) (S := S) (β := β)
    have hm := (hmeas Λ hA).mono cylinderEvents_le_pi le_rfl
    have hint : Integrable (fun σ ↦ (pottsMeasure G Λ β σ).real A) (pottsMeasure G Λ' β η) :=
      .of_bound hm.aestronglyMeasurable 1 (.of_forall fun σ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
    simp only [hreal A]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ measureReal_nonneg),
      integral_pottsMeasure Λ' β η hm, measureReal_pottsMeasure Λ' β η hA]
    congr 2
    -- Detailed balance between the old and the new configuration in `Λ`.
    set Z : (V → S) → ℝ := fun σ ↦ ∑ ρ : Λ → S, pottsWeight G Λ β (extendSpin Λ σ ρ) with hZ
    have hZpos (σ : V → S) : 0 < Z σ := sum_pottsWeight_pos Λ β σ
    have hZρ (σ : V → S) (ρ : Λ → S) : Z (extendSpin Λ σ ρ) = Z σ := by
      simp only [hZ, extendSpin_extendSpin]
    have h₁ := sum_extendSpin_swap h η fun σ σ' ↦
      pottsWeight G Λ' β σ * (A.indicator (pottsWeight G Λ β) σ' / Z σ)
    have h₂ (σ : V → S) (ρ : Λ → S) : pottsWeight G Λ' β (extendSpin Λ σ ρ) *
        (A.indicator (pottsWeight G Λ β) σ / Z (extendSpin Λ σ ρ)) =
        A.indicator (pottsWeight G Λ' β) σ * (pottsWeight G Λ β (extendSpin Λ σ ρ) / Z σ) := by
      rw [hZρ]
      by_cases hσ : σ ∈ A
      · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ, ← mul_div_assoc, ← mul_div_assoc,
          pottsWeight_mul_comm h]
      · simp [Set.indicator_of_notMem hσ]
    simp only [h₂, ← Finset.mul_sum, ← Finset.sum_div] at h₁
    have h₃ (σ : V → S) : (∑ ρ : Λ → S, pottsWeight G Λ β (extendSpin Λ σ ρ)) / Z σ = 1 :=
      div_self (hZpos σ).ne'
    simp only [h₃, mul_one] at h₁
    simp only [measureReal_pottsMeasure Λ β _ hA]
    exact h₁

omit [MeasurableSingletonClass S] in
/-- The probability of a local event under the Potts measure depends on finitely many coordinates
of the boundary condition. -/
theorem dependsOn_pottsMeasure_real [DecidableEq V] (Λ F : Finset V) (β : ℝ) {A : Set (V → S)}
    (hAm : MeasurableSet A) (hA : DependsOn (· ∈ A) (F : Set V)) :
    DependsOn (fun η ↦ (pottsMeasure G Λ β η).real A)
      (F ∪ (endpoints_finite (edgesMeeting G Λ)).toFinset : Finset V) := fun η η' h ↦ by
  classical
  have hσ (τ : Λ → S) : ∀ x ∈ (F : Set V) ∪ endpoints (edgesMeeting G Λ),
      extendSpin Λ η τ x = extendSpin Λ η' τ x := fun x hx ↦ by
    by_cases hxΛ : x ∈ Λ
    · rw [extendSpin_of_mem hxΛ, extendSpin_of_mem hxΛ]
    · rw [extendSpin_of_notMem hxΛ, extendSpin_of_notMem hxΛ]
      exact h x (by simpa using hx)
  have hw (τ : Λ → S) : pottsWeight G Λ β (extendSpin Λ η τ) =
      pottsWeight G Λ β (extendSpin Λ η' τ) :=
    dependsOn_pottsWeight Λ β fun x hx ↦ hσ τ x (.inr hx)
  have hi (τ : Λ → S) : extendSpin Λ η τ ∈ A ↔ extendSpin Λ η' τ ∈ A :=
    (hA fun x hx ↦ hσ τ x (.inl hx)).to_iff
  simp only [measureReal_pottsMeasure Λ β _ hAm, Set.indicator_apply, hw, hi]

end Potts

end TruthMines.Core.Probability.StatMech
