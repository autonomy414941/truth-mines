module

public import TruthMines.Core.Probability.StatMech.Gibbs.Specification
public import TruthMines.Core.Probability.StatMech.Potts.OpenEdges

/-!
# The specification of the Potts model

The Potts measures `pottsMeasure G Λ β η` on a locally finite graph form a specification
(`isSpecification_pottsMeasure`). This is a case of `isSpecification_weightMeasure`, because the
part of the weight for `Λ' ⊇ Λ` which does not belong to `Λ` does not change if the configuration is
changed in `Λ` (`pottsWeight_mul_comm`).

The probability of a local event depends on finitely many coordinates of the boundary condition
(`dependsOn_pottsMeasure_real`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure

variable {V S : Type*} {G : SimpleGraph V} {Λ Λ' : Finset V} {β : ℝ} {η σ : V → S}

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
  sum_weight_pos (pottsWeight_pos Λ β) Λ η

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
        ∑ τ : Λ → S, pottsWeight G Λ β (extendSpin Λ η τ) :=
  integral_weightMeasure (pottsWeight_pos Λ β) Λ η hf

omit [MeasurableSingletonClass S] in
theorem isProbabilityMeasure_pottsMeasure (Λ : Finset V) (β : ℝ) (η : V → S) :
    IsProbabilityMeasure (pottsMeasure G Λ β η) :=
  isProbabilityMeasure_weightMeasure (pottsWeight_pos Λ β) Λ η

/-- **The Potts measures in finite volume form a specification.** -/
theorem isSpecification_pottsMeasure (β : ℝ) :
    IsSpecification fun (Λ : Finset V) (η : V → S) ↦ pottsMeasure G Λ β η :=
  isSpecification_weightMeasure (fun Λ ↦ pottsWeight_pos Λ β) (measurable_pottsWeight · β)
    fun h ↦ pottsWeight_mul_comm h β

omit [MeasurableSingletonClass S] in
/-- The probability of a local event under the Potts measure depends on finitely many coordinates
of the boundary condition. -/
theorem dependsOn_pottsMeasure_real [DecidableEq V] (Λ F : Finset V) (β : ℝ) {A : Set (V → S)}
    (hAm : MeasurableSet A) (hA : DependsOn (· ∈ A) (F : Set V)) :
    DependsOn (fun η ↦ (pottsMeasure G Λ β η).real A)
      (F ∪ (endpoints_finite (edgesMeeting G Λ)).toFinset : Finset V) :=
  dependsOn_weightMeasure_real (pottsWeight_pos Λ β) Λ F
    (by simpa using dependsOn_pottsWeight Λ β) hAm hA

end Potts

end TruthMines.Core.Probability.StatMech
