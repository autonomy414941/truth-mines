module

public import TruthMines.Results.ZetaMultiplicity.FixedAction

/-!
# Primitive extensions from a finite group action

The base field is the field of invariants of the action. All fields are
regarded as subfields of the given number field. No normality of that
number field over the rationals is needed.
-/

@[expose] public noncomputable section

open IntermediateField NumberField

namespace TruthMines.ZetaMultiplicity

variable {M G : Type} [Field M] [NumberField M] [Group G]
  (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

theorem base_le (H : Subgroup G) : subfield ρ ⊤ ≤ subfield ρ H :=
  fixedField_le (Subgroup.map_mono le_top)

private theorem galois_above {E : IntermediateField ℚ M} (h : subfield ρ ⊤ ≤ E) :
    IsGalois E M := by
  let K := subfield ρ ⊤
  let := (inclusion h).toAlgebra
  have : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsGalois K M := by
    apply IsGalois.of_card_aut_eq_finrank
    rw [show Module.finrank K M = Nat.card ((⊤ : Subgroup G).map ρ) from
      finrank_fixedField_eq_card _]
    exact Nat.card_congr (subgroupEquivAlgEquiv _).symm.toEquiv
  exact IsGalois.tower_top_of_isGalois K E M

private theorem fixed_again {E : IntermediateField ℚ M} (h : subfield ρ ⊤ ≤ E) :
    subfield ρ (E.fixingSubgroup.comap ρ) = E := by
  have : IsGalois E M := galois_above ρ h
  have he : E.fixingSubgroup ≤ ρ.range := by
    have hh := fixingSubgroup_le h
    rwa [subfield, fixingSubgroup_fixedField, ← MonoidHom.range_eq_map] at hh
  rw [subfield, Subgroup.map_comap_eq, inf_eq_right.mpr he]
  symm
  apply IntermediateField.eq_of_le_of_finrank_eq' ((IntermediateField.le_iff_le _ _).mpr le_rfl)
  rw [finrank_fixedField_eq_card, Nat.card_congr E.fixingSubgroupEquiv.toEquiv]
  exact (IsGalois.card_aut_eq_finrank E M).symm

include hρ

private theorem subgroup_again (H : Subgroup G) :
    (subfield ρ H).fixingSubgroup.comap ρ = H := by
  rw [subfield, fixingSubgroup_fixedField, Subgroup.comap_map_eq_self_of_injective hρ]

/-- There are no fields strictly between the two displayed subfields. -/
theorem primitive_of_maximal {H : Subgroup G} (hH : IsCoatom H) :
    subfield ρ ⊤ ⋖ subfield ρ H := by
  have hi := subgroup_again ρ hρ
  constructor
  · apply lt_of_le_of_ne (base_le ρ H)
    intro he
    exact hH.1 (by rw [← hi H, ← he, hi])
  intro E h₁ h₂
  have hh : H < E.fixingSubgroup.comap ρ := by
    apply lt_of_le_of_ne
    · rw [← hi H]
      exact Subgroup.comap_mono (fixingSubgroup_le h₂.le)
    · intro he
      exact h₂.ne (by rw [he, fixed_again ρ h₁.le])
  exact h₁.ne (by rw [← hH.2 _ hh, fixed_again ρ h₁.le])

/-- An automorphism over the base sends some element outside the subfield. -/
theorem conjugate_outside {H : Subgroup G} (hn : ¬ H.Normal) :
    ∃ (g : G) (x : subfield ρ H), ρ g x ∉ subfield ρ H := by
  by_contra! h
  apply hn
  constructor
  intro n hn g
  rw [← subgroup_again ρ hρ H, Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have he := (mem_fixedField_iff (H.map ρ) _).mp (h g⁻¹ ⟨x, hx⟩) (ρ n)
    (Subgroup.mem_map_of_mem ρ hn)
  change ρ n (ρ g⁻¹ x) = ρ g⁻¹ x at he
  rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, he, ← AlgEquiv.mul_apply,
    ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

/-- Non-normal stabilizers give extensions which are not normal. -/
theorem not_normal_of_action {H : Subgroup G} (hn : ¬ H.Normal) :
    letI := (inclusion (base_le ρ H)).toAlgebra
    ¬ Normal (subfield ρ ⊤) (subfield ρ H) := by
  let := (inclusion (base_le ρ H)).toAlgebra
  intro h
  have : IsScalarTower (subfield ρ ⊤) (subfield ρ H) M :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨g, x, hx⟩ := conjugate_outside ρ hρ hn
  let σ : Gal(M/subfield ρ ⊤) := subgroupEquivAlgEquiv _ ⟨ρ g,
    Subgroup.mem_map_of_mem ρ (Subgroup.mem_top g)⟩
  let y := σ.restrictNormal (subfield ρ H) x
  have he : (y : M) = ρ g x := σ.restrictNormal_commutes (subfield ρ H) x
  apply hx
  rw [← he]
  exact y.property

end TruthMines.ZetaMultiplicity
