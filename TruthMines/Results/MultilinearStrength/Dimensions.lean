module

public import TruthMines.Results.MultilinearStrength.Skew

/-! Dimension costs for coordinate constraints, projections and block maps. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K A B I : Type} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B] [Fintype I]

theorem prod_dim (X : Submodule K A) (Y : Submodule K B) :
    finrank K (X.prod Y) = finrank K X + finrank K Y := by
  let e : (X.prod Y) ≃ₗ[K] (X × Y) := {
    toFun := fun v => (⟨v.val.1,v.property.1⟩,⟨v.val.2,v.property.2⟩)
    invFun := fun v => ⟨(v.1,v.2),v.1.property,v.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,finrank_prod]

omit [FiniteDimensional K B] in
theorem map_dim (f : A →ₗ[K] B) (X : Submodule K A) :
    finrank K X ≤ finrank K (X.map f) + finrank K (ker f) := by
  let g := f.comp X.subtype
  have he : range g = X.map f := by rw [show g = _ from rfl,range_comp,Submodule.range_subtype]
  have h : (ker g).map X.subtype ≤ ker f := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have hd := Submodule.finrank_mono h
  rw [← (Submodule.equivMapOfInjective X.subtype X.subtype_injective (ker g)).finrank_eq] at hd
  rw [← finrank_range_add_finrank_ker g,he]
  exact Nat.add_le_add_left hd _

theorem eqns (X : Submodule K A) (f : I → A →ₗ[K] K) :
    ∃ Y : Submodule K A, Y ≤ X ∧ (∀ y ∈ Y, ∀ i, f i y = 0) ∧
      finrank K X ≤ finrank K Y + Fintype.card I := by
  let g := (LinearMap.pi f).comp X.subtype
  refine ⟨(ker g).map X.subtype,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩ i
    exact congrFun (mem_ker.mp hx) i
  rw [← (Submodule.equivMapOfInjective X.subtype X.subtype_injective (ker g)).finrank_eq]
  have h := (range g).finrank_le
  rw [finrank_pi] at h
  have := finrank_range_add_finrank_ker g
  omega

theorem block_dim (K : Type) [Field K] : finrank K (V K) = 8 := by
  simp [V]

theorem space_dim (K I : Type) [Field K] [Fintype I] :
    finrank K (I → V K) = 8 * Fintype.card I := by
  simp [Module.finrank_pi_fintype,mul_comm]

end
end TruthMines.Results.MultilinearStrength
