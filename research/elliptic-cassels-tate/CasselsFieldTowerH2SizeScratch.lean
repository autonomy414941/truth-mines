import CasselsH2FiniteFixedUnitsScratch
import CasselsExactFiniteSizeScratch
import CasselsRelativeLocalCharacterScratch

open CategoryTheory Rep groupCohomology IntermediateField
open CasselsH2NativeInflationKernelScratch CasselsH2FiniteFieldTowersScratch
open CasselsH2FiniteFixedUnitsScratch CasselsExactFiniteSizeScratch CasselsRelativeLocalCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFieldTowerH2SizeScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The subgroup restriction target is the native cohomology over
the actual fixed intermediate field. -/
def subgroupFixedNativeH2Iso (N : Subgroup Gal(L/K)) :
    H2 (subgroupRep (A := Additive Lˣ) N) ≅ H2 (Rep.ofAlgebraAutOnUnits (FixedField N) L) :=
  groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv N)
    (LinearEquiv.refl ℤ (Additive Lˣ)) (by
      intro s
      apply LinearMap.ext
      intro x
      apply congrArg Additive.ofMul
      apply Units.ext
      change s.val x.toMul.val = (IntermediateField.subgroupEquivAlgEquiv N s) x.toMul.val
      exact (congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_apply N s) x.toMul.val).symm) 2

variable [IsGalois K L]

/-- The size estimate in finite field towers follows from actual
degree-two inflation–restriction with Hilbert 90. -/
theorem relative_H2_size_of_fixedField (N : Subgroup Gal(L/K)) [N.Normal]
    (h₁ : Finite (relativeH2 K (FixedField N)) ∧
      Nat.card (relativeH2 K (FixedField N)) ≤ Module.finrank K (FixedField N))
    (h₂ : Finite (relativeH2 (FixedField N) L) ∧
      Nat.card (relativeH2 (FixedField N) L) ≤ Module.finrank (FixedField N) L) :
    Finite (relativeH2 K L) ∧ Nat.card (relativeH2 K L) ≤ Module.finrank K L := by
  let e₁ := (fixedFieldNativeH2Iso N).toLinearEquiv.toEquiv
  let e₂ := (subgroupFixedNativeH2Iso N).toLinearEquiv.toEquiv
  let : Finite (relativeH2 K (FixedField N)) := h₁.1
  let : Finite (relativeH2 (FixedField N) L) := h₂.1
  let : Finite (H2 (quotientFixedRep (A := Additive Lˣ) N)) := Finite.of_equiv _ e₁
  let : Finite (H2 (subgroupRep (A := Additive Lˣ) N)) := Finite.of_equiv _ e₂.symm
  let f := (nativeInflation (A := Additive Lˣ) N).hom.toAddMonoidHom
  let g := (nativeRestriction (A := Additive Lˣ) N).hom.toAddMonoidHom
  have hExact : Function.Exact f g := (finite_field_units_H2_inflation_restriction N).2
  have hs := finite_card_le_of_exact f g hExact
  change Finite (H2 (Rep.ofAlgebraAutOnUnits K L)) ∧
    Nat.card (H2 (Rep.ofAlgebraAutOnUnits K L)) ≤ _
  rw [← wholeRep_units_eq (K := K) (L := L)]
  refine ⟨hs.1,hs.2.trans ?_⟩
  calc
    _ = Nat.card (relativeH2 K (FixedField N)) * Nat.card (relativeH2 (FixedField N) L) :=
      congrArg₂ (· * ·) (Nat.card_congr e₁).symm (Nat.card_congr e₂)
    _ ≤ Module.finrank K (FixedField N) * Module.finrank (FixedField N) L :=
      Nat.mul_le_mul h₁.2 h₂.2
    _ = _ := Module.finrank_mul_finrank K (FixedField N) L

#print axioms subgroupFixedNativeH2Iso
#print axioms relative_H2_size_of_fixedField

end CasselsFieldTowerH2SizeScratch
