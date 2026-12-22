import CasselsH2FiniteFieldTowersScratch

open CategoryTheory Rep groupCohomology IntermediateField
open CasselsH2MixedGaugeScratch CasselsH2NativeInflationKernelScratch
open CasselsH2FiniteFieldTowersScratch

set_option autoImplicit false
noncomputable section

namespace CasselsH2FiniteFixedUnitsScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable (N : Subgroup Gal(L/K))

abbrev FixedField := IntermediateField.fixedField N

/-- The ordinary inclusion of units of the fixed field, in additive notation,
with range restricted to the actual fixed unit module. -/
def fixedFieldUnitsMap : Additive (FixedField N)ˣ →+ fixedA (A := Additive Lˣ) N where
  toFun a := ⟨Additive.ofMul (Units.map (algebraMap (FixedField N) L).toMonoidHom a.toMul),by
    intro n
    apply congrArg Additive.ofMul
    apply Units.ext
    change n.val a.toMul.val.val = a.toMul.val.val
    exact (IntermediateField.mem_fixedField_iff N _).1 a.toMul.val.prop n.val n.prop⟩
  map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one _))
  map_add' x y := Subtype.ext (congrArg Additive.ofMul
    ((Units.map (algebraMap (FixedField N) L).toMonoidHom).map_mul x.toMul y.toMul))

theorem fixedFieldUnitsMap_bijective : Function.Bijective (fixedFieldUnitsMap N) := by
  constructor
  · intro a b hab
    have hh : (Units.map (algebraMap (FixedField N) L).toMonoidHom a.toMul) =
        Units.map (algebraMap (FixedField N) L).toMonoidHom b.toMul :=
      congrArg (fun z : fixedA (A := Additive Lˣ) N => z.val.toMul) hab
    exact congrArg Additive.ofMul (Units.map_injective (algebraMap (FixedField N) L).injective hh)
  · intro a
    have ha : a.val.toMul.val ∈ FixedField N :=
      (IntermediateField.mem_fixedField_iff N _).2 fun n hn =>
        congrArg (fun z : Additive Lˣ => z.toMul.val) (a.prop ⟨n,hn⟩)
    let x : FixedField N := ⟨a.val.toMul.val,ha⟩
    have hx : x ≠ 0 := fun h => a.val.toMul.ne_zero (congrArg (fun r : FixedField N => r.val) h)
    refine ⟨Additive.ofMul (Units.mk0 x hx),Subtype.ext ?_⟩
    apply congrArg Additive.ofMul
    apply Units.ext
    rfl

abbrev fixedFieldUnitsEquiv : Additive (FixedField N)ˣ ≃+ fixedA (A := Additive Lˣ) N :=
  AddEquiv.ofBijective (fixedFieldUnitsMap N) (fixedFieldUnitsMap_bijective N)

section Equivariance

variable [FiniteDimensional K L] [IsGalois K L] [N.Normal]

abbrev fixedFieldGaloisEquiv : Gal(L/K) ⧸ N ≃* Gal(FixedField N/K) :=
  IsGalois.normalAutEquivQuotient N

theorem fixedFieldUnits_equivariant (q : Gal(L/K) ⧸ N) (b : Additive (FixedField N)ˣ) :
    fixedFieldUnitsEquiv N ((Rep.ofAlgebraAutOnUnits K (FixedField N)).ρ (fixedFieldGaloisEquiv N q) b) =
      (quotientFixedRep (A := Additive Lˣ) N).ρ q (fixedFieldUnitsEquiv N b) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
  apply Subtype.ext
  apply congrArg Additive.ofMul
  apply Units.ext
  change ((fixedFieldGaloisEquiv N (quotientMap N g)) b.toMul.val).val = g b.toMul.val.val
  have he := IsGalois.normalAutEquivQuotient_apply N g
  change fixedFieldGaloisEquiv N (quotientMap N g) = _ at he
  rw [he]
  exact AlgEquiv.restrictNormalHom_apply (FixedField N) g b.toMul.val

/-- The coefficient module on the quotient is precisely the actual
fixed-field field-unit module, under Galois correspondence. -/
def fixedFieldNativeH2Iso :
    H2 (Rep.ofAlgebraAutOnUnits K (FixedField N)) ≅
      H2 (quotientFixedRep (A := Additive Lˣ) N) :=
  groupCohomology.mapIso (fixedFieldGaloisEquiv N).symm (fixedFieldUnitsEquiv N).toIntLinearEquiv
    (by
      intro s
      apply LinearMap.ext
      intro a
      have h := fixedFieldUnits_equivariant N ((fixedFieldGaloisEquiv N).symm s) a
      rw [MulEquiv.apply_symm_apply] at h
      exact h) 2

#print axioms fixedFieldUnitsEquiv
#print axioms fixedFieldNativeH2Iso

end Equivariance

end CasselsH2FiniteFixedUnitsScratch
