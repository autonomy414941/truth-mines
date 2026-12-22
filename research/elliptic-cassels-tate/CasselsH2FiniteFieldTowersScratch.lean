import CasselsH2NativeInflationExactScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

open CategoryTheory Rep groupCohomology IntermediateField
open CasselsH2NativeInflationKernelScratch CasselsH2NativeInflationExactScratch

set_option autoImplicit false
noncomputable section

namespace CasselsH2FiniteFieldTowersScratch

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Additive notation for the usual Galois action on field units. -/
local instance finiteUnitAction : DistribMulAction Gal(L/K) (Additive Lˣ) where
  smul s a := Additive.ofMul (s • a.toMul)
  one_smul a := congrArg Additive.ofMul (one_smul _ a.toMul)
  mul_smul s t a := congrArg Additive.ofMul (mul_smul s t a.toMul)
  smul_zero s := congrArg Additive.ofMul (smul_one s)
  smul_add s x y := congrArg Additive.ofMul (MulDistribMulAction.smul_mul s x.toMul y.toMul)

omit [FiniteDimensional K L] in
/-- The action instance above does not change Mathlib's actual field-unit representation. -/
theorem wholeRep_units_eq :
    wholeRep (G := Gal(L/K)) (A := Additive Lˣ) = Rep.ofAlgebraAutOnUnits K L := by
  change Rep.of (Representation.ofDistribMulAction ℤ Gal(L/K) (Additive Lˣ)) =
    Rep.of (Representation.ofMulDistribMulAction Gal(L/K) Lˣ)
  apply congrArg (fun r : Representation ℤ Gal(L/K) (Additive Lˣ) => Rep.of r)
  ext s a
  rfl

/-- Hilbert 90 applied to the actual fixed intermediate field, transported
through the native Galois correspondence, not assumed on a cochain type. -/
theorem hilbert90_of_fixedField (N : Subgroup Gal(L/K))
    (d : N → Additive Lˣ) (hd : IsCocycle₁ d) : IsCoboundary₁ d := by
  let F := IntermediateField.fixedField N
  let e := IntermediateField.subgroupEquivAlgEquiv N
  let u (s : Gal(L/F)) : Lˣ := (d (e.symm s)).toMul
  have he (s : Gal(L/F)) (b : Lˣ) : (e.symm s).val • b = s • b := by
    apply Units.ext
    change (e.symm s).val b.val = s b.val
    exact congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply N s) b.val
  have hu : IsMulCocycle₁ u := by
    intro s t
    have hd' := congrArg Additive.toMul (hd (e.symm s) (e.symm t))
    have hL : u (s*t) = (d (e.symm s * e.symm t)).toMul := by
      change (d (e.symm (s*t))).toMul = _
      rw [map_mul]
    have hR : (d (e.symm s * e.symm t)).toMul = ((e.symm s).val • u t) * u s := hd'
    exact hL.trans (hR.trans (congrArg (fun x => x * u s) (he s (u t))))
  obtain ⟨b,hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units u hu
  refine ⟨Additive.ofMul b,fun n => ?_⟩
  have hbn : e n • b / b = u (e n) := hb (e n)
  rw [← he (e n) b,e.symm_apply_apply] at hbn
  have hun : u (e n) = (d n).toMul := congrArg (fun m : N => (d m).toMul) (e.symm_apply_apply n)
  exact congrArg Additive.ofMul (hbn.trans hun)

/-- Native degree-two inflation and restriction for the finite Galois
field-unit action, with the necessary H¹ vanishing discharged. -/
theorem finite_field_units_H2_inflation_restriction
    (N : Subgroup Gal(L/K)) [N.Normal] :
    Function.Injective (nativeInflation (A := Additive Lˣ) N) ∧
      Function.Exact (nativeInflation (A := Additive Lˣ) N)
        (nativeRestriction (A := Additive Lˣ) N) :=
  native_H2_inflation_restriction N (hilbert90_of_fixedField N)

#print axioms wholeRep_units_eq
#print axioms hilbert90_of_fixedField
#print axioms finite_field_units_H2_inflation_restriction

end CasselsH2FiniteFieldTowersScratch
