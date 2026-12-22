import CasselsWeierstrassFunctionFieldMapScratch
import Mathlib.FieldTheory.Galois.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassFieldActionScratch

open WeierstrassCurve Affine
open CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassGenericPointScratch

variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : WeierstrassCurve.Affine K)
local notation "L" => Affine.FunctionField (W.baseChange F)

/-- Actual Galois coefficient action on the native function field;
no independent model for rational functions is introduced. -/
def coefficientAction : MulSemiringAction Gal(F/K) L where
  smul g y := functionFieldMap W g.toAlgHom y
  one_smul y := by
    change functionFieldMap W (AlgHom.id K F) y = y
    rw [functionFieldMap_id]
    rfl
  mul_smul g h y := by
    change functionFieldMap W (g.toAlgHom.comp h.toAlgHom) y =
      functionFieldMap W g.toAlgHom (functionFieldMap W h.toAlgHom y)
    rw [functionFieldMap_comp]
    rfl
  smul_zero g := (functionFieldMap W g.toAlgHom).map_zero
  smul_add g x y := (functionFieldMap W g.toAlgHom).map_add x y
  smul_one g := (functionFieldMap W g.toAlgHom).map_one
  smul_mul g x y := (functionFieldMap W g.toAlgHom).map_mul x y

theorem coefficientAction_algebraMap (g : Gal(F/K)) (a : F) :
    (coefficientAction W).smul g (algebraMap F L a) = algebraMap F L (g a) :=
  functionFieldMap_coefficient W g.toAlgHom a

theorem coefficientAction_genericX (g : Gal(F/K)) :
    (coefficientAction W).smul g (genericX (W.baseChange F)) = genericX (W.baseChange F) :=
  functionFieldMap_X W g.toAlgHom

theorem coefficientAction_genericY (g : Gal(F/K)) :
    (coefficientAction W).smul g (genericY (W.baseChange F)) = genericY (W.baseChange F) :=
  functionFieldMap_Y W g.toAlgHom

#print axioms coefficientAction
#print axioms coefficientAction_algebraMap

end CasselsWeierstrassFieldActionScratch
