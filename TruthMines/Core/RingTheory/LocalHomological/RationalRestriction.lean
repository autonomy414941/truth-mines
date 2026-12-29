module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open _root_.CategoryTheory ModuleCat

abbrev rationalRestriction (R : Type) [CommRing R] [Algebra ℚ R] : ModuleCat R ⥤ ModuleCat ℚ :=
  ModuleCat.restrictScalars (algebraMap ℚ R)

variable (R : Type) [CommRing R] [Algebra ℚ R]

instance restrictionTower (M : ModuleCat R) : IsScalarTower ℚ R ((rationalRestriction R).obj M) where
  smul_assoc q r m := by
    rw [Algebra.smul_def, ModuleCat.restrictScalars.smul_def]
    exact mul_smul _ _ _

/-- Restriction agrees with a previously given compatible rational
module structure. -/
def restrictionLinearEquiv (M : Type) [AddCommGroup M] [Module R M] [Module ℚ M]
    [IsScalarTower ℚ R M] : (rationalRestriction R).obj (ModuleCat.of R M) ≃ₗ[ℚ] M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' q x := by
    exact (ModuleCat.restrictScalars.smul_def' (algebraMap ℚ R) (M := ModuleCat.of R M) q x).trans
      (IsScalarTower.algebraMap_smul R (M:=M) q (show M from x))

end TruthMines.Core.RingTheory.LocalHomological
