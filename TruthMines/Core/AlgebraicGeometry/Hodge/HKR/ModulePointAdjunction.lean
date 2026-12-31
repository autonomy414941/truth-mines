module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ModulePointSections

/-!
# Stalk--skyscraper comparison for modules over a varying ring

Use the existing module structure on the ordinary stalk, not a newly
presented colimit module. Linear maps out of it are exactly maps of
module presheaves into the point module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{u}} (R : X.Presheaf CommRingCat.{u}) (x : X)
  (M : PresheafOfModulesOfCommRing.{u} R) (N : ModuleCat.{u} (R.stalk x))

/-- The native module structure on the additive stalk of M. -/
abbrev ringModuleFiber : ModuleCat.{u} (R.stalk x) :=
  ModuleCat.of _ (↑(stalk (C := Ab.{u}) (X := X) M.presheaf x) : Type u)

/-- A linear map on a stalk determines a sheaf-compatible map into
the point module by taking actual germs. -/
def fromFiberLinear (v : ringModuleFiber R x M ⟶ N) : M ⟶ modulePointPresheaf R x N where
  app U := { hom' :=
    { toFun := fun m h => v (germ (X := X) M.presheaf U.unop x h.down m)
      map_add' := fun m n => by
        funext h
        change v (germ (X := X) M.presheaf U.unop x h.down (m + n)) =
          v (germ (X := X) M.presheaf U.unop x h.down m) + v (germ (X := X) M.presheaf U.unop x h.down n)
        simp
      map_smul' := fun a m => by
        funext h
        change v (germ (X := X) M.presheaf U.unop x h.down (a • m)) =
          R.germ U.unop x h.down a • v (germ (X := X) M.presheaf U.unop x h.down m)
        rw [M.germ_smul, v.hom.map_smul] } }
  naturality {U V} i := by
    ext m
    funext h
    exact congrArg v (germ_res_apply (X := X) M.presheaf i.unop x h.down m)

private def pointDescCocone (v : M ⟶ modulePointPresheaf R x N) :
    Cocone ((OpenNhds.inclusion x).op ⋙ M.presheaf) where
  pt := (forget₂ (ModuleCat (R.stalk x)) Ab).obj N
  ι :=
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun m => v.app (op W.unop.1) m ⟨W.unop.2⟩
          map_zero' := by change (v.app _ 0) _ = 0; rw [map_zero]; rfl
          map_add' := fun a b => by rw [map_add]; rfl }
      naturality := fun {U V} i => by
        ext m
        exact congrFun (PresheafOfModules.naturality_apply v ((OpenNhds.inclusion x).op.map i) m)
          ⟨V.unop.2⟩ }

private def pointDescAdd (v : M ⟶ modulePointPresheaf R x N) :
    stalk (X := X) M.presheaf x ⟶ (forget₂ (ModuleCat (R.stalk x)) Ab).obj N :=
  colimit.desc _ (pointDescCocone R x M N v)

private lemma pointDesc_germ (v : M ⟶ modulePointPresheaf R x N) (U : Opens X)
    (hu : x ∈ U) (m : M.obj (op U)) :
    pointDescAdd R x M N v (germ (X := X) M.presheaf U x hu m) = v.app (op U) m ⟨hu⟩ := by
  have h := colimit.ι_desc (pointDescCocone R x M N v) (op (⟨U, hu⟩ : OpenNhds x))
  exact ConcreteCategory.congr_hom h m

/-- A module-presheaf map to the point module factors canonically
through a stalk-linear map, including multiplication by an arbitrary
stalk scalar, not just a global scalar. -/
@[no_expose] def toFiberLinear (v : M ⟶ modulePointPresheaf R x N) : ringModuleFiber R x M ⟶ N where
  hom' :=
    { toFun := pointDescAdd R x M N v
      map_add' := (pointDescAdd R x M N v).hom.map_add
      map_smul' := fun a m => by
        obtain ⟨U, hu, au, rfl⟩ := exists_germ_eq (X := X) R a
        obtain ⟨V, i, hv, z, rfl⟩ := exists_le_germ_eq (X := X) M.presheaf m hu
        rw [← R.germ_res_apply (homOfLE i) x hv au, ← M.germ_smul, pointDesc_germ,
          pointDesc_germ]
        exact congrFun ((v.app (op V)).hom.map_smul (R.map (homOfLE i).op au) z) ⟨hv⟩ }

theorem toFiberLinear_germ (v : M ⟶ modulePointPresheaf R x N)
    (U : Opens X) (hu : x ∈ U) (m : M.obj (op U)) :
    toFiberLinear R x M N v (germ (X := X) M.presheaf U x hu m) = v.app (op U) m ⟨hu⟩ :=
  pointDesc_germ R x M N v U hu m

/-- Linear maps out of the genuine stalk classify all maps to a
skyscraper module, with arbitrary source coefficients. -/
def moduleFiberPointHomEquiv :
    (ringModuleFiber R x M ⟶ N) ≃ (M ⟶ modulePointPresheaf R x N) where
  toFun := fromFiberLinear R x M N
  invFun := toFiberLinear R x M N
  left_inv v := by
    ext m
    obtain ⟨U, hu, a, rfl⟩ := exists_germ_eq (X := X) M.presheaf m
    exact pointDesc_germ R x M N _ U hu a
  right_inv v := by
    apply PresheafOfModules.hom_ext
    intro U
    ext m
    funext h
    exact pointDesc_germ R x M N v U.unop h.down m

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
