module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ModulePointAdjunction

/-! # The stalk--point-module adjunction for arbitrary sheaves of modules

The left adjoint is the actual stalk of the underlying abelian sheaf,
including on morphisms. This identification detects exactness without
assuming quasi-coherence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u}) (x : X)
abbrev ringModules :=
  SheafOfModules.{u} ((sheafCompose (Opens.grothendieckTopology X) (forget₂ _ RingCat)).obj R)


/-- The point-sheaf right adjoint on module morphisms is pointwise evaluation. -/
def modulePointFunctor : ModuleCat.{u} (stalk (X := X) (C := CommRingCat.{u}) R.obj x) ⥤ ringModules R where
  obj := modulePointSheaf x R
  map {M N} f := { val :=
    { app U := { hom' :=
        { toFun := fun t h => f (t h)
          map_add' := fun t z => by funext h; exact f.hom.map_add (t h) (z h)
          map_smul' := fun a t => by
            funext h
            exact f.hom.map_smul (germ (X := X) (C := CommRingCat.{u}) R.obj U.unop x h.down a) (t h) } }
      naturality := fun _ => by ext; rfl } }
  map_id := fun _ => by rfl
  map_comp := fun _ _ => by rfl

/-- Maps into the point sheaf classify linear maps out of the stalk
for every module sheaf, including non-quasi-coherent modules. -/
def sheafFiberPointEquiv (M : ringModules R) (N : ModuleCat.{u} (stalk (X := X) (C := CommRingCat.{u}) R.obj x)) :
    (ringModuleFiber R.obj x M.val ⟶ N) ≃ (M ⟶ (modulePointFunctor R x).obj N) :=
  (moduleFiberPointHomEquiv _ _ M.val N).trans ((SheafOfModules.fullyFaithfulForget _).homEquiv (X := M) (Y := (modulePointFunctor R x).obj N)).symm

theorem sheafFiberPointEquiv_natural (M : ringModules R) (N N' : ModuleCat.{u} (stalk (X := X) (C := CommRingCat.{u}) R.obj x))
    (g : N ⟶ N') (h : ringModuleFiber R.obj x M.val ⟶ N) :
    sheafFiberPointEquiv R x M N' (h ≫ g) =
      sheafFiberPointEquiv R x M N h ≫ (modulePointFunctor R x).map g := rfl

/-- The stalk of an actual sheaf of modules as a module over the actual stalk ring. -/
def moduleFiberFunctor : ringModules R ⥤ ModuleCat.{u} (stalk (X := X) (C := CommRingCat.{u}) R.obj x) :=
  Adjunction.leftAdjointOfEquiv (sheafFiberPointEquiv R x) (sheafFiberPointEquiv_natural R x)

/-- The actual point-module adjunction; no coherence or local freeness is required. -/
def moduleFiberPointAdjunction : moduleFiberFunctor R x ⊣ modulePointFunctor R x :=
  Adjunction.adjunctionOfEquivLeft (sheafFiberPointEquiv R x) (sheafFiberPointEquiv_natural R x)

theorem moduleFiberFunctor_map_germ {M N : ringModules R} (f : M ⟶ N)
    (U : Opens X) (hU : x ∈ U) (s : M.val.obj (op U)) :
    (moduleFiberFunctor R x).map f (germ (X := X) M.val.presheaf U x hU s) =
      germ (X := X) N.val.presheaf U x hU (f.val.app (op U) s) :=
  toFiberLinear_germ R.obj x M.val _ _ U hU s

/-- Forgetting the stalk-ring action recovers the original abelian stalk functor. -/
def underlyingModuleFiberIso :
    moduleFiberFunctor R x ⋙ forget₂ _ Ab.{u} ≅
      SheafOfModules.toSheaf _ ⋙ TopCat.Sheaf.forget _ X ⋙ stalkFunctor Ab.{u} x :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {M N} f => by
    apply stalk_hom_ext
    intro U hU
    ext s
    exact (moduleFiberFunctor_map_germ R x f U hU s).trans
      (stalkFunctor_map_germ_apply U x hU ((PresheafOfModules.toPresheaf _).map f.val) s).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
