module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ModulePointFunctor
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # The stalk of pullback of arbitrary module sheaves on ringed spaces

The identification is an isomorphism of functors, with the actual
scalar extension along the morphism on stalks. It follows by taking
left adjoints of the identity on pushed-forward point sheaves.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
  (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S) (x : X)

/-- The actual map on local coefficient rings of a morphism of ringed spaces. -/
abbrev coefficientStalkMap :=
  (stalkFunctor CommRingCat.{u} (f x)).map φ.hom ≫
    stalkPushforward CommRingCat.{u} f S.obj x

/-- Forget the commutativity structure, retaining the identical coefficient morphism. -/
abbrev underlyingScalarMap :=
  (sheafCompose (Opens.grothendieckTopology Y) (forget₂ CommRingCat.{u} RingCat)).map φ

theorem coefficientStalkMap_germ (U : Opens Y) (h : f x ∈ U) (a : R.obj.obj (op U)) :
    coefficientStalkMap f φ x (germ (X := Y) (C := CommRingCat) R.obj U (f x) h a) =
      germ (X := X) (C := CommRingCat) S.obj ((Opens.map f).obj U) x h (φ.hom.app (op U) a) := by
  change ((germ (X := Y) (C := CommRingCat) R.obj U (f x) h) ≫
    (stalkFunctor _ (f x)).map φ.hom ≫ stalkPushforward CommRingCat f S.obj x) a = _
  rw [stalkFunctor_map_germ_assoc]
  exact ConcreteCategory.congr_hom (stalkPushforward_germ CommRingCat f S.obj U x h) (φ.hom.app (op U) a)

/-- Pushing forward a point module simply restricts its point coefficient
along the morphism of stalk rings. -/
def modulePointPushIso :
    modulePointFunctor S x ⋙ SheafOfModules.pushforward.{u} (F := Opens.map f) (underlyingScalarMap f φ) ≅
      ModuleCat.restrictScalars (coefficientStalkMap f φ x).hom ⋙ modulePointFunctor R (f x) :=
  NatIso.ofComponents (fun N => (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun U => ModuleCat.isoMk (Iso.refl _) fun a => by
      ext t
      funext h
      change (coefficientStalkMap f φ x (germ (X := Y) (C := CommRingCat) R.obj U.unop (f x) h.down a)) • t h =
        germ (X := X) (C := CommRingCat) S.obj ((Opens.map f).obj U.unop) x h.down (φ.hom.app U a) • t h
      rw [coefficientStalkMap_germ]) (fun {_ _} _ => by rfl)) (fun {_ _} _ => by rfl)

/-- Pullback of arbitrary module sheaves along this ringed-space morphism. -/
abbrev coefficientPullback : ringModules R ⥤ ringModules S :=
  SheafOfModules.pullback.{u} (F := Opens.map f) (underlyingScalarMap f φ)

/-- Pullback followed by taking a stalk is extension of scalars of the
original stalk. This holds for every module sheaf on arbitrary ringed spaces. -/
def modulePullbackFiberIso :
    coefficientPullback f φ ⋙ moduleFiberFunctor S x ≅
      moduleFiberFunctor R (f x) ⋙ ModuleCat.extendScalars (coefficientStalkMap f φ x).hom :=
  let A := (SheafOfModules.pullbackPushforwardAdjunction.{u} (F := Opens.map f) (underlyingScalarMap f φ)).comp
    (moduleFiberPointAdjunction S x)
  let B := (moduleFiberPointAdjunction R (f x)).comp
    (ModuleCat.extendRestrictScalarsAdj (coefficientStalkMap f φ x).hom)
  (A.ofNatIsoRight (modulePointPushIso f φ x)).leftAdjointUniq B

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
