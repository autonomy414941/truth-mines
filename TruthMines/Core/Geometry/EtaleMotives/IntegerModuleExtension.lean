module

public import TruthMines.Core.Geometry.Hodge.HKR.DiagramScalarAdjunction
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Integer scalar extension on a ringed site

The native diagram extension is a left adjoint, exact for pointwise
torsion-free rings. A hom-universe lift allows using that existing
construction on the large pro-étale site without changing its objects.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Functor Limits Opposite Abelian
open TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
universe u v w a b
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (D : Type u) [Category.{v} D]

abbrev integerDiagram : Dᵒᵖ ⥤ CommRingCat.{w} :=
  (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{w} ℤ))

abbrev integerRingDiagram := integerDiagram.{u,v,w} D ⋙ forget₂ CommRingCat RingCat

variable (A : Dᵒᵖ ⥤ Ab.{w})

local instance (U : Dᵒᵖ) :
    Module ((integerRingDiagram.{u,v,w} D).obj U) (A.obj U) :=
  inferInstanceAs (Module (ULift.{w} ℤ) (A.obj U))

def integerModulePresheaf : PresheafOfModules.{w} (integerRingDiagram.{u,v,w} D) :=
  PresheafOfModules.ofPresheaf A (by
    intro U V f r x
    change ULift.{w} ℤ at r
    change A.map f (r.down • x) = r.down • A.map f x
    exact map_zsmul (A.map f).hom r.down x)

variable {A} {B : Dᵒᵖ ⥤ Ab.{w}}

def integerModuleFunctor : (Dᵒᵖ ⥤ Ab.{w}) ⥤
    PresheafOfModules.{w} (integerRingDiagram.{u,v,w} D) where
  obj A := integerModulePresheaf D A
  map g := PresheafOfModules.homMk g (by
    intro U r x
    change ULift.{w} ℤ at r
    change g.app U (r.down • x) = r.down • g.app U x
    exact map_zsmul (g.app U).hom r.down x)
  map_id A := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    rfl
  map_comp f g := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    rfl

def integerModuleHomEquiv
    (A : Dᵒᵖ ⥤ Ab.{w}) (M : PresheafOfModules.{w} (integerRingDiagram.{u,v,w} D)) :
    (integerModulePresheaf D A ⟶ M) ≃ (A ⟶ M.presheaf) where
  toFun f := (PresheafOfModules.toPresheaf _).map f
  invFun g := PresheafOfModules.homMk g (by
    intro U r x
    let n : ℤ := (show ULift.{w} ℤ from r).down
    have hr : r = (n : (integerRingDiagram.{u,v,w} D).obj U) := rfl
    rw [hr]
    simp only [Int.cast_smul_eq_zsmul, _root_.map_zsmul])
  left_inv f := (PresheafOfModules.toPresheaf _).map_injective rfl
  right_inv g := rfl

def integerModuleAdjunction : integerModuleFunctor.{u,v,w} D ⊣
    PresheafOfModules.toPresheaf (integerRingDiagram.{u,v,w} D) :=
  Adjunction.mkOfHomEquiv {
    homEquiv A M := integerModuleHomEquiv D A M
    homEquiv_naturality_left_symm := by
      intro A B M f g
      apply (PresheafOfModules.toPresheaf _).map_injective
      rfl
    homEquiv_naturality_right := by
      intro A M N f g
      rfl }

instance : (integerModuleFunctor.{u,v,w} D).IsLeftAdjoint :=
  (integerModuleAdjunction D).isLeftAdjoint

instance : (integerModuleFunctor.{u,v,w} D).Additive :=
  (integerModuleAdjunction D).left_adjoint_additive

instance : PreservesFiniteLimits (integerModuleFunctor.{u,v,w} D) := by
  let G := PresheafOfModules.toPresheaf.{w} (integerRingDiagram.{u,v,w} D)
  have : PreservesFiniteLimits (integerModuleFunctor D ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits (𝟭 (Dᵒᵖ ⥤ Ab.{w})))
  exact preservesFiniteLimits_of_reflects_of_preserves _ G

variable (R : Dᵒᵖ ⥤ CommRingCat.{w})

def integerToDiagram : integerDiagram D ⟶ R where
  app U := CommRingCat.ofHom ((Int.castRingHom (R.obj U)).comp ULift.ringEquiv.toRingHom)
  naturality := by
    intro U V f
    ext x
    change (x.down : R.obj V) = R.map f (x.down : R.obj U)
    exact (map_intCast _ _).symm

theorem integerToDiagram_flat (U : Dᵒᵖ) [Module.IsTorsionFree ℤ (R.obj U)] :
    ((integerToDiagram D R).app U).hom.Flat := by
  have h : (Int.castRingHom (R.obj U)).Flat := by
    change (algebraMap ℤ (R.obj U)).Flat
    exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat ℤ (R.obj U)))
  have hf : ((ULift.ringEquiv : ULift.{w} ℤ ≃+* ℤ).toRingHom).Flat :=
    RingHom.Flat.of_bijective (f := (ULift.ringEquiv : ULift.{w} ℤ ≃+* ℤ).toRingHom)
      (ULift.ringEquiv : ULift.{w} ℤ ≃+* ℤ).bijective
  exact hf.comp h

section ExistingDiagram
variable {C : Type w} [Category.{w} C] {P Q : Cᵒᵖ ⥤ CommRingCat.{w}} (a : P ⟶ Q)

theorem diagramExtension_finiteLimits_of_flat
    (ha : ∀ U, (a.app U).hom.Flat) : PreservesFiniteLimits (diagramExtension a) := by
  let G := PresheafOfModules.toPresheaf.{w} (Q ⋙ forget₂ CommRingCat RingCat)
  letI : PreservesFiniteLimits (diagramExtension a ⋙ G) :=
    preservesFiniteLimits_of_evaluation _ (fun U => by
      let E := PresheafOfModules.evaluation.{w} (P ⋙ forget₂ CommRingCat RingCat) U
      let T := ModuleCat.extendScalars (a.app U).hom
      letI : PreservesFiniteLimits T := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (ha U)
      have h : PreservesFiniteLimits (E ⋙ T ⋙ forget₂ (ModuleCat (Q.obj U)) Ab.{w}) := inferInstance
      exact preservesFiniteLimits_of_natIso (show
        E ⋙ T ⋙ forget₂ (ModuleCat (Q.obj U)) Ab.{w} ≅
          (diagramExtension a ⋙ G) ⋙ (evaluation Cᵒᵖ Ab.{w}).obj U from
        NatIso.ofComponents (fun _ => Iso.refl _) (by intro A B g; ext x; rfl)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ G
end ExistingDiagram

section UniverseBridge
variable {C : Type (u+1)} [Category.{u} C] (S : Cᵒᵖ ⥤ CommRingCat.{u+1})

abbrev highHomSite (D : Type (u+1)) := ULiftHom.{u+1} D
abbrev highHomDown : highHomSite C ⥤ C := ULiftHom.down
abbrev highHomUp : C ⥤ highHomSite C := ULiftHom.up
abbrev highRing := (highHomDown (C := C)).op ⋙ S

abbrev highAb :
    (Cᵒᵖ ⥤ Ab.{u+1}) ⥤ ((highHomSite C)ᵒᵖ ⥤ Ab.{u+1}) :=
  (whiskeringLeft _ _ _).obj (highHomDown (C := C)).op

abbrev highModule :
    PresheafOfModulesOfCommRing.{u+1} S ⥤ PresheafOfModulesOfCommRing.{u+1} (highRing S) :=
  PresheafOfModules.pushforward₀OfCommRingCat (highHomDown (C := C)) S

abbrev lowModule :
    PresheafOfModulesOfCommRing.{u+1} (highRing S) ⥤ PresheafOfModulesOfCommRing.{u+1} S :=
  PresheafOfModules.pushforward₀OfCommRingCat (highHomUp (C := C)) (highRing S)

def highModuleFF : (highModule S).FullyFaithful where
  preimage f := (lowModule S).map f
  map_preimage f := by ext U : 1; rfl
  preimage_map f := by ext U : 1; rfl

def highAbFF : (highAb (C := C)).FullyFaithful where
  preimage f := whiskerLeft (highHomUp (C := C)).op f
  map_preimage f := by ext U x; rfl
  preimage_map f := by ext U x; rfl

abbrev highExtension := integerModuleFunctor (highHomSite C) ⋙
  diagramExtension (integerToDiagram (highHomSite C) (highRing S))

abbrev lowExtension : (Cᵒᵖ ⥤ Ab.{u+1}) ⥤ PresheafOfModulesOfCommRing.{u+1} S :=
  highAb (C := C) ⋙ highExtension S ⋙ lowModule S

def lowExtensionAdj : lowExtension S ⊣ PresheafOfModules.toPresheaf (S ⋙ forget₂ CommRingCat RingCat) :=
  ((integerModuleAdjunction (highHomSite C)).comp
    (diagramExtensionAdjunction (integerToDiagram (highHomSite C) (highRing S)))).restrictFullyFaithful
      (highAbFF (C := C)) (highModuleFF S) (Iso.refl _) (Iso.refl _)

instance : (lowExtension S).IsLeftAdjoint := (lowExtensionAdj S).isLeftAdjoint
instance : (lowExtension S).Additive := (lowExtensionAdj S).left_adjoint_additive

def highModuleEquivalence :
    PresheafOfModulesOfCommRing.{u+1} S ≌ PresheafOfModulesOfCommRing.{u+1} (highRing S) :=
  CategoryTheory.Equivalence.mk (highModule S) (lowModule S) (Iso.refl _) (Iso.refl _)

instance : (lowModule S).IsEquivalence :=
  (highModuleEquivalence S).symm.isEquivalence_functor

instance [∀ U : Cᵒᵖ, Module.IsTorsionFree ℤ (S.obj U)] :
    PreservesFiniteLimits (lowExtension S) := by
  letI : PreservesFiniteLimits (diagramExtension (integerToDiagram (highHomSite C) (highRing S))) :=
    diagramExtension_finiteLimits_of_flat _ (fun U => by
      letI : Module.IsTorsionFree ℤ ((highRing S).obj U) := by
        change Module.IsTorsionFree ℤ (S.obj ((highHomDown (C := C)).op.obj U))
        infer_instance
      exact integerToDiagram_flat _ _ U)
  unfold lowExtension highExtension
  infer_instance

end UniverseBridge

end TruthMines.Core.Geometry.EtaleMotives
