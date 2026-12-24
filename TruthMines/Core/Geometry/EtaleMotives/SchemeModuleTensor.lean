module

public import TruthMines.Core.Geometry.EtaleMotives.LineBundleFrames
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# The sheaf tensor product of actual scheme modules

Take the genuine tensor products of modules of sections over their
structure rings, with the genuine semilinear restriction maps, and then
apply Mathlib's sheafification of modules. This is the usual sheaf
tensor construction.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

universe u
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (M N : X.Modules)

/-- Tensor product of genuine modules of sections over the actual
structure ring, prior to sheafification. -/
abbrev moduleTensorSections (U : X.Opensᵒᵖ) :=
  Γ(M,U.unop) ⊗[Γ(X,U.unop)] Γ(N,U.unop)

/-- The semilinear restriction maps of the pointwise tensor presheaf. -/
def moduleTensorRestrict {U V : X.Opensᵒᵖ} (f : U ⟶ V) :
    moduleTensorSections M N U →ₛₗ[(X.presheaf.map f).hom] moduleTensorSections M N V :=
  TensorProduct.map (R := Γ(X,U.unop)) (R₂ := Γ(X,V.unop)) (σ₁₂ := (X.presheaf.map f).hom)
    (M.val.restrictₛₗ f) (N.val.restrictₛₗ f)

@[simp]
theorem moduleTensorRestrict_tmul {U V : X.Opensᵒᵖ} (f : U ⟶ V)
    (a : Γ(M,U.unop)) (b : Γ(N,U.unop)) :
    moduleTensorRestrict M N f (a ⊗ₜ[Γ(X,U.unop)] b) =
      TensorProduct.tmul Γ(X,V.unop) (M := Γ(M,V.unop)) (N := Γ(N,V.unop))
        (M.presheaf.map f a) (N.presheaf.map f b) := rfl

/-- The actual tensor presheaf of abelian groups. -/
def moduleTensorPresheafAb : X.Opensᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (moduleTensorSections M N U)
  map f := AddCommGrpCat.ofHom (moduleTensorRestrict M N f).toAddMonoidHom
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change moduleTensorRestrict M N (𝟙 U) x = x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
        rw [moduleTensorRestrict_tmul, M.presheaf.map_id, N.presheaf.map_id]
        rfl
    | add a b ha hb => rw [map_add, ha, hb]
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change moduleTensorRestrict M N (f ≫ g) x =
      moduleTensorRestrict M N g (moduleTensorRestrict M N f x)
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
        rw [moduleTensorRestrict_tmul, moduleTensorRestrict_tmul, moduleTensorRestrict_tmul,
          M.presheaf.map_comp, N.presheaf.map_comp]
        rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

instance (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) ((moduleTensorPresheafAb M N).obj U) :=
  inferInstanceAs (Module Γ(X,U.unop) (moduleTensorSections M N U))

/-- The genuine presheaf of modules with the semilinear tensor
restriction maps. -/
def moduleTensorPresheaf : X.PresheafOfModules :=
  PresheafOfModules.ofPresheaf (moduleTensorPresheafAb M N) (by
    intro U V f r x
    exact (moduleTensorRestrict M N f).map_smulₛₗ r x)

/-- The tensor product sheaf of the two actual scheme modules. -/
def schemeModuleTensor : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (moduleTensorPresheaf M N)

/-- The genuine map from the pointwise tensor presheaf into the
sheafified tensor product. -/
def tensorPresheafToSheaf : moduleTensorPresheaf M N ⟶ (schemeModuleTensor M N).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (moduleTensorPresheaf M N)

/-- On a common frame chart, the tensor product of the two actual
rank-one module sections is itself a rank-one module with the product
frame. -/
def tensorFrameEquiv {U V : X.Opens} (e : OpenModuleFrame M U)
    (e' : OpenModuleFrame N U) (h : V ≤ U) :
    Γ(X,V) ≃ₗ[Γ(X,V)] moduleTensorSections M N (op V) :=
  (TensorProduct.rid Γ(X,V) Γ(X,V)).symm.trans
    (TensorProduct.congr (openFrameEquiv e h) (openFrameEquiv e' h))

@[simp]
theorem tensorFrameEquiv_apply {U V : X.Opens} (e : OpenModuleFrame M U)
    (e' : OpenModuleFrame N U) (h : V ≤ U) (r : Γ(X,V)) :
    tensorFrameEquiv M N e e' h r =
      (openFrameEquiv e h r) ⊗ₜ[Γ(X,V)] (openFrameEquiv e' h 1) := rfl

/-- The product frame equivalences commute with all restriction maps
on smaller opens of the chart. -/
theorem tensorFrameEquiv_restrict {U V W : X.Opens} (e : OpenModuleFrame M U)
    (e' : OpenModuleFrame N U) (h : V ≤ U) (hh : W ≤ V) (r : Γ(X,V)) :
    moduleTensorRestrict M N (homOfLE hh).op (tensorFrameEquiv M N e e' h r) =
      tensorFrameEquiv M N e e' (hh.trans h) (X.presheaf.map (homOfLE hh).op r) := by
  rw [tensorFrameEquiv_apply, moduleTensorRestrict_tmul, openFrameEquiv_restrict,
    openFrameEquiv_restrict, map_one, tensorFrameEquiv_apply]

section UniversalProperty

variable (T : X.Modules)

/-- A bilinear pairing of the actual module sections compatible with
the semilinear restrictions. -/
@[ext]
structure ModuleBilinearSections where
  app (U : X.Opensᵒᵖ) : Γ(M,U.unop) →ₗ[Γ(X,U.unop)] Γ(N,U.unop) →ₗ[Γ(X,U.unop)] Γ(T,U.unop)
  naturality {U V : X.Opensᵒᵖ} (f : U ⟶ V) (a : Γ(M,U.unop)) (b : Γ(N,U.unop)) :
    T.presheaf.map f (app U a b) = app V (M.presheaf.map f a) (N.presheaf.map f b)

variable {M N T}

def ModuleBilinearSections.toTensorPresheafHom (b : ModuleBilinearSections M N T) :
    moduleTensorPresheaf M N ⟶ T.val where
  app U := ModuleCat.ofHom (TensorProduct.lift (b.app U))
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change TensorProduct.lift (b.app V) (moduleTensorRestrict M N f x) =
      T.presheaf.map f (TensorProduct.lift (b.app U) x)
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
        rw [moduleTensorRestrict_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        exact (b.naturality f a c).symm
    | add a c ha hc => rw [map_add, map_add, map_add, map_add, ha, hc]

def ModuleBilinearSections.ofTensorPresheafHom (g : moduleTensorPresheaf M N ⟶ T.val) :
    ModuleBilinearSections M N T where
  app U := TensorProduct.curry (g.app U).hom
  naturality {U V} f a b := by
    have h := PresheafOfModules.naturality_apply g f (a ⊗ₜ b)
    change g.app V (moduleTensorRestrict M N f (a ⊗ₜ b)) =
      T.presheaf.map f (g.app U (a ⊗ₜ b)) at h
    rw [moduleTensorRestrict_tmul] at h
    exact h.symm


theorem tensorPresheafHom_left_inv (g : moduleTensorPresheaf M N ⟶ T.val) :
    (ModuleBilinearSections.ofTensorPresheafHom g).toTensorPresheafHom = g := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h (a : Γ(M,U.unop)) (b : Γ(N,U.unop)) :
      ((ModuleBilinearSections.ofTensorPresheafHom g).toTensorPresheafHom.app U).hom
          (a ⊗ₜ[Γ(X,U.unop)] b) = (g.app U).hom (a ⊗ₜ[Γ(X,U.unop)] b) := rfl
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem tensorPresheafHom_right_inv (b : ModuleBilinearSections M N T) :
    ModuleBilinearSections.ofTensorPresheafHom b.toTensorPresheafHom = b := by
  apply ModuleBilinearSections.ext
  funext U
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro c
  change TensorProduct.curry (TensorProduct.lift (b.app U)) a c = b.app U a c
  rw [TensorProduct.curry_apply, TensorProduct.lift.tmul]

def tensorPresheafHomEquiv :
    (moduleTensorPresheaf M N ⟶ T.val) ≃ ModuleBilinearSections M N T where
  toFun := ModuleBilinearSections.ofTensorPresheafHom
  invFun := ModuleBilinearSections.toTensorPresheafHom
  left_inv := tensorPresheafHom_left_inv
  right_inv := tensorPresheafHom_right_inv

/-- The actual sheaf tensor product represents bilinear pairings of
module sections respecting restriction. -/
def schemeModuleTensorHomEquiv :
    (schemeModuleTensor M N ⟶ T) ≃ ModuleBilinearSections M N T :=
  (show (schemeModuleTensor M N ⟶ T) ≃ (moduleTensorPresheaf M N ⟶ T.val) from
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _).trans
      tensorPresheafHomEquiv

end UniversalProperty

end TruthMines.Core.Geometry.EtaleMotives
