module

public import TruthMines.Core.Geometry.EtaleMotives.SchemeModuleTensor
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Actual product frames of the sheaf tensor product

The sheafification map restricts to a locally bijective map on every
open slice. The pointwise tensor presheaf is already a sheaf over a
common frame chart, where it is identified with the unit module.
Consequently the actual sheaf tensor product has the product frame
there, and is rank-one locally free.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

universe u v w
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section LocalRestriction

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {A B : Cᵒᵖ ⥤ Ab.{w}} (φ : A ⟶ B) (U : C)

/-- Local surjectivity of a presheaf map restricts to a native slice
site. The proof uses the actual equivalence of covering sieves. -/
theorem locallySurjective_over [Presheaf.IsLocallySurjective J φ] :
    Presheaf.IsLocallySurjective (J.over U) (Functor.whiskerLeft (Over.forget U).op φ) := by
  constructor
  intro V s
  rw [GrothendieckTopology.mem_over_iff]
  have h : Presheaf.imageSieve φ (U := V.left) s ∈ J V.left :=
    Presheaf.imageSieve_mem J φ s
  convert h using 1
  ext W f
  rw [Sieve.overEquiv_iff]
  rfl

/-- Local injectivity likewise restricts to each genuine slice. -/
theorem locallyInjective_over [Presheaf.IsLocallyInjective J φ] :
    Presheaf.IsLocallyInjective (J.over U) (Functor.whiskerLeft (Over.forget U).op φ) := by
  constructor
  intro V x y hxy
  rw [GrothendieckTopology.mem_over_iff]
  have h : Presheaf.equalizerSieve (X := op V.unop.left) x y ∈ J V.unop.left :=
    Presheaf.equalizerSieve_mem J φ x y hxy
  convert h using 1
  ext W f
  rw [Sieve.overEquiv_iff]
  rfl

end LocalRestriction

variable {X : Scheme.{u}} (M N : X.Modules)

section OverTensor

variable (U : X.Opens)

/-- The genuine pointwise tensor presheaf restricted to the native
slice over an open. -/
def overModuleTensorPresheaf : PresheafOfModules.{u} (X.ringCatSheaf.over U).obj :=
  (PresheafOfModules.pushforward (F := Over.forget U) (𝟙 _)).obj (moduleTensorPresheaf M N)

/-- Restriction to an open slice of the actual module sheafification map. -/
def overTensorPresheafToSheaf :
    overModuleTensorPresheaf M N U ⟶
      ((schemeModuleTensor M N : SheafOfModules X.ringCatSheaf).over U).val :=
  (PresheafOfModules.pushforward (F := Over.forget U) (𝟙 _)).map (tensorPresheafToSheaf M N)

variable {U}

/-- On a common frame chart the actual pointwise tensor presheaf is
isomorphic to the native unit presheaf of modules. -/
def tensorFramePresheafIso (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U) :
    (SheafOfModules.unit (X.ringCatSheaf.over U)).val ≅ overModuleTensorPresheaf M N U :=
  PresheafOfModules.isoMk (fun W =>
    (tensorFrameEquiv M N e e' (leOfHom W.unop.hom)).toModuleIso) (by
      intro V W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact (tensorFrameEquiv_restrict M N e e' (leOfHom V.unop.hom)
        (leOfHom f.unop.left) a).symm)

theorem overTensorPresheaf_isSheaf (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U) :
    Presheaf.IsSheaf ((Opens.grothendieckTopology X).over U)
      (overModuleTensorPresheaf M N U).presheaf :=
  (Presheaf.isSheaf_of_iso_iff
    ((PresheafOfModules.toPresheaf _).mapIso (tensorFramePresheafIso M N e e'))).mp
    (SheafOfModules.unit (X.ringCatSheaf.over U)).isSheaf

/-- The pointwise tensor on a common frame chart is already a sheaf
of modules. -/
def overTensorSheaf (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U) :
    SheafOfModules (X.ringCatSheaf.over U) :=
  ⟨overModuleTensorPresheaf M N U, overTensorPresheaf_isSheaf M N e e'⟩

def overTensorSheafMap (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U) :
    overTensorSheaf M N e e' ⟶ (schemeModuleTensor M N : SheafOfModules X.ringCatSheaf).over U :=
  ⟨overTensorPresheafToSheaf M N U⟩

/-- The native sheafification map is an isomorphism on a common
frame chart, since it is locally bijective and the pointwise tensor
there is already a sheaf. -/
theorem overTensorSheafMap_isIso (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U) :
    IsIso (overTensorSheafMap M N e e') := by
  let F := SheafOfModules.toSheaf (X.ringCatSheaf.over U)
  let φ := F.map (overTensorSheafMap M N e e')
  let J := Opens.grothendieckTopology X
  let η := toSheafify J (moduleTensorPresheaf M N).presheaf
  have hφ : φ.hom = Functor.whiskerLeft (Over.forget U).op η := rfl
  have hI : Sheaf.IsLocallyInjective φ := by
    change Presheaf.IsLocallyInjective (J.over U) φ.hom
    rw [hφ]
    exact locallyInjective_over J η U
  have hS : Sheaf.IsLocallySurjective φ := by
    change Presheaf.IsLocallySurjective (J.over U) φ.hom
    rw [hφ]
    exact locallySurjective_over J η U
  let _ : IsIso φ := (Sheaf.isLocallyBijective_iff_isIso φ).mp ⟨hI,hS⟩
  exact isIso_of_reflects_iso (overTensorSheafMap M N e e') F

/-- The actual tensor sheaf has the product frame on every common
frame chart. -/
def tensorOpenFrame (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U) :
    OpenModuleFrame (schemeModuleTensor M N) U := by
  let _ := overTensorSheafMap_isIso M N e e'
  let e₀ : SheafOfModules.unit (X.ringCatSheaf.over U) ≅ overTensorSheaf M N e e' :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso (tensorFramePresheafIso M N e e')
  exact e₀ ≪≫ asIso (overTensorSheafMap M N e e')

/-- Evaluating the product frame on any smaller open gives the
sheafification of the product of the two genuine frame sections. -/
theorem tensorOpenFrame_eval (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U)
    {V : X.Opens} (h : V ≤ U) (a : Γ(X,V)) :
    openFrameEquiv (tensorOpenFrame M N e e') h a =
      (tensorPresheafToSheaf M N).app (op V) (tensorFrameEquiv M N e e' h a) := rfl

end OverTensor

variable {M N} {U V W : X.Opens}

/-- Restrict an actual open frame to a smaller open, using the native
slice restriction functors. -/
def restrictOpenModuleFrame (e : OpenModuleFrame M U) (h : V ≤ U) :
    OpenModuleFrame M V :=
  (SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (homOfLE h)).symm ≪≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).mapIso e ≪≫
      (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app M

theorem openFrameEquiv_restrictFrame (e : OpenModuleFrame M U) (h : V ≤ U)
    (h' : W ≤ V) :
    openFrameEquiv (restrictOpenModuleFrame e h) h' = openFrameEquiv e (h'.trans h) := by
  ext a
  rfl

/-- The tensor product of actual rank-one locally free scheme
modules is again rank-one locally free. -/
theorem isRankOneSchemeModule_tensor (hM : IsRankOneSchemeModule M)
    (hN : IsRankOneSchemeModule N) :
    IsRankOneSchemeModule (schemeModuleTensor M N) := by
  intro x
  obtain ⟨V,hV,⟨e⟩⟩ := hM x
  obtain ⟨W,hW,⟨e'⟩⟩ := hN x
  exact ⟨V ⊓ W, ⟨hV,hW⟩,
    ⟨tensorOpenFrame M N (restrictOpenModuleFrame e inf_le_left)
      (restrictOpenModuleFrame e' inf_le_right)⟩⟩

/-- The actual frame transition of the sheaf tensor product is the
product of the two actual frame transitions. -/
theorem tensorOpenFrameTransition_mul (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U)
    (f : OpenModuleFrame M V) (f' : OpenModuleFrame N V) (hU : W ≤ U) (hV : W ≤ V) :
    openFrameTransition (tensorOpenFrame M N e e') (tensorOpenFrame M N f f') hU hV =
      openFrameTransition e f hU hV * openFrameTransition e' f' hU hV := by
  let a := openFrameTransition e f hU hV
  let b := openFrameTransition e' f' hU hV
  have ha : openFrameEquiv e hU (a : Γ(X,W)) = openFrameEquiv f hV 1 :=
    basisTransitionUnit_spec _ _
  have hb : openFrameEquiv e' hU (b : Γ(X,W)) = openFrameEquiv f' hV 1 :=
    basisTransitionUnit_spec _ _
  have hsmul {D : Type u} [AddCommGroup D] [Module Γ(X,W) D]
      (t : Γ(X,W) ≃ₗ[Γ(X,W)] D) (r : Γ(X,W)) : t r = r • t 1 := by
    rw [← t.map_smul, smul_eq_mul, mul_one]
  have eq : tensorFrameEquiv M N e e' hU ((a : Γ(X,W)) * (b : Γ(X,W))) =
      tensorFrameEquiv M N f f' hV 1 := by
    rw [tensorFrameEquiv_apply, tensorFrameEquiv_apply]
    calc
      _ = ((a : Γ(X,W)) * (b : Γ(X,W))) •
          (openFrameEquiv e hU 1 ⊗ₜ[Γ(X,W)] openFrameEquiv e' hU 1) := by
        rw [hsmul (openFrameEquiv e hU), TensorProduct.smul_tmul']
      _ = ((a : Γ(X,W)) • openFrameEquiv e hU 1) ⊗ₜ[Γ(X,W)]
          ((b : Γ(X,W)) • openFrameEquiv e' hU 1) :=
        (TensorProduct.smul_tmul_smul _ _ _ _).symm
      _ = _ := by rw [← hsmul (openFrameEquiv e hU), ← hsmul (openFrameEquiv e' hU), ha, hb]
  apply Units.ext
  apply (openFrameEquiv (tensorOpenFrame M N e e') hU).injective
  change openFrameEquiv (tensorOpenFrame M N e e') hU
      (basisTransitionUnit (openFrameEquiv (tensorOpenFrame M N e e') hU)
        (openFrameEquiv (tensorOpenFrame M N f f') hV) : Γ(X,W)) =
    openFrameEquiv (tensorOpenFrame M N e e') hU ((a : Γ(X,W)) * (b : Γ(X,W)))
  rw [basisTransitionUnit_spec, tensorOpenFrame_eval, tensorOpenFrame_eval]
  exact congrArg (fun x => (tensorPresheafToSheaf M N).app (op W) x) eq.symm


end TruthMines.Core.Geometry.EtaleMotives
