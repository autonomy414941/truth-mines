module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SchemeModuleTensor
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Actual product frames of the sheaf tensor product

On a common frame chart the pointwise tensor presheaf is identified
with the unit module. The existing Core comparison for the restriction
of sheaf tensors then identifies this pointwise sheaf with the actual
sheaf tensor. This gives its rank-one product frame and transition laws.
-/

@[expose] public section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TensorProduct
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite

universe u v w
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (M N : X.Modules)

section OverTensor

variable (U : X.Opens)

variable {U}

/-- On a common frame chart the actual pointwise tensor presheaf is
isomorphic to the native unit presheaf of modules. -/
def tensorFramePresheafIso (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U) :
    (SheafOfModules.unit (X.ringCatSheaf.over U)).val ≅ sectionTensor (X.sheaf.over U) (M.over U) (N.over U) :=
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
      (sectionTensor (X.sheaf.over U) (M.over U) (N.over U)).presheaf :=
  (Presheaf.isSheaf_of_iso_iff
    ((PresheafOfModules.toPresheaf _).mapIso (tensorFramePresheafIso M N e e'))).mp
    (SheafOfModules.unit (X.ringCatSheaf.over U)).isSheaf

/-- The actual Core tensor sheaf has the product frame on every common
frame chart, by the existing pointwise-to-sheaf tensor comparison. -/
def tensorOpenFrame (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U) :
    OpenModuleFrame (sheafTensor X.sheaf M N) U := by
  let h := overTensorPresheaf_isSheaf M N e e'
  let e₀ : SheafOfModules.unit (X.ringCatSheaf.over U) ≅
      pointwiseTensorSheaf (X.sheaf.over U) (M.over U) (N.over U) h :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso (tensorFramePresheafIso M N e e')
  exact e₀ ≪≫ pointwiseRestrictTensorIso
    (J := (Opens.grothendieckTopology X).over U) (K := Opens.grothendieckTopology X)
    (Over.forget U) X.sheaf M N h

/-- Evaluating the product frame on any smaller open gives the
sheafification of the product of the two genuine frame sections. -/
theorem tensorOpenFrame_eval (e : OpenModuleFrame M U) (e' : OpenModuleFrame N U)
    {V : X.Opens} (h : V ≤ U) (a : Γ(X,V)) :
    openFrameEquiv (tensorOpenFrame M N e e') h a =
      ((moduleSheafifyAdj X.sheaf).unit.app (sectionTensor X.sheaf M N)).app (op V) (tensorFrameEquiv M N e e' h a) := rfl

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
    IsRankOneSchemeModule (sheafTensor X.sheaf M N) := by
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
  exact congrArg (fun x => ((moduleSheafifyAdj X.sheaf).unit.app (sectionTensor X.sheaf M N)).app (op W) x) eq.symm


end TruthMines.Core.AlgebraicGeometry.EtaleMotives
