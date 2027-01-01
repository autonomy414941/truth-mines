/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RestrictedVectorFrame
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! # Tensor frames for actual finite locally free scheme modules

The sectionwise monoidal product distributes over finite sums on a chart.
The chart product therefore satisfies descent and identifies with the restriction
of the sheafified tensor, including either rank zero. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry Opposite
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
open scoped MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

instance presheafMonoidalAdditive {C : Type u} [Category.{u} C]
    (R : Cᵒᵖ ⥤ CommRingCat.{u}) : MonoidalPreadditive (PresheafOfModulesOfCommRing.{u} R) where
  whiskerLeft_zero := by
    intro M N P
    ext U : 1
    exact MonoidalPreadditive.whiskerLeft_zero (X:=M.obj U) (Y:=N.obj U) (Z:=P.obj U)
  zero_whiskerRight := by
    intro M N P
    ext U : 1
    exact MonoidalPreadditive.zero_whiskerRight (X:=M.obj U) (Y:=N.obj U) (Z:=P.obj U)
  whiskerLeft_add := by
    intro M N P f g
    ext U : 1
    exact MonoidalPreadditive.whiskerLeft_add (X:=M.obj U) (f.app U) (g.app U)
  add_whiskerRight := by
    intro M N P f g
    ext U : 1
    exact MonoidalPreadditive.add_whiskerRight (X:=M.obj U) (f.app U) (g.app U)

def tensorFreeSum {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    (A B : C) (m n : ℕ) :
    (⨁ fun _ : Fin m ↦ A) ⊗ (⨁ fun _ : Fin n ↦ B) ≅ ⨁ fun _ : Fin (m*n) ↦ A⊗B := by
  classical
  let e : (Σ _ : Fin m, Fin n) ≃ Fin (m*n) := Fintype.equivOfCardEq (by simp)
  exact Functor.mapBiproduct (tensorRight (⨁ fun _ : Fin n ↦ B)) (fun _ : Fin m ↦ A) ≪≫
    biproduct.mapIso (fun _ ↦ Functor.mapBiproduct (tensorLeft A) (fun _ : Fin n ↦ B)) ≪≫
    biproductBiproductIso (fun _ : Fin m ↦ Fin n) (fun _ _ ↦ A⊗B) ≪≫
    biproduct.isoCoproduct _ ≪≫ Sigma.reindex e (fun _ ↦ A⊗B) ≪≫ (biproduct.isoCoproduct _).symm

variable {X : Scheme.{u}} {E F : X.Modules} {U : X.Opens} {m n : ℕ}

def finiteTensorFramePresheaf (e : OpenVectorFrame E U m) (f : OpenVectorFrame F U n) :
    (⨁ fun _ : Fin (m*n) ↦ SheafOfModules.unit (X.ringCatSheaf.over U)).val ≅
      sectionTensor (X.sheaf.over U) (E.over U) (F.over U) := by
  let R := X.sheaf.over U
  let G := SheafOfModules.forget (X.ringCatSheaf.over U)
  let O := SheafOfModules.unit (X.ringCatSheaf.over U)
  let I : PresheafOfModulesOfCommRing.{u} R.obj := G.obj O
  have : G.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let e₁ : (G.obj (⨁ fun _ : Fin m ↦ O) : PresheafOfModulesOfCommRing.{u} R.obj) ≅
      ⨁ fun _ : Fin m ↦ I := Functor.mapBiproduct G _
  let e₂ : (G.obj (⨁ fun _ : Fin n ↦ O) : PresheafOfModulesOfCommRing.{u} R.obj) ≅
      ⨁ fun _ : Fin n ↦ I := Functor.mapBiproduct G _
  let q : (I ⊗ I) ≅ I := λ_ I
  exact Functor.mapBiproduct G (fun _ : Fin (m*n) ↦ O) ≪≫ biproduct.mapIso (fun _ ↦ q.symm) ≪≫
    (tensorFreeSum I I m n).symm ≪≫ tensorIso (C:=PresheafOfModulesOfCommRing.{u} R.obj) e₁.symm e₂.symm ≪≫ sectionTensorIso R e f

/-- A pair of finite frames trivializes the actual sheafification of the
tensor product over the same open, with product rank. -/
def tensorVectorFrame (e : OpenVectorFrame E U m) (f : OpenVectorFrame F U n) :
    OpenVectorFrame (sheafTensor X.sheaf E F) U (m*n) := by
  let P := finiteTensorFramePresheaf e f
  let h := (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso P)).mp
    (⨁ fun _ : Fin (m*n) ↦ SheafOfModules.unit (X.ringCatSheaf.over U)).isSheaf
  let e₀ : _ ≅ pointwiseTensorSheaf (X.sheaf.over U) (E.over U) (F.over U) h :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso P
  exact e₀ ≪≫ pointwiseRestrictTensorIso (J:=(Opens.grothendieckTopology X).over U)
    (K:=Opens.grothendieckTopology X) (Over.forget U) X.sheaf E F h


/-- On a framed open the tensor sheaf is computed sectionwise, even
when the smaller open where sections are taken is not affine. -/
def sectionTensorFrameIso (e : OpenVectorFrame E U m) (f : OpenVectorFrame F U n)
    {W : X.Opens} (hW : W ≤ U) :
    TensorProduct Γ(X,W) Γ(E,W) Γ(F,W) ≃ₗ[Γ(X,W)] Γ(sheafTensor X.sheaf E F,W) := by
  let P := finiteTensorFramePresheaf e f
  let h := (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso P)).mp
    (⨁ fun _ : Fin (m*n) ↦ SheafOfModules.unit (X.ringCatSheaf.over U)).isSheaf
  let a := pointwiseRestrictTensorIso (J:=(Opens.grothendieckTopology X).over U)
    (K:=Opens.grothendieckTopology X) (Over.forget U) X.sheaf E F h
  exact ((SheafOfModules.evaluation (R:=X.ringCatSheaf.over U)
    (op (Over.mk (homOfLE hW)))).mapIso a).toLinearEquiv

@[simp] theorem sectionTensorFrameIso_apply (e : OpenVectorFrame E U m) (f : OpenVectorFrame F U n)
    {W : X.Opens} (hW : W ≤ U) (z : TensorProduct Γ(X,W) Γ(E,W) Γ(F,W)) :
    sectionTensorFrameIso e f hW z =
      ((moduleSheafifyAdj X.sheaf).unit.app (sectionTensor X.sheaf E F)).app (op W) z := rfl

theorem HasLocalFrames.tensor (hE : HasLocalFrames E m) (hF : HasLocalFrames F n) :
    HasLocalFrames (sheafTensor X.sheaf E F) (m*n) := by
  intro x
  obtain ⟨U,hU,⟨e⟩⟩ := hE x
  obtain ⟨V,hV,⟨f⟩⟩ := hF x
  exact ⟨U⊓V,⟨hU,hV⟩,⟨tensorVectorFrame (restrictVectorFrame e inf_le_left)
    (restrictVectorFrame f inf_le_right)⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
