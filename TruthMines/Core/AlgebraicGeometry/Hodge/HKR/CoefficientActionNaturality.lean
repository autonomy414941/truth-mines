module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahHochschildAction

/-! # Bifunctoriality in the coefficient complex

For a complex of bundles the internal differential is a morphism of
coefficients. The uncollapsed kernel map must commute with that
differential as well as the bar differential.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite MonoidalCategory
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR GlobalHKR.DiagramExtension
universe u
variable {C : Type u} [Category.{u} C]
variable {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (l r : R ⟶ E) (μ : E ⟶ R)
variable (hl : l ≫ μ = 𝟙 R) (hr : r ≫ μ = 𝟙 R)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Coefficient first and envelope kernel second, including both actions
on morphisms. -/
def coefficientActionBifunctor :
    PresheafOfModulesOfCommRing.{u} R ⥤
      PresheafOfModulesOfCommRing.{u} E ⥤ PresheafOfModulesOfCommRing.{u} R :=
  diagramExtension r ⋙ (curriedTensor _).flip ⋙
    (Functor.whiskeringRight _ _ _).obj (PresheafOfModulesOfCommRing.restrictScalars l)

/-- Naturality in the coefficient of the diagonal-kernel identification, in inverse coordinates. -/
theorem coeff_projection_inv {M M' : PresheafOfModulesOfCommRing.{u} R} (h : M ⟶ M')
    (N : PresheafOfModulesOfCommRing.{u} R) :
    (N ◁ h) ≫ (diagramDiagonalKernelIso l r μ hl hr M' N).inv =
      (diagramDiagonalKernelIso l r μ hl hr M N).inv ≫
        ((coefficientActionBifunctor l r).map h).app ((PresheafOfModulesOfCommRing.restrictScalars μ).obj N) := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro n m
  let hu := congrArg CommRingCat.Hom.hom (NatTrans.congr_app hl U)
  let hv := congrArg CommRingCat.Hom.hom (NatTrans.congr_app hr U)
  have h₀ := diagonalKernelIso_inv_tmul (l.app U).hom (r.app U).hom (μ.app U).hom hu hv
    (M.obj U) (N.obj U) n m
  have h₁ := diagonalKernelIso_inv_tmul (l.app U).hom (r.app U).hom (μ.app U).hom hu hv
    (M'.obj U) (N.obj U) n (h.app U m)
  exact h₁.trans (congrArg (fun z => (((coefficientActionBifunctor l r).map h).app
    ((PresheafOfModulesOfCommRing.restrictScalars μ).obj N)).app U z) h₀.symm)

/-- The independent Hochschild unit respects every morphism in the
coefficient slot, in particular the internal differential. -/
theorem coefficientDiagonalUnit_natural_coefficient {M M' : PresheafOfModulesOfCommRing.{u} R}
    (h : M ⟶ M') (P : PresheafOfModulesOfCommRing.{u} E) :
    ((coefficientActionBifunctor l r).map h).app P ≫
        (coefficientDiagonalUnit l r μ hl hr M').app P =
      (coefficientDiagonalUnit l r μ hl hr M).app P ≫ ((diagramExtension μ).obj P ◁ h) := by
  let N := (diagramExtension μ).obj P
  let F := PresheafOfModulesOfCommRing.restrictScalars μ
  let I := diagramDiagonalKernelIso l r μ hl hr M N
  let I' := diagramDiagonalKernelIso l r μ hl hr M' N
  let t := (coefficientActionBifunctor l r).map h
  let η := (diagramExtensionAdjunction μ).unit.app P
  have hp : t.app (F.obj N) ≫ I'.hom = I.hom ≫ (N ◁ h) := by
    rw [← cancel_mono I'.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc, coeff_projection_inv l r μ hl hr, Iso.hom_inv_id_assoc]
  change t.app P ≫ (𝟙 _ ≫ (diagramCoefficientKernel l r M').map η ≫ 𝟙 _ ≫ I'.hom) =
    (𝟙 _ ≫ (diagramCoefficientKernel l r M).map η ≫ 𝟙 _ ≫ I.hom) ≫ (N ◁ h)
  simp only [Category.id_comp, Category.assoc]
  have ht : (diagramCoefficientKernel l r M).map η ≫ t.app (F.obj N) =
      t.app P ≫ (diagramCoefficientKernel l r M').map η := t.naturality η
  rw [← Category.assoc, ← ht, Category.assoc, hp]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
