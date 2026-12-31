module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KernelActionProjection
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagramScalarExtension
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! # The diagonal projection formula for two-endpoint presheaf kernels

Scalar extension of a coefficient is taken at the right endpoint, tensor
over the full envelope, then restriction at the left endpoint. The
identification on reduced kernels intertwines every restriction, before
sheafification and without assuming the coefficient is locally free.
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

/-- Additivity in the kernel variable is inherited from the ordinary
tensor of modules by evaluation on charts. -/
instance diagramTensorRight_additive (M : PresheafOfModulesOfCommRing.{u} R) :
    (tensorRight M).Additive where
  map_add {P Q} f g := by
    apply PresheafOfModules.hom_ext
    intro U
    exact (tensorRight (M.obj U)).map_add (f := f.app U) (g := g.app U)

/-- The two-endpoint kernel action on genuine modules on a ring diagram. -/
def diagramCoefficientKernel (M : PresheafOfModulesOfCommRing.{u} R) :
    PresheafOfModulesOfCommRing.{u} E ⥤ PresheafOfModulesOfCommRing.{u} R :=
  tensorRight ((diagramExtension r).obj M) ⋙ PresheafOfModulesOfCommRing.restrictScalars l

instance diagramCoefficientKernel_additive (M : PresheafOfModulesOfCommRing.{u} R) :
    (diagramCoefficientKernel l r M).Additive := by
  dsimp [diagramCoefficientKernel]
  infer_instance

/-- The projection isomorphism at a chart of the diagram. -/
abbrev chartDiagonal (M N : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ) :=
  diagonalKernelIso (l.app U).hom (r.app U).hom (μ.app U).hom
    (congrArg CommRingCat.Hom.hom (NatTrans.congr_app hl U))
    (congrArg CommRingCat.Hom.hom (NatTrans.congr_app hr U)) (M.obj U) (N.obj U)

private abbrev insertUnit (M N : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ)
    (n : N.obj U) (m : M.obj U) :
    ((diagramCoefficientKernel l r M).obj ((PresheafOfModulesOfCommRing.restrictScalars μ).obj N)).obj U :=
  (show (ModuleCat.restrictScalars (μ.app U).hom).obj (N.obj U) from n) ⊗ₜ[E.obj U]
    unitTensor r M U m

private lemma chartDiagonal_inv (M N : PresheafOfModulesOfCommRing.{u} R) (U : Cᵒᵖ)
    (n : N.obj U) (m : M.obj U) :
    (chartDiagonal l r μ hl hr M N U).inv (n ⊗ₜ[R.obj U] m) =
      insertUnit l r μ M N U n m :=
  diagonalKernelIso_inv_tmul ..

private lemma insertUnit_res (M N : PresheafOfModulesOfCommRing.{u} R) {U V : Cᵒᵖ}
    (g : U ⟶ V) (n : N.obj U) (m : M.obj U) :
    ((diagramCoefficientKernel l r M).obj ((PresheafOfModulesOfCommRing.restrictScalars μ).obj N)).map g
        (insertUnit l r μ M N U n m) =
      insertUnit l r μ M N V (N.map g n) (M.map g m) := by
  exact congrArg (fun x : (ModuleCat.extendScalars (r.app V).hom).obj (M.obj V) =>
    (show (ModuleCat.restrictScalars (μ.app V).hom).obj (N.obj V) from N.map g n) ⊗ₜ[E.obj V] x)
    (transition_unit r M g m)

/-- Restrictions along arbitrary chart maps preserve the projection
formula on the diagonal. The coefficient need not be flat. -/
def diagramDiagonalKernelIso (M N : PresheafOfModulesOfCommRing.{u} R) :
    (diagramCoefficientKernel l r M).obj ((PresheafOfModulesOfCommRing.restrictScalars μ).obj N) ≅ N ⊗ M :=
  (PresheafOfModules.isoMk (fun U => (chartDiagonal l r μ hl hr M N U).symm) (fun {U V} g => by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro n m
    exact (chartDiagonal_inv l r μ hl hr M N V (N.map g n) (M.map g m)).trans
      (((insertUnit_res l r μ M N g n m).symm).trans
        (congrArg (fun z => ((diagramCoefficientKernel l r M).obj
          ((PresheafOfModulesOfCommRing.restrictScalars μ).obj N)).map g z)
          (chartDiagonal_inv l r μ hl hr M N U n m).symm)))).symm

/-- The diagonal identification is natural in the kernel on the reduced
diagonal. This is needed for its use on differentials, not merely on
the terms of a resolution. -/
def diagramDiagonalKernelNatIso (M : PresheafOfModulesOfCommRing.{u} R) :
    PresheafOfModulesOfCommRing.restrictScalars μ ⋙ diagramCoefficientKernel l r M ≅ tensorRight M :=
  (NatIso.ofComponents (fun N => (diagramDiagonalKernelIso l r μ hl hr M N).symm)
    (fun {N N'} t => by
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro n m
      exact (chartDiagonal_inv l r μ hl hr M N' U (t.app U n) m).trans
        (congrArg (fun z => ((diagramCoefficientKernel l r M).map
          ((PresheafOfModulesOfCommRing.restrictScalars μ).map t)).app U z)
          (chartDiagonal_inv l r μ hl hr M N U n m).symm))).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
