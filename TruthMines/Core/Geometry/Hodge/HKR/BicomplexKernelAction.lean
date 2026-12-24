module

public import TruthMines.Core.Geometry.Hodge.HKR.CoefficientActionNaturality
public import Mathlib.Algebra.Homology.Bifunctor

/-! # The Hochschild characteristic map on total complexes of coefficients

Naturality is used twice, for the differential of the coefficient and
the differential of the kernel. Totalization adds the Koszul sign. -/
@[expose] public noncomputable section
open CategoryTheory Opposite MonoidalCategory HomologicalComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR
universe u
variable {C : Type u} [Category.{u} C]
variable {R E : Cᵒᵖ ⥤ CommRingCat.{u}} (l r : R ⟶ E) (μ : E ⟶ R)
variable (hl : l ≫ μ = 𝟙 R) (hr : r ≫ μ = 𝟙 R)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Coefficient first, scalar-changed Hochschild kernel second. -/
def reducedActionBifunctor :
    PresheafOfModulesOfCommRing.{u} R ⥤
      PresheafOfModulesOfCommRing.{u} E ⥤ PresheafOfModulesOfCommRing.{u} R :=
  (curriedTensor _).flip ⋙ (Functor.whiskeringLeft _ _ _).obj (diagramExtension μ)

instance : (coefficientActionBifunctor l r).PreservesZeroMorphisms where
  map_zero X Y := by
    apply NatTrans.ext
    funext P
    change (PresheafOfModulesOfCommRing.restrictScalars l).map
      ((tensorLeft P).map ((diagramExtension r).map (0 : X ⟶ Y))) = 0
    rw [Functor.map_zero, Functor.map_zero, Functor.map_zero]

instance (M : PresheafOfModulesOfCommRing.{u} R) :
    ((coefficientActionBifunctor l r).obj M).PreservesZeroMorphisms :=
  inferInstanceAs (diagramCoefficientKernel l r M).PreservesZeroMorphisms

instance : (reducedActionBifunctor μ).PreservesZeroMorphisms where
  map_zero X Y := by
    apply NatTrans.ext
    funext P
    change (tensorLeft ((diagramExtension μ).obj P)).map (0 : X ⟶ Y) = 0
    exact (tensorLeft ((diagramExtension μ).obj P)).map_zero X Y

instance (M : PresheafOfModulesOfCommRing.{u} R) :
    ((reducedActionBifunctor μ).obj M).PreservesZeroMorphisms :=
  inferInstanceAs (diagramExtension μ ⋙ tensorRight M).PreservesZeroMorphisms

/-- Even before boundedness/flatness is needed for a derived roof, the
independent Hochschild action is a map of genuine total complexes for
arbitrary complexes of coefficient presheaves and arbitrary kernels. -/
def coefficientTotalUnit {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]
    (M : HomologicalComplex (PresheafOfModulesOfCommRing.{u} R) c₁)
    (P : HomologicalComplex (PresheafOfModulesOfCommRing.{u} E) c₂)
    [HasMapBifunctor M P (coefficientActionBifunctor l r) c]
    [HasMapBifunctor M P (reducedActionBifunctor μ) c] :
    mapBifunctor M P (coefficientActionBifunctor l r) c ⟶ mapBifunctor M P (reducedActionBifunctor μ) c :=
  HomologicalComplex₂.total.map (HomologicalComplex₂.homMk
    (K := ((((coefficientActionBifunctor l r).mapBifunctorHomologicalComplex c₁ c₂).obj M).obj P))
    (L := ((((reducedActionBifunctor μ).mapBifunctorHomologicalComplex c₁ c₂).obj M).obj P))
    (fun i => (coefficientDiagonalUnit l r μ hl hr (M.X i.1)).app (P.X i.2))
    (fun i i' j _ => (coefficientDiagonalUnit_natural_coefficient l r μ hl hr (M.d i i') (P.X j)).symm)
    (fun i j j' _ => ((coefficientDiagonalUnit l r μ hl hr (M.X i)).naturality (P.d j j')).symm)) c

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
