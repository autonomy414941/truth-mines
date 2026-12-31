module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoefficientActionNaturality
public import Mathlib.Algebra.Homology.Bifunctor

/-! # The Hochschild characteristic map on total complexes of coefficients

Naturality is used twice, for the differential of the coefficient and
the differential of the kernel. Totalization adds the Koszul sign. -/
@[expose] public noncomputable section
open CategoryTheory Opposite MonoidalCategory HomologicalComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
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

/-- The two-ended diagonal unit, natural in both complex variables. -/
def coefficientDoubleUnit {I₁ I₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (P : HomologicalComplex (PresheafOfModulesOfCommRing.{u} E) c₁)
    (M : HomologicalComplex (PresheafOfModulesOfCommRing.{u} R) c₂) :
    (((coefficientActionBifunctor l r).flip.mapBifunctorHomologicalComplex c₁ c₂).obj P).obj M ⟶
      (((reducedActionBifunctor μ).flip.mapBifunctorHomologicalComplex c₁ c₂).obj P).obj M :=
  HomologicalComplex₂.homMk
    (fun i => (coefficientDiagonalUnit l r μ hl hr (M.X i.2)).app (P.X i.1))
    (fun i i' j _ => ((coefficientDiagonalUnit l r μ hl hr (M.X j)).naturality (P.d i i')).symm)
    (fun i j j' _ => (coefficientDiagonalUnit_natural_coefficient l r μ hl hr (M.d j j') (P.X i)).symm)

/-- Kernel first, coefficient second: totalization supplies the Koszul sign. -/
def coefficientTotalUnit {I₁ I₂ J : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]
    (P : HomologicalComplex (PresheafOfModulesOfCommRing.{u} E) c₁)
    (M : HomologicalComplex (PresheafOfModulesOfCommRing.{u} R) c₂)
    [HasMapBifunctor P M (coefficientActionBifunctor l r).flip c]
    [HasMapBifunctor P M (reducedActionBifunctor μ).flip c] :
    mapBifunctor P M (coefficientActionBifunctor l r).flip c ⟶
      mapBifunctor P M (reducedActionBifunctor μ).flip c :=
  HomologicalComplex₂.total.map (coefficientDoubleUnit l r μ hl hr P M) c

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
