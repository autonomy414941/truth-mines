module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricDerivedCoefficientChange

/-! # The global all-coefficient derived diagonal comparison

The source is Ext on the geometric square of schemes. The target is Hom
from the genuine zero-differential graded exterior complex on the ordinary
scheme. No local-to-global spectral sequence degeneration is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR
universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] HasDerivedCategory.standard

private def injectiveDerivedSingleIso {C : Type u} [Category.{v} C] [Abelian C] {M : C}
    (I : InjectiveResolution M) :
    Q.obj I.cochainComplex ≅ (DerivedCategory.singleFunctor C 0).obj M :=
  (asIso (Q.map I.ι')).symm ≪≫ (singleFunctorIsoCompQ C 0).symm.app M

variable {X S : Scheme.{u}} (f : X ⟶ S)

private def geometricResolutionUnitIso (P : siteEnvelopeResolution f) :
    Q.obj (((geometricEnvelopeSheafification f).mapHomologicalComplex (.up ℤ)).obj P.cochainComplex) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((envelopeRestriction f).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  let L := geometricEnvelopeSheafification f
  let T := (diagramBimoduleAugmented (siteChartDiagram f)).right
  have : QuasiIso ((L.mapHomologicalComplex (.up ℤ)).map P.π') :=
    quasiIso_map_of_preservesHomology P.π' L
  exact asIso (Q.map ((L.mapHomologicalComplex (.up ℤ)).map P.π')) ≪≫
    Q.mapIso ((singleMapHomologicalComplex L (.up ℤ) 0).app T) ≪≫
    (singleFunctorIsoCompQ _ 0).symm.app (L.obj T) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (sheafifiedDiagonalAugmentationIso f)

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

private def geometricResolutionExteriorIso (P : siteEnvelopeResolution f) :
    Q.obj (((diagonalCoefficientExtension f).mapHomologicalComplex (.up ℤ)).obj P.cochainComplex) ≅
      Q.obj (ordinaryExteriorCochain f) := by
  let L := diagonalCoefficientExtension f
  have h := projectiveResolutionToOrdinaryExterior f P
  let g := h.choose
  have hg := h.choose_spec.2
  let v := ((ordinaryModuleSheafification X).mapHomologicalComplex (.down ℕ)).map
    ((extendSiteDiagonal f).map g ≫ (siteScalarBarChainIso f).hom) ≫ ordinarySignedBarHKR f
  have : QuasiIso v := hg
  let e := ComplexShape.embeddingDownNat
  exact Q.mapIso (ResolvedCap.mapExtendIso L e P.complex) ≪≫ asIso (Q.map (extendMap v e))

set_option maxHeartbeats 1000000 in
/-- Global cohomological HKR before evaluation of the exterior summands:
arbitrary sheaf coefficients, every cohomological degree, on the actual
separated geometric square. The resolution chosen for calculation is not a
hypothesis or an alternative definition of either side. -/
@[no_expose] def geometricDiagonalExtToDerivedExterior (R : CommRingCat.{u}) (eS : Spec R ≅ S)
    [IsSeparated f] (M : X.Modules) (i : ℕ) :
    diagonalHochschildExt f M i ≃+ ShiftedHom (Q.obj (ordinaryExteriorCochain f))
      ((DerivedCategory.singleFunctor X.Modules 0).obj M) (i : ℤ) := by
  let E := siteTensorEnvelope f ⋙ forget₂ CommRingCat RingCat
  have := modulePresheaf_enoughProjectives E
  let P := ProjectiveResolution.of (diagramBimoduleAugmented (siteChartDiagram f)).right
  let J := InjectiveResolution.of ((envelopeRestriction f).obj M)
  let I := InjectiveResolution.of M
  have : J.cochainComplex.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (J.cocomplex.extend ComplexShape.embeddingUpNat))
  have : I.cochainComplex.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (I.cocomplex.extend ComplexShape.embeddingUpNat))
  let n := (i : ℤ)
  let Z := P.cochainComplex
  let L := geometricEnvelopeSheafification f
  let G := geometricEnvelopeSections f
  let V := diagonalCoefficientExtension f
  let W := diagonalCoefficientSections f
  let c := ComplexShape.up ℤ
  let O := SheafOfModules.unit X.ringCatSheaf
  let hJ := resolvedCoefficientHomAddEquiv ((L.mapHomologicalComplex c).obj Z) J.cochainComplex n
    (Or.inr inferInstance)
  let hP := resolvedCoefficientHomAddEquiv Z ((G.mapHomologicalComplex c).obj J.cochainComplex) n
    (Or.inl inferInstance)
  let hP' := resolvedCoefficientHomAddEquiv Z ((W.mapHomologicalComplex c).obj I.cochainComplex) n
    (Or.inl inferInstance)
  let hI := resolvedCoefficientHomAddEquiv ((V.mapHomologicalComplex c).obj Z) I.cochainComplex n
    (Or.inr inferInstance)
  let hC := derivedCoefficientSectionIso f (Fact.out : IsField (baseGlobalSections S)) M I J
  let hD := geometricDiagonalExtOverEnvelope R eS f O M i
  exact hD.trans <| Abelian.Ext.homAddEquiv.trans <|
    (Linear.homCongr ℤ (geometricResolutionUnitIso f P).symm
      ((shiftFunctor _ n).mapIso (injectiveDerivedSingleIso J).symm)).toAddEquiv.trans <|
    hJ.symm.trans <| (adjointHomCohomology (geometricEnvelopeSheafificationAdj f) Z J.cochainComplex n).trans <|
    hP.trans <| (Linear.homCongr ℤ (Iso.refl (Q.obj Z)) ((shiftFunctor _ n).mapIso hC)).toAddEquiv.trans <|
    hP'.symm.trans <| (adjointHomCohomology (diagonalCoefficientAdj f) Z I.cochainComplex n).symm.trans <|
    hI.trans <| (Linear.homCongr ℤ (geometricResolutionExteriorIso f P)
      ((shiftFunctor _ n).mapIso (injectiveDerivedSingleIso I))).toAddEquiv

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
