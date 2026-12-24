module

public import TruthMines.Core.Geometry.Hodge.HKR.DerivedCoefficientSectionNaturality
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricExtCoefficientNaturality
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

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

def injectiveDerivedSingleIso {C : Type u} [Category.{v} C] [Abelian C] {M : C}
    (I : InjectiveResolution M) :
    Q.obj I.cochainComplex ≅ (DerivedCategory.singleFunctor C 0).obj M :=
  (asIso (Q.map I.ι')).symm ≪≫ (singleFunctorIsoCompQ C 0).symm.app M

private theorem injectiveDerivedSingleIso_natural {C : Type u} [Category.{v} C] [Abelian C]
    {M N : C} {k : M ⟶ N} {I : InjectiveResolution M} {J : InjectiveResolution N}
    (φ : I.Hom J k) :
    CommSq (Q.map φ.hom') (injectiveDerivedSingleIso I).hom (injectiveDerivedSingleIso J).hom
      ((DerivedCategory.singleFunctor C 0).map k) := by
  let S := CochainComplex.singleFunctor C 0
  let e := (singleFunctorIsoCompQ C 0).symm
  have p : CommSq (Q.map (S.map k)) (asIso (Q.map I.ι')).hom (asIso (Q.map J.ι')).hom
      (Q.map φ.hom') := Q.map_commSq ⟨φ.ι'_comp_hom'.symm⟩
  exact p.vert_inv.vert_comp (show CommSq _ _ _ _ from ⟨e.hom.naturality k⟩)

private theorem homCongr_postcomp {C : Type*} [Category* C] [Preadditive C]
    {A A' B B' D D' : C} (a : A ≅ A') (b : B ≅ B') (d : D ≅ D')
    {v : B ⟶ D} {w : B' ⟶ D'} (s : CommSq v b.hom d.hom w) (z : A ⟶ B) :
    (Linear.homCongr ℤ a d).toAddEquiv (z ≫ v) =
      (Linear.homCongr ℤ a b).toAddEquiv z ≫ w := by
  change (a.inv ≫ z ≫ v) ≫ d.hom = ((a.inv ≫ z) ≫ b.hom) ≫ w
  simp only [Category.assoc, s.w]

variable {X S : Scheme.{u}} (f : X ⟶ S)

def geometricResolutionUnitIso (P : siteEnvelopeResolution f) :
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

def geometricResolutionExteriorIso (P : siteEnvelopeResolution f) :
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
  let O := SheafOfModules.unit X.ringCatSheaf
  let hC := derivedCoefficientSectionIso f (Fact.out : IsField (baseGlobalSections S)) M I J
  let hD := geometricDiagonalExtOverEnvelope R eS f O M i
  exact hD.trans <| Abelian.Ext.homAddEquiv.trans <|
    (Linear.homCongr ℤ (geometricResolutionUnitIso f P).symm
      ((shiftFunctor _ n).mapIso (injectiveDerivedSingleIso J).symm)).toAddEquiv.trans <|
    (resolvedAdjointHomEquiv (geometricEnvelopeSheafificationAdj f) Z J.cochainComplex n).trans <|
    (Linear.homCongr ℤ (Iso.refl (Q.obj Z)) ((shiftFunctor _ n).mapIso hC)).toAddEquiv.trans <|
    (resolvedAdjointHomEquiv (diagonalCoefficientAdj f) Z I.cochainComplex n).symm.trans <|
    (Linear.homCongr ℤ (geometricResolutionExteriorIso f P)
      ((shiftFunctor _ n).mapIso (injectiveDerivedSingleIso I))).toAddEquiv

set_option maxHeartbeats 1500000 in
/-- The global exterior comparison is covariant for the genuine geometric
pushforward of every coefficient morphism, in every cohomological degree. -/
theorem geometricDiagonalExtToDerivedExterior_postcomp (R : CommRingCat.{u}) (eS : Spec R ≅ S)
    [IsSeparated f] {M N : X.Modules} (k : M ⟶ N) (i : ℕ) (x : diagonalHochschildExt f M i) :
    geometricDiagonalExtToDerivedExterior f R eS N i
      (x.comp (Abelian.Ext.mk₀ ((diagonalPushforward f).map k)) (add_zero i)) =
    geometricDiagonalExtToDerivedExterior f R eS M i x ≫
      ((DerivedCategory.singleFunctor X.Modules 0).map k)⟦(i : ℤ)⟧' := by
  let F := envelopeRestriction f
  let I := InjectiveResolution.of M
  let I' := InjectiveResolution.of N
  let J := InjectiveResolution.of (F.obj M)
  let J' := InjectiveResolution.of (F.obj N)
  have : I.cochainComplex.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (I.cocomplex.extend ComplexShape.embeddingUpNat))
  have : I'.cochainComplex.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (I'.cocomplex.extend ComplexShape.embeddingUpNat))
  have : J.cochainComplex.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (J.cocomplex.extend ComplexShape.embeddingUpNat))
  have : J'.cochainComplex.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (J'.cocomplex.extend ComplexShape.embeddingUpNat))
  have := modulePresheaf_enoughProjectives (siteTensorEnvelope f ⋙ forget₂ CommRingCat RingCat)
  let u : I.Hom I' k := ⟨InjectiveResolution.desc k I' I,
    InjectiveResolution.desc_commutes_zero k I' I⟩
  let v : J.Hom J' (F.map k) := ⟨InjectiveResolution.desc (F.map k) J' J,
    InjectiveResolution.desc_commutes_zero (F.map k) J' J⟩
  have p₁ := (shiftFunctor _ (i : ℤ)).map_commSq (injectiveDerivedSingleIso_natural v).vert_inv
  have p₂ := (shiftFunctor _ (i : ℤ)).map_commSq (show CommSq _ _ _ _ from
    ⟨derivedCoefficientSectionIso_natural f Fact.out k u v⟩)
  have p₃ := (shiftFunctor _ (i : ℤ)).map_commSq (injectiveDerivedSingleIso_natural u)
  simp only [geometricDiagonalExtToDerivedExterior, AddEquiv.trans_apply,
    Abelian.Ext.homAddEquiv_apply, geometricDiagonalExtOverEnvelope_postcomp,
    ← Abelian.Ext.hom_comp_singleFunctor_map_shift]
  rw [homCongr_postcomp _ ((shiftFunctor _ (i : ℤ)).mapIso (injectiveDerivedSingleIso J).symm)
        ((shiftFunctor _ (i : ℤ)).mapIso (injectiveDerivedSingleIso J').symm) p₁,
    resolvedAdjointHomEquiv_postcomp,
    homCongr_postcomp _ ((shiftFunctor _ (i : ℤ)).mapIso (derivedCoefficientSectionIso f Fact.out M I J))
        ((shiftFunctor _ (i : ℤ)).mapIso (derivedCoefficientSectionIso f Fact.out N I' J')) p₂,
    resolvedAdjointHomEquiv_symm_postcomp,
    homCongr_postcomp _ ((shiftFunctor _ (i : ℤ)).mapIso (injectiveDerivedSingleIso I))
        ((shiftFunctor _ (i : ℤ)).mapIso (injectiveDerivedSingleIso I')) p₃]

set_option maxHeartbeats 1500000 in
/-- Evaluate the existing global HKR isomorphism by a common projective
source resolution and the two (independently chosen) injective coefficient
resolutions. This is an equality criterion, not an alternative HKR map. -/
theorem geometricDiagonalExtToDerivedExterior_eq_of_resolutions (R : CommRingCat.{u})
    (eS : Spec R ≅ S) [IsSeparated f] (M : X.Modules) (i : ℕ)
    (x : diagonalHochschildExt f M i)
    (y : ShiftedHom (Q.obj (ordinaryExteriorCochain f))
      ((DerivedCategory.singleFunctor X.Modules 0).obj M) (i : ℤ))
    (h : ∀ (P : siteEnvelopeResolution f) (I : InjectiveResolution M)
      (J : InjectiveResolution ((envelopeRestriction f).obj M))
      [I.cochainComplex.IsKInjective] [J.cochainComplex.IsKInjective],
      resolvedAdjointHomEquiv (geometricEnvelopeSheafificationAdj f) P.cochainComplex J.cochainComplex (i : ℤ)
          (((geometricResolutionUnitIso f P).hom ≫
            (geometricDiagonalExtOverEnvelope R eS f (SheafOfModules.unit X.ringCatSheaf) M i x).hom) ≫
            (injectiveDerivedSingleIso J).inv⟦(i : ℤ)⟧') ≫
          (derivedCoefficientSectionIso f Fact.out M I J).hom⟦(i : ℤ)⟧' =
        resolvedAdjointHomEquiv (diagonalCoefficientAdj f) P.cochainComplex I.cochainComplex (i : ℤ)
          ((geometricResolutionExteriorIso f P).hom ≫ y ≫ (injectiveDerivedSingleIso I).inv⟦(i : ℤ)⟧')) :
    geometricDiagonalExtToDerivedExterior f R eS M i x = y := by
  have := modulePresheaf_enoughProjectives (siteTensorEnvelope f ⋙ forget₂ CommRingCat RingCat)
  let P := ProjectiveResolution.of (diagramBimoduleAugmented (siteChartDiagram f)).right
  let J := InjectiveResolution.of ((envelopeRestriction f).obj M)
  let I := InjectiveResolution.of M
  have : J.cochainComplex.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (J.cocomplex.extend ComplexShape.embeddingUpNat))
  have : I.cochainComplex.IsKInjective := inferInstanceAs
    (CochainComplex.IsKInjective (I.cocomplex.extend ComplexShape.embeddingUpNat))
  let E := geometricResolutionExteriorIso f P
  let T := (shiftFunctor _ (i : ℤ)).mapIso (injectiveDerivedSingleIso I)
  let U := geometricResolutionUnitIso f P
  let H := derivedCoefficientSectionIso f (Fact.out : IsField (baseGlobalSections S)) M I J
  let B := resolvedAdjointHomEquiv (diagonalCoefficientAdj f) P.cochainComplex I.cochainComplex (i : ℤ)
  let A := resolvedAdjointHomEquiv (geometricEnvelopeSheafificationAdj f) P.cochainComplex J.cochainComplex (i : ℤ)
  let z := (geometricDiagonalExtOverEnvelope R eS f (SheafOfModules.unit X.ringCatSheaf) M i x).hom
  let v := A ((U.hom ≫ z) ≫ (injectiveDerivedSingleIso J).inv⟦(i : ℤ)⟧')
  have h' : v ≫ H.hom⟦(i : ℤ)⟧' = B (E.hom ≫ y ≫ T.inv) := h P I J
  change (E.inv ≫ B.symm ((𝟙 _ ≫ v) ≫ H.hom⟦(i : ℤ)⟧')) ≫ T.hom = y
  rw [Category.id_comp, h', AddEquiv.symm_apply_apply]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
