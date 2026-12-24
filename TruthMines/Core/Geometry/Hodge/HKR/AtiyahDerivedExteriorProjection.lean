module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahSiteExterior
public import TruthMines.Core.Geometry.Hodge.HKR.GeometricDiagonalDerivedHKR
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-! # The genuine derived projection out of the graded exterior sheaves
This fixes the projection independently of the Atiyah extension, using
the actual term in degree minus n. Its pullback to any ordinary signed
bar resolution is the corresponding single-target cocycle. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

def ordinaryExteriorCoordinate (n : ℕ) :
    (ordinaryExteriorCochain f).X (-(n : ℤ)) ≅ ordinaryForms f n :=
  (ordinarySignedExterior f).extendXIso ComplexShape.embeddingDownNat (i := n) (i' := -(n : ℤ)) rfl ≪≫
    ordinarySignedExteriorTermIso f n

/-- The n-th genuine projection before localization. -/
def exteriorProjectionCocycle (n : ℕ) :
    Cocycle (ordinaryExteriorCochain f) ((CochainComplex.singleFunctor X.Modules 0).obj (ordinaryForms f n)) (n : ℤ) :=
  Cocycle.toSingleMk (ordinaryExteriorCoordinate f n).hom (neg_add_cancel _)
    (-(n : ℤ)-1) (by omega) (by rw [ordinaryExteriorCochain_d, zero_comp])

def derivedExteriorProjection (n : ℕ) :
    ShiftedHom (Q.obj (ordinaryExteriorCochain f)) ((DerivedCategory.singleFunctor X.Modules 0).obj (ordinaryForms f n)) (n : ℤ) :=
  ShiftedHom.map (Cocycle.equivHomShift.symm (exteriorProjectionCocycle f n)) Q ≫
    ((singleFunctorIsoCompQ X.Modules 0).symm.app (ordinaryForms f n)).hom⟦(n : ℤ)⟧'

/-- The independent projection evaluated on a comparison into the exterior
complex selects exactly its n-th component with the canonical reindexing. -/
theorem extendMap_exteriorCoordinate {K : ChainComplex X.Modules ℕ}
    (v : K ⟶ ordinarySignedExterior f) (n : ℕ) :
    (extendMap v ComplexShape.embeddingDownNat).f (-(n : ℤ)) ≫ (ordinaryExteriorCoordinate f n).hom =
      (K.extendXIso ComplexShape.embeddingDownNat (i := n) (i' := -(n : ℤ)) rfl).hom ≫ v.f n ≫ (ordinarySignedExteriorTermIso f n).hom := by
  rw [HomologicalComplex.extendMap_f v ComplexShape.embeddingDownNat (i := n) (i' := -(n : ℤ)) rfl]
  simp only [ordinaryExteriorCoordinate, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- The component assertion is an actual cocycle equation, not just an
agreement of induced maps on cohomology sheaves. -/
theorem exteriorProjectionCocycle_precomp {K : ChainComplex X.Modules ℕ}
    (v : K ⟶ ordinarySignedExterior f) (n : ℕ) :
    ∃ hclosed, (exteriorProjectionCocycle f n).precomp (extendMap v ComplexShape.embeddingDownNat) =
      Cocycle.toSingleMk
        ((K.extendXIso ComplexShape.embeddingDownNat (i := n) (i' := -(n : ℤ)) rfl).hom ≫ v.f n ≫
          (ordinarySignedExteriorTermIso f n).hom) (neg_add_cancel (n : ℤ)) (-(n : ℤ)-1) (by omega) hclosed := by
  let g := extendMap v ComplexShape.embeddingDownNat
  let z := (ordinaryExteriorCoordinate f n).hom
  have hz : (ordinaryExteriorCochain f).d (-(n : ℤ)-1) (-(n : ℤ)) ≫ z = 0 := by
    rw [ordinaryExteriorCochain_d, zero_comp]
  have h := Cocycle.toSingleMk_precomp z (neg_add_cancel (n : ℤ)) (-(n : ℤ)-1) (by omega) hz g
  have he := extendMap_exteriorCoordinate f v n
  unfold g z at h
  simp only [he] at h
  exact ⟨_,h.symm⟩

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

/-- The actual comparison map from the global resolution used in geometric
HKR. Its n-th term is not chosen to agree with the extension cocycle. -/
def comparisonToOrdinaryExterior (P : siteEnvelopeResolution f)
    (c : P.complex ⟶ diagramBarComplex (siteChartDiagram f)) :
    ((diagonalCoefficientExtension f).mapHomologicalComplex (.down ℕ)).obj P.complex ⟶ ordinarySignedExterior f :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex (.down ℕ)).map
    ((extendSiteDiagonal f).map c ≫ (siteScalarBarChainIso f).hom) ≫ ordinarySignedBarHKR f

/-- Under the actual scalar-extension adjunction, the cocycle of the
geometric power is the n-th component of this comparison, before deriving.
There is no second antisymmetrization or second division by n!. -/
theorem comparisonToOrdinaryExterior_component (P : siteEnvelopeResolution f)
    (c : P.complex ⟶ diagramBarComplex (siteChartDiagram f)) (n : ℕ) :
    (comparisonToOrdinaryExterior f P c).f n =
      (ordinaryModuleSheafification X).map
        (((diagramExtensionAdjunction (siteFoldRings f)).homEquiv _ _).symm (c.f n ≫ siteNormalizedBarForm f n)) := by
  let F := diagramExtension (siteFoldRings f)
  let a := diagramExtensionAdjunction (siteFoldRings f)
  let q := (siteScalarBarDegreeIso f n).hom ≫ siteSignedComparisonLevel f n
  have h : (a.homEquiv _ _).symm (c.f n ≫ siteNormalizedBarForm f n) = F.map (c.f n) ≫ q := by
    change (a.homEquiv _ _).symm (c.f n ≫ a.homEquiv _ _ q) = _
    apply (a.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_left]
  rw [h]
  change (ordinaryModuleSheafification X).map (F.map (c.f n) ≫ (siteScalarBarDegreeIso f n).hom) ≫
      (ordinaryModuleSheafification X).map (siteSignedComparisonLevel f n) = _
  rw [← Functor.map_comp, Category.assoc]

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
