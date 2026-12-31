module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahExteriorEndpoint

/-! # The actual exterior projection on the chosen geometric resolution -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
  [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

/-- The very same comparison chosen by geometric HKR, now before passing
to the derived category. -/
def chosenExteriorComparison (P : siteEnvelopeResolution f) :
    ((diagonalCoefficientExtension f).mapHomologicalComplex (.up ℤ)).obj P.cochainComplex ⟶
      ordinaryExteriorCochain f :=
  (ResolvedCap.mapExtendIso (diagonalCoefficientExtension f) ComplexShape.embeddingDownNat P.complex).hom ≫
    extendMap (comparisonToOrdinaryExterior f P (projectiveResolutionToOrdinaryExterior f P).choose)
      ComplexShape.embeddingDownNat

theorem chosenExteriorComparison_map (P : siteEnvelopeResolution f) :
    (geometricResolutionExteriorIso f P).hom = Q.map (chosenExteriorComparison f P) := by
  change Q.map _ ≫ Q.map _ = Q.map (_ ≫ _)
  rw [Q.map_comp]
  rfl

def chosenExteriorComponent (P : siteEnvelopeResolution f) (n : ℕ) :=
  (diagonalCoefficientExtension f).map (P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫
    (comparisonToOrdinaryExterior f P (projectiveResolutionToOrdinaryExterior f P).choose).f n ≫
    (ordinarySignedExteriorTermIso f n).hom

theorem chosenExteriorComparison_at (P : siteEnvelopeResolution f) (n : ℕ) :
    (chosenExteriorComparison f P).f (-(n : ℤ)) ≫ (ordinaryExteriorCoordinate f n).hom =
      chosenExteriorComponent f P n := by
  simp only [chosenExteriorComparison, HomologicalComplex.comp_f, Category.assoc,
    extendMap_exteriorCoordinate, ResolvedCap.mapExtendIso_at _ ComplexShape.embeddingDownNat
      P.complex (i := n) (i' := -(n : ℤ)) rfl, Functor.mapIso_hom, Iso.inv_hom_id_assoc]
  rfl

/-- After passage to the common source, the genuine exterior projection
is represented by the independently computed chosen component, before
applying any target resolution. -/
theorem exteriorProjection_onResolution (P : siteEnvelopeResolution f) (n : ℕ) :
    ∃ hc, (geometricResolutionExteriorIso f P).hom ≫ derivedExteriorProjection f n =
      ShiftedHom.map (Cocycle.equivHomShift.symm (Cocycle.toSingleMk
        (K := ((diagonalCoefficientExtension f).mapHomologicalComplex _).obj P.cochainComplex)
        (chosenExteriorComponent f P n) (neg_add_cancel _) (-(n : ℤ)-1) (by omega) hc)) Q ≫
        ((singleFunctorIsoCompQ X.Modules 0).symm.app (ordinaryForms f n)).hom⟦(n : ℤ)⟧' := by
  let g := chosenExteriorComparison f P
  let v := (ordinaryExteriorCoordinate f n).hom
  have hv : (ordinaryExteriorCochain f).d (-(n : ℤ)-1) (-(n : ℤ)) ≫ v = 0 := by
    rw [ordinaryExteriorCochain_d, zero_comp]
  have h := Cocycle.toSingleMk_precomp v (neg_add_cancel (n : ℤ)) (-(n : ℤ)-1) (by omega) hv g
  dsimp only [v, g] at h
  simp only [chosenExteriorComparison_at] at h
  have hc : (((diagonalCoefficientExtension f).mapHomologicalComplex _).obj P.cochainComplex).d
      (-(n : ℤ)-1) (-(n : ℤ)) ≫ chosenExteriorComponent f P n = 0 := by
    rw [← chosenExteriorComparison_at]
    change _ ≫ g.f (-(n : ℤ)) ≫ v = _
    rw [← Category.assoc, ← g.comm, Category.assoc, hv, comp_zero]
  refine ⟨hc, ?_⟩
  rw [chosenExteriorComparison_map, derivedExteriorProjection, ← Category.assoc]
  apply congrArg (fun t => t ≫ _)
  change Q.map g ≫ (Q.map _ ≫ _) = Q.map _ ≫ _
  rw [← Q.map_comp_assoc, ← Cocycle.equivHomShift_symm_precomp]
  exact congrArg (fun z => Q.map (Cocycle.equivHomShift.symm z) ≫ _) h.symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
