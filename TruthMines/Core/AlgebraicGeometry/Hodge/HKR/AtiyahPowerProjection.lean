module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahCanonicalFirstPower
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahExactTransport
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahPowerOnResolution
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahProjectionOnResolution
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahResolvedComparison

/-! # Global normalized Atiyah powers under geometric HKR
Normalize by the exterior factorial exactly once. The sign is the one
induced by the connecting triangle and the change from homological to
negative cohomological degrees, not a postulated normalization of Ext.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]
  [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

/-- The signed component of the native jet power and that of the ordinary
exterior projection have exactly the same adjoint on the original site. -/
theorem chosenPower_adjoints (P : siteEnvelopeResolution f) (n : ℕ) :
    (geometricEnvelopeSheafificationAdj f).homEquiv _ _ (chosenPowerComponent f P n) ≫
        (geometricCoefficientSectionsIso f).hom.app (ordinaryForms f n) =
      (diagonalCoefficientAdj f).homEquiv _ _ (jetSign n • chosenExteriorComponent f P n) := by
  let c := (projectiveResolutionToOrdinaryExterior f P).choose
  let z := c.f n ≫ siteNormalizedBarForm f n
  let k := (P.cochainComplexXIso (-(n : ℤ)) n rfl).hom
  let b := diagramExtensionAdjunction (siteFoldRings f)
  have h := exteriorEndpoint_adjoints f n (k ≫ z)
  have hd : (ordinaryModuleSheafification X).map ((b.homEquiv _ _).symm (k ≫ z)) ≫
      (ordinarySignedExteriorTermIso f n).hom = chosenExteriorComponent f P n := by
    rw [b.homEquiv_naturality_left_symm, Functor.map_comp]
    simp only [chosenExteriorComponent, comparisonToOrdinaryExterior_component, Category.assoc]
    rfl
  rw [hd] at h
  let a := geometricEnvelopeSheafificationAdj f
  let d := diagonalCoefficientAdj f
  let m := (geometricEnvelopeSheafification f).map (k ≫ z) ≫ (envelopeExteriorEndpointIso f n).hom
  have hm : chosenPowerComponent f P n = jetSign n • m := by
    simp only [chosenPowerComponent, m, k, z, c, Linear.comp_units_smul, Functor.map_units_smul,
      Linear.units_smul_comp]
  rw [hm]
  rcases Int.units_eq_one_or (jetSign n) with hs | hs
  · simpa only [hs, one_smul] using h
  · simp only [hs, Units.neg_smul, one_smul]
    change (a.homAddEquiv _ _) (-m) ≫ _ = (d.homAddEquiv _ _) (-chosenExteriorComponent f P n)
    rw [map_neg, map_neg, Preadditive.neg_comp]
    exact congrArg Neg.neg h

set_option maxHeartbeats 2200000 in
/-- **Global normalized jet powers under HKR.** On the geometric square
of a separated smooth scheme over an affine characteristic-zero field,
the independently defined n-fold jet extension has, in every degree,
the derived projection to ordinary exterior forms, with the shift sign
dictated by the Yoneda convention. This asserts equality of derived
arrows, not only equality of their restrictions to affine open sets. -/
theorem geometricNormalizedPower_hkr [IsSeparated f] (R : CommRingCat.{u}) (eS : Spec R ≅ S) (n : ℕ) :
    geometricDiagonalExtToDerivedExterior f R eS (ordinaryForms f n) n (geometricNormalizedPower f n) =
      jetSign n • derivedExteriorProjection f n := by
  apply geometricDiagonalExtToDerivedExterior_eq_of_resolutions
  intro P I J _ _
  obtain ⟨hz, hu⟩ := envelopePower_onResolution f P n
  obtain ⟨hw, he⟩ := exteriorProjection_onResolution f P n
  let V := chosenExteriorComponent f P n
  let W := ((diagonalCoefficientExtension f).mapHomologicalComplex (.up ℤ)).obj P.cochainComplex
  have hw' : W.d (-(n : ℤ)-1) (-(n : ℤ)) ≫ (jetSign n • V) = 0 := by
    rw [Linear.comp_units_smul, hw, smul_zero]
  let z := Cocycle.toSingleMk (K := ((geometricEnvelopeSheafification f).mapHomologicalComplex _).obj P.cochainComplex)
    (chosenPowerComponent f P n) (neg_add_cancel _) (-(n : ℤ)-1) (by omega) hz
  let w := Cocycle.toSingleMk (K := W) (jetSign n • V) (neg_add_cancel _) (-(n : ℤ)-1) (by omega) hw'
  have ht := transposedOriginals_of_singleSquare f (ordinaryForms f n) P.cochainComplex
    (neg_add_cancel (n : ℤ)) (by omega : -(n : ℤ)-1+1= -(n : ℤ)) _ _ hz hw' (chosenPower_adjoints f P n)
  have h := resolvedComparisons_onCompatibleOriginals f Fact.out (ordinaryForms f n)
    P.cochainComplex I J z w ht
  have hI : (geometricResolutionExteriorIso f P).hom ≫ (jetSign n • derivedExteriorProjection f n) ≫
        (injectiveDerivedSingleIso I).inv⟦(n : ℤ)⟧' =
      ShiftedHom.map (Cocycle.equivHomShift.symm w) Q ≫ (Q.map I.ι')⟦(n : ℤ)⟧' := by
    rw [← Category.assoc, Linear.comp_units_smul, he]
    simp only [injectiveDerivedSingleIso, Iso.trans_inv, Iso.symm_inv, Iso.app_inv, asIso_hom,
      singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
      Functor.map_id, Category.comp_id]
    have hid := (CategoryTheory.shiftFunctor (DerivedCategory X.Modules) (n : ℤ)).map_id
      ((DerivedCategory.singleFunctor X.Modules 0).obj (ordinaryForms f n))
    have hj : 𝟙 ((CategoryTheory.shiftFunctor (DerivedCategory X.Modules) (n : ℤ)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (ordinaryForms f n))) ≫
        (Q.map I.ι')⟦(n : ℤ)⟧' = (Q.map I.ι')⟦(n : ℤ)⟧' := Category.id_comp _
    rcases Int.units_eq_one_or (jetSign n) with hs | hs
    · simp [w, hs, V, hid, hj]
      rfl
    · have hn := Cocycle.toSingleMk_neg (K := W) (chosenExteriorComponent f P n) (neg_add_cancel (n : ℤ))
        (-(n : ℤ)-1) (by omega) hw
      simp [w, hs, V, hn, hid, hj, ShiftedHom.map]
      rfl
  rw [geometricNormalizedPower_overEnvelope, hu, hI]
  simpa only [injectiveDerivedSingleIso, Iso.trans_inv, Iso.symm_inv, Iso.app_inv, asIso_hom,
    singleFunctorIsoCompQ, Iso.refl_hom, NatTrans.id_app, Category.id_comp] using h

/-- The same comparison on iterated second-endpoint jets, using the
intrinsic modules on the geometric fiber square. -/
theorem squareOrderedJetPower_hkr [IsSeparated f] (R : CommRingCat.{u}) (eS : Spec R ≅ S) (n : ℕ) :
    geometricDiagonalExtToDerivedExterior f R eS (ordinaryForms f n) n
      ((squareOrderedJetPower f n).comp (Ext.mk₀ (squareJetExteriorNormalization f n)) (add_zero n)) =
      ((-1 : ℤˣ) ^ (n*(n+1)/2)) • derivedExteriorProjection f n := by
  rw [squareOrderedJetPower_normalization, geometricNormalizedPower_hkr, jetSign_closed]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
