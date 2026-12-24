module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahLocalBaseLinearity
public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahPrincipalSequenceNaturality
public import TruthMines.Core.Geometry.Hodge.HKR.ScalarPrincipalPartsCoordinates

/-! # First principal parts represent ordinary first differential operators
For a separated scheme over an affine base the principal parts functor uses
the right map into the genuine first diagonal neighborhood to pull back the
source module, and the left map to act on the result. Its universal operator
is the image of the identity, and postcomposition is composition of the
actual additive maps on all open sets. For a smooth morphism we also
identify the kernel with the ordinary sheaf tensor of relative one-forms.
References: Stacks Project, Modules on Sites, first-order differential
operators and finite-order differential operators (Tags 0G3S and 0G3V).
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [IsSeparated f]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev chartLift {E F : X.Modules} (G : (geometricLeftJets f).obj E ⟶ F) :=
  (ordinaryCoefficientSectionAdj X).homEquiv
    ((basisPrincipalParts f).obj ((ordinaryChartSections X).obj E)) F
    ((sheafPrincipalPartsGeometry f E).hom ≫ G)

private theorem operatorOnAffine {E F : X.Modules} (G : (geometricLeftJets f).obj E ⟶ F)
    (U : X.AffineZariskiSite) (m : E.val.obj (op U.toOpens)) :
    additiveValue ((ordinaryJetOperatorEquiv f E F) G).map U.toOpens m =
      (chartLift f G).app (op U) (basisUniversalJet f _ U m) := by
  let h := ((sheafPrincipalPartsGeometry f E).symm.homCongr (Iso.refl F)) G
  let D := (sheafFirstJetHomEquiv f E F) h
  change (globalOperatorAddMap f E F D).hom.app (op U.toOpens) m = _
  rw [globalOperatorAddMap_affine]
  change moduleOperatorValue _ _ _ (chartFirstOperator f _ _ U
    (((ordinaryCoefficientSectionAdj X).homEquiv _ _ h).app (op U))) m = _
  rw [chartFirstOperator_value]
  have eh : h = (sheafPrincipalPartsGeometry f E).hom ≫ G := by
    simp [h, Iso.homCongr_apply]
  rw [eh]

/-- Naturality is composition of underlying sheaf maps, not a transported
operation on a surrogate type of operators. -/
theorem ordinaryJetOperatorEquiv_natural {E F T : X.Modules}
    (G : (geometricLeftJets f).obj E ⟶ F) (g : F ⟶ T) :
    ((ordinaryJetOperatorEquiv f E T) (G ≫ g)).map =
      ((ordinaryJetOperatorEquiv f E F) G).map ≫ (SheafOfModules.toSheaf X.ringCatSheaf).map g := by
  apply (affineAdditiveEquiv (X := X)).inverse.map_injective
  apply (fullyFaithfulSheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  ext m
  change additiveValue _ U.unop.toOpens m = g.val.app (op U.unop.toOpens)
    (additiveValue ((ordinaryJetOperatorEquiv f E F) G).map U.unop.toOpens m)
  rw [operatorOnAffine, operatorOnAffine]
  have h : chartLift f (G ≫ g) = chartLift f G ≫ (ordinaryChartSections X).map g := by
    unfold chartLift
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right]
  rw [h]
  rfl

/-- The distinguished differential operator d¹ is the image of the identity
on the genuine principal parts, hence is a single additive sheaf morphism. -/
def universalFirstOperator (E : X.Modules) :
    OrdinaryFirstOperator f E ((geometricLeftJets f).obj E) :=
  ordinaryJetOperatorEquiv f E _ (𝟙 _)

/-- Every ordinary first-order operator factors uniquely through the
geometric universal one, by a linear sheaf morphism. -/
theorem existsUnique_firstPrincipalLift {E F : X.Modules} (D : OrdinaryFirstOperator f E F) :
    ∃! G : (geometricLeftJets f).obj E ⟶ F,
      (universalFirstOperator f E).map ≫ (SheafOfModules.toSheaf X.ringCatSheaf).map G = D.map := by
  have hn (G : (geometricLeftJets f).obj E ⟶ F) :
      (universalFirstOperator f E).map ≫ (SheafOfModules.toSheaf X.ringCatSheaf).map G =
        ((ordinaryJetOperatorEquiv f E F) G).map := by
    simpa only [Category.id_comp, universalFirstOperator] using
      (ordinaryJetOperatorEquiv_natural f (𝟙 ((geometricLeftJets f).obj E)) G).symm
  refine ⟨(ordinaryJetOperatorEquiv f E F).symm D, ?_, ?_⟩
  · rw [hn, Equiv.apply_symm_apply]
  · intro G h
    apply (ordinaryJetOperatorEquiv f E F).injective
    rw [Equiv.apply_symm_apply]
    rw [hn] at h
    have extMap {P Q : OrdinaryFirstOperator f E F} (e : P.map = Q.map) : P = Q := by
      cases P; cases Q; cases e; rfl
    exact extMap h

/-- Functorial source-coefficient sequence before changing endpoint
coordinates to Ω¹ ⊗ E and E. -/
abbrev sheafPrincipalSequenceFunctor :=
  ordinaryChartSections X ⋙ functorialSitePrincipalSequence f ⋙
    (PresheafOfModulesOfCommRing.restrictScalars.{u} (siteEnvelopeLeft f)).mapShortComplex ⋙
    (ordinaryModuleSheafification X).mapShortComplex

/-- The morphism between the displayed classical sequences on coefficients. -/
def ordinaryPrincipalSequenceMap [Smooth f] {E F : X.Modules} (g : E ⟶ F) :
    ordinaryPrincipalSequence f E ⟶ ordinaryPrincipalSequence f F :=
  (ordinaryPrincipalSequenceIso f E).inv ≫ (sheafPrincipalSequenceFunctor f).map g ≫
    (ordinaryPrincipalSequenceIso f F).hom

/-- The smooth-case sequence, written with the genuine left jet functor as
its middle object. -/
def geometricFirstSequence [Smooth f] (E : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (sheafPrincipalInclusion f E ≫ (sheafPrincipalPartsGeometry f E).hom)
    ((sheafPrincipalPartsGeometry f E).inv ≫ sheafPrincipalReduction f E) (by
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact (ordinaryPrincipalSequence f E).zero)

def geometricFirstSequenceIso [Smooth f] (E : X.Modules) :
    ordinaryPrincipalSequence f E ≅ geometricFirstSequence f E :=
  ShortComplex.isoMk (Iso.refl _) (sheafPrincipalPartsGeometry f E) (Iso.refl _)
    (by change 𝟙 _ ≫ _ = _; rw [Category.id_comp])
    (by change _ ≫ _ ≫ _ = _ ≫ 𝟙 _; rw [Iso.hom_inv_id_assoc, Category.comp_id])

/-- Both endpoint objects are the usual sheaves and the exact middle term is
the two-projection geometric jet; flatness of the coefficient is not needed. -/
theorem geometricFirstSequence_shortExact [Smooth f] (E : X.Modules) :
    (geometricFirstSequence f E).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (geometricFirstSequenceIso f E)).mp
    (ordinaryPrincipalSequence_shortExact f E)

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
