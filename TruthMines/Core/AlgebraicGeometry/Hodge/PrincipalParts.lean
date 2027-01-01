module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahLocalBaseLinearity
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahPrincipalSequenceNaturality
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ScalarPrincipalPartsCoordinates

/-! # First principal parts represent ordinary first differential operators
For a separated scheme over an affine base the principal parts functor uses
the right map into the genuine first diagonal neighborhood to pull back the
source module, and the left map to act on the result. Its universal operator
is the image of the identity, and postcomposition is composition of the
actual additive maps on all open sets. For a smooth morphism we also
identify the kernel with the ordinary sheaf tensor of relative one-forms.
References: Stacks Project, Sheaves of Modules, first-order differential
operators and finite-order differential operators (Tags 0G3S and 0G3V).
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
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
  rfl

private theorem additiveSheafExt_affine {E F : X.Modules} (p q : moduleAdditiveSheaf E ⟶ moduleAdditiveSheaf F)
    (h : ∀ (V : X.AffineZariskiSite) (m : E.val.obj (op V.toOpens)),
      additiveValue p V.toOpens m = additiveValue q V.toOpens m) : p = q := by
  apply (fullyFaithfulSheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  ext m
  change additiveValue p U.unop m = additiveValue q U.unop m
  apply module_section_ext_affine F U.unop
  intro V i
  exact (ConcreteCategory.congr_hom (p.hom.naturality (homOfLE i).op) m).symm.trans
    ((h V _).trans (ConcreteCategory.congr_hom (q.hom.naturality (homOfLE i).op) m))

/-- Naturality is composition of underlying sheaf maps, not a transported
operation on a surrogate type of operators. -/
theorem ordinaryJetOperatorEquiv_natural {E F T : X.Modules}
    (G : (geometricLeftJets f).obj E ⟶ F) (g : F ⟶ T) :
    ((ordinaryJetOperatorEquiv f E T) (G ≫ g)).map =
      ((ordinaryJetOperatorEquiv f E F) G).map ≫ (SheafOfModules.toSheaf X.ringCatSheaf).map g := by
  apply additiveSheafExt_affine
  intro U m
  change additiveValue ((ordinaryJetOperatorEquiv f E T) (G ≫ g)).map U.toOpens m =
    g.val.app (op U.toOpens) (additiveValue ((ordinaryJetOperatorEquiv f E F) G).map U.toOpens m)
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
  · dsimp only
    rw [hn, Equiv.apply_symm_apply]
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

private theorem sectionCounit_natural {E F : X.Modules} (g : E ⟶ F) :
    (ordinaryModuleSheafification X).map ((ordinaryChartSections X).map g) ≫ (ordinarySectionCounit F).hom =
      (ordinarySectionCounit E).hom ≫ g := by
  let e := ordinaryModuleEquiv X
  change (ordinaryModuleSheafification X).map (e.inverse.map g).val ≫ (ordinaryAlreadySheafIso (e.inverse.obj F)).hom ≫ e.counit.app F =
    ((ordinaryAlreadySheafIso (e.inverse.obj E)).hom ≫ e.counit.app E) ≫ g
  rw [← Category.assoc, ordinaryAlreadySheafIso_naturality (e.inverse.map g)]
  simp only [Category.assoc]
  exact congrArg (fun a => (ordinaryAlreadySheafIso (e.inverse.obj E)).hom ≫ a) (e.counit.naturality g)

/-- On the quotient term this is exactly the original coefficient
morphism, rather than an abstract induced endomorphism. -/
theorem ordinaryPrincipalSequenceMap_quotient [Smooth f] {E F : X.Modules} (g : E ⟶ F) :
    (ordinaryPrincipalSequenceMap f g).τ₃ = g := by
  let B := ordinaryChartSections X
  let L := ordinaryModuleSheafification X
  let T := restrictSiteFold f ⋙ PresheafOfModulesOfCommRing.restrictScalars.{u} (siteEnvelopeLeft f)
  let h := B.map g
  have hf : T.map h ≫ (foldLeftBasisIso f (B.obj F)).hom =
      (foldLeftBasisIso f (B.obj E)).hom ≫ h := by
    apply PresheafOfModules.hom_ext
    intro U
    rfl
  have hn : L.map (T.map h) ≫ (sheafFirstJetQuotientIso f F).hom =
      (sheafFirstJetQuotientIso f E).hom ≫ g := by
    change L.map (T.map h) ≫ L.map (foldLeftBasisIso f _).hom ≫ (ordinarySectionCounit F).hom =
      (L.map (foldLeftBasisIso f _).hom ≫ (ordinarySectionCounit E).hom) ≫ g
    rw [← Category.assoc, ← L.map_comp, hf, L.map_comp, Category.assoc, sectionCounit_natural, Category.assoc]
  change (sheafFirstJetQuotientIso f E).inv ≫ L.map (T.map h) ≫ (sheafFirstJetQuotientIso f F).hom = g
  rw [hn, Iso.inv_hom_id_assoc]

/-- On the middle term it is the functorial right extension of the given
coefficient morphism, with its left action preserved. -/
theorem ordinaryPrincipalSequenceMap_jet [Smooth f] {E F : X.Modules} (g : E ⟶ F) :
    (ordinaryPrincipalSequenceMap f g).τ₂ = (sheafPrincipalParts f).map g := by
  change 𝟙 _ ≫ (sheafPrincipalParts f).map g ≫ 𝟙 _ = _
  simp

private theorem tensorSections_natural {P E F : X.Modules} (g : E ⟶ F) :
    (ordinaryModuleSheafification X).map
        (𝟙 ((ordinaryChartSections X).obj P) ⊗ₘ (ordinaryChartSections X).map g) ≫
      (ordinaryTensorSectionsIso P F).hom =
    (ordinaryTensorSectionsIso P E).hom ≫
      ZariskiHKR.DenseModuleSite.sheafTensorMap X.sheaf (𝟙 P) g := by
  let L := ordinaryModuleSheafification X
  let B := ordinaryChartSections X
  let G := Scheme.AffineZariskiSite.toOpensFunctor X
  let J := Scheme.AffineZariskiSite.grothendieckTopology X
  let t (Y : X.Modules) := ZariskiHKR.DenseModuleSite.tensorUnitOnBasis (J := J) G X.sheaf P Y
  let q := ZariskiHKR.DenseModuleSite.sheafTensorMap X.sheaf (𝟙 P) g
  have hw : (𝟙 (B.obj P) ⊗ₘ B.map g) ≫ t F = t E ≫ B.map q := by
    let R := ZariskiHKR.DenseModuleSite.commModuleRestriction (J := J) G X.sheaf
    have hz := ZariskiHKR.DenseModuleSite.tensorUnitOnBasis_natural (J := J) G X.sheaf (𝟙 P) g
    have hi : R.map (𝟙 P) = 𝟙 (R.obj P) := R.map_id P
    rw [show (ZariskiHKR.DenseModuleSite.commModuleRestriction (J := J) G X.sheaf).map (𝟙 P) = 𝟙 _ from hi] at hz
    exact hz
  change L.map _ ≫ L.map (t F) ≫ (ordinarySectionCounit _).hom =
    (L.map (t E) ≫ (ordinarySectionCounit _).hom) ≫ q
  rw [← Category.assoc, ← L.map_comp, hw, L.map_comp, Category.assoc, sectionCounit_natural, Category.assoc]

/-- The kernel action is tensoring the actual coefficient map with the
identity of the ordinary relative cotangent sheaf, even for nonflat E. -/
theorem ordinaryPrincipalSequenceMap_kernel [Smooth f] {E F : X.Modules} (g : E ⟶ F) :
    (ordinaryPrincipalSequenceMap f g).τ₁ =
      ZariskiHKR.DenseModuleSite.sheafTensorMap X.sheaf (𝟙 (ordinaryForms f 1)) g := by
  let B := ordinaryChartSections X
  let L := ordinaryModuleSheafification X
  let T := restrictSiteFold f ⋙ PresheafOfModulesOfCommRing.restrictScalars.{u} (siteEnvelopeLeft f)
  let k := mapConormalCoefficient f (B.map g)
  let r (Y : X.Modules) := (foldLeftBasisIso f _ ≪≫
    MonoidalCategory.tensorIso (C := PresheafOfModulesOfCommRing.{u} (siteRings X))
      (basisDifferentialSections f) (Iso.refl (B.obj Y))).hom
  let a := 𝟙 (B.obj (ordinaryForms f 1)) ⊗ₘ B.map g
  have hr : T.map k ≫ r F = r E ≫ a := by
    have hfold : T.map k ≫ (foldLeftBasisIso f _).hom = (foldLeftBasisIso f _).hom ≫ k := by
      apply PresheafOfModules.hom_ext
      intro U
      rfl
    change T.map k ≫ (foldLeftBasisIso f _).hom ≫ _ = ((foldLeftBasisIso f _).hom ≫ _) ≫ a
    rw [← Category.assoc, hfold, Category.assoc, Category.assoc]
    apply congrArg (fun z => (foldLeftBasisIso f _).hom ≫ z)
    change (𝟙 _ ⊗ₘ B.map g) ≫ ((basisDifferentialSections f).hom ⊗ₘ 𝟙 _) =
      ((basisDifferentialSections f).hom ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ B.map g)
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  let q := ZariskiHKR.DenseModuleSite.sheafTensorMap X.sheaf (𝟙 (ordinaryForms f 1)) g
  have h : L.map (T.map k) ≫ (sheafFirstJetKernelIso f F).hom =
      (sheafFirstJetKernelIso f E).hom ≫ q := by
    change L.map _ ≫ L.map (r F) ≫ (ordinaryTensorSectionsIso _ F).hom =
      (L.map (r E) ≫ (ordinaryTensorSectionsIso _ E).hom) ≫ q
    rw [← Category.assoc, ← L.map_comp, hr, L.map_comp, Category.assoc, tensorSections_natural, Category.assoc]
  change (sheafFirstJetKernelIso f E).inv ≫ L.map (T.map k) ≫ (sheafFirstJetKernelIso f F).hom = q
  rw [h, Iso.inv_hom_id_assoc]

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
    (by change 𝟙 _ ≫ _ = _; rw [Category.id_comp]; rfl)
    (by change _ ≫ _ ≫ _ = _ ≫ 𝟙 _; rw [Iso.hom_inv_id_assoc, Category.comp_id]; rfl)

/-- Both endpoint objects are the usual sheaves and the exact middle term is
the two-projection geometric jet; flatness of the coefficient is not needed. -/
theorem geometricFirstSequence_shortExact [Smooth f] (E : X.Modules) :
    (geometricFirstSequence f E).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (geometricFirstSequenceIso f E)).mp
    (ordinaryPrincipalSequence_shortExact f E)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
