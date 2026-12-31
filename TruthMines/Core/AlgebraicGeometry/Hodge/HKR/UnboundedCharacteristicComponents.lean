module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedCoefficientDescent
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SchemeJetTransgression
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.UnboundedExteriorCharacter

/-! # Unbounded Characteristic Components

Evaluate the geometric characteristic on the signed HKR rows. Kernel naturality identifies the actual global derived projections with the normalized bar cocycles. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory CategoryTheory.Limits HomologicalComplex _root_.AlgebraicGeometry MonoidalCategory GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section KernelCharacteristicDouble
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ)

abbrev rawKernelDouble := kernelDouble (siteEnvelopeLeft f) (siteEnvelopeRight f) (siteBarKernel f) N
abbrev foldedKernelDouble := ((((reducedActionBifunctor (siteFoldRings f)).flip).mapBifunctorHomologicalComplex
  upZ upZ).obj (siteBarKernel f)).obj N

abbrev kernelDoubleUnit : rawKernelDouble f N ⟶ foldedKernelDouble f N :=
  coefficientDoubleUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) (siteBarKernel f) N

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

def foldedKernelHKRDouble : foldedKernelDouble f N ⟶ siteExteriorTensorDouble f N := by
  let T := (curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ
  let F := diagramExtension (siteFoldRings f)
  let I := ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))
  exact (foldedDoubleIso _ (siteBarKernel f) N).hom ≫ (T.map I.hom).app N ≫
    (T.map (extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat)).app N

abbrev characteristicDouble := kernelDoubleUnit f N ≫ foldedKernelHKRDouble f N

theorem tensorTotalFirstMap {P Q : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ}
    (t : P ⟶ Q) : mapBifunctorMap t (𝟙 N) (curriedTensor _) upZ =
      HomologicalComplex₂.total.map (((((curriedTensor _).mapBifunctorHomologicalComplex upZ upZ).map t)).app N) upZ := by
  let G := (curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ
  change HomologicalComplex₂.total.map ((G.map t).app N ≫ (G.obj Q).map (𝟙 N)) upZ = _
  rw [(G.obj Q).map_id, Category.comp_id]

theorem characteristicDouble_total :
    HomologicalComplex₂.total.map (characteristicDouble f N) upZ =
      coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) N ≫
        siteUnboundedHKR f N := by
  let T := (curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ
  let E := (siteExteriorComplex f).extend ComplexShape.embeddingDownNat
  let B := ((diagramExtension (siteFoldRings f)).mapHomologicalComplex (.down ℕ)).obj (diagramBarComplex (siteChartDiagram f))
  unfold characteristicDouble foldedKernelHKRDouble siteUnboundedHKR
  rw [HomologicalComplex₂.total.map_comp, HomologicalComplex₂.total.map_comp, HomologicalComplex₂.total.map_comp]
  congr 1
  change _ = _ ≫ mapBifunctorMap _ (𝟙 N) (curriedTensor _) _ ≫ mapBifunctorMap _ (𝟙 N) (curriedTensor _) _
  rw [tensorTotalFirstMap, tensorTotalFirstMap]
  rfl

abbrev exteriorRowIso (n : ℕ) : ((siteExteriorComplex f).extend ComplexShape.embeddingDownNat).X (-(n : ℤ)) ≅
    siteFormsPresheaf f n := (siteExteriorComplex f).extendXIso ComplexShape.embeddingDownNat rfl

abbrev normalizedExtendedHKR :=
  (ResolvedCap.mapExtendIso (diagramExtension (siteFoldRings f)) ComplexShape.embeddingDownNat
    (diagramBarComplex (siteChartDiagram f))).hom ≫ extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat

theorem normalizedExtendedHKR_degree (n : ℕ) :
    (normalizedExtendedHKR f).f (-(n : ℤ)) ≫ (exteriorRowIso f n).hom =
      (diagramExtension (siteFoldRings f)).map (barRowIso f n).hom ≫
        (siteScalarBarDegreeIso f n).hom ≫ siteSignedComparisonLevel f n := by
  let e := ComplexShape.embeddingDownNat
  have hh : e.f n = -(n : ℤ) := rfl
  unfold normalizedExtendedHKR exteriorRowIso
  rw [HomologicalComplex.comp_f, ResolvedCap.mapExtendIso_at _ _ _ hh,
    extendMap_f _ e hh]
  dsimp only [e] at *
  simp only [Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rfl

theorem characteristicDouble_degree (n : ℕ) (j : ℤ) :
    ((characteristicDouble f N).f (-(n : ℤ))).f j ≫
        (tensorRight (N.X j)).map (exteriorRowIso f n).hom =
      (siteUnreduced f (N.X j)).map ((barRowIso f n).hom ≫ siteNormalizedBarForm f n) ≫
        (diagonalCoefficient f (N.X j) (siteFormsPresheaf f n)).hom := by
  let R := tensorRight (N.X j)
  let P := (siteBarKernel f).X (-(n : ℤ))
  let V := diagramExtension (siteFoldRings f)
  let c := (coefficientDiagonalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) (N.X j)).app P
  let I := ResolvedCap.mapExtendIso V ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))
  let g := extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat
  change (c ≫ 𝟙 _ ≫ R.map (I.hom.f _) ≫ R.map (g.f _)) ≫ R.map _ = _
  simp only [Category.id_comp, Category.assoc, ← R.map_comp]
  have h := normalizedExtendedHKR_degree f n
  change (I.hom.f _ ≫ g.f _) ≫ _ = _ at h
  rw [Category.assoc] at h
  rw [h, coefficientDiagonalUnit_component, (diagramExtensionAdjunction (siteFoldRings f)).homEquiv_naturality_left]
  rfl
end KernelCharacteristicDouble

section GeometricHKRProjection
open DerivedCategory
open CochainComplex.HomComplex
universe v
attribute [local instance] HasDerivedCategory.standard

section Total
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
    {K L : HomologicalComplex₂ C upZ upZ} {Y : CochainComplex C ℤ}

theorem rowCochain_precomp (t : K ⟶ L) (n : ℤ) (v : L.X (-n) ⟶ Y) :
    (Cochain.ofHom (HomologicalComplex₂.total.map t upZ)).comp (rowCochain n v) (zero_add n) =
      rowCochain n (t.f (-n) ≫ v) := by
  apply Cochain.ext
  intro i j hij
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  by_cases ha : a = -n
  · subst a
    simp only [ι_rowCochain_same, HomologicalComplex.comp_f, Category.assoc]
  · simp [ι_rowCochain_other n _ ha]

end Total

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)
variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

abbrev ordinaryExteriorDouble : HomologicalComplex₂ X.Modules upZ upZ :=
  doubleImage (ordinaryModuleSheafification X) (siteExteriorTensorDouble f (complexChartCoefficient M))

def barDoubleImageIso : ordinaryUnreducedDouble f M ≅
    doubleImage (ordinaryModuleSheafification X) (rawKernelDouble f (complexChartCoefficient M)) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i =>
    HomologicalComplex.Hom.isoOfComponents (fun j => Iso.refl _) (fun j k _ => ?_)) (fun i k _ => ?_)
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · ext j : 1
    simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
      Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl

abbrev schemeCharacteristicDouble : ordinaryUnreducedDouble f M ⟶ ordinaryExteriorDouble f M :=
  (barDoubleImageIso f M).hom ≫
    (((ordinaryModuleSheafification X).mapHomologicalComplex upZ).mapHomologicalComplex upZ).map
    (characteristicDouble f (complexChartCoefficient M))

def ordinaryRowToForms (n : ℕ) : (ordinaryExteriorDouble f M).X (-(n : ℤ)) ⟶
    ((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
    ((((curriedTensor _).map (exteriorRowIso f n).hom).mapHomologicalComplex upZ).app (complexChartCoefficient M))

theorem rowToForms_closed (n : ℕ) : (ordinaryExteriorDouble f M).d (-(n+1 : ℕ)) (-(n : ℤ)) ≫
    ordinaryRowToForms f M n = 0 := by
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  change V.map ((siteExteriorTensorDouble f _).d _ _) ≫ _ = _
  rw [exteriorTensorDouble_horizontal_zero, V.map_zero, zero_comp]

theorem schemeCharacteristicDouble_row (n : ℕ) :
    (schemeCharacteristicDouble f M).f (-(n : ℤ)) ≫ ordinaryRowToForms f M n = actedAdjointHKR f M n := by
  let A := ordinaryModuleSheafification X
  let N := complexChartCoefficient M
  ext j : 1
  change (𝟙 _ ≫ A.map (((characteristicDouble f N).f (-(n : ℤ))).f j)) ≫
      A.map ((tensorRight (N.X j)).map (exteriorRowIso f n).hom) =
    A.map ((siteUnreduced f (N.X j)).map ((barRowIso f n).hom ≫ siteNormalizedBarForm f n)) ≫
      A.map (diagonalCoefficient f (N.X j) (siteFormsPresheaf f n)).hom
  rw [Category.id_comp, ← A.map_comp, ← A.map_comp, characteristicDouble_degree]
end GeometricHKRProjection

section UnboundedCharacteristicComponents
open DerivedCategory
open CochainComplex.HomComplex
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)
variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

abbrev barImageIso : (ordinaryUnreducedDouble f M).total upZ ≅ complexUnreducedBar f M :=
  HomologicalComplex₂.total.mapIso (barDoubleImageIso f M) upZ ≪≫
    totalImageIso (ordinaryModuleSheafification X) (rawKernelDouble f (complexChartCoefficient M))

abbrev exteriorImageIso : (ordinaryExteriorDouble f M).total upZ ≅ complexSchemeExterior f M :=
  totalImageIso (ordinaryModuleSheafification X) (siteExteriorTensorDouble f (complexChartCoefficient M))

abbrev globalJetAugmentation : (ordinaryUnreducedDouble f M).total upZ ⟶ M :=
  (barImageIso f M).hom ≫ complexSchemeAugmentation f M

abbrev exteriorComponent (n : ℕ) :
    ShiftedHom (Q.obj ((ordinaryExteriorDouble f M).total upZ))
      (Q.obj (((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M)) (n : ℤ) :=
  ShiftedHom.map (Cocycle.equivHomShift.symm
    (rowCocycle (n : ℤ) (ordinaryRowToForms f M n) (rowToForms_closed f M n))) Q

theorem doubleClass_component (n : ℕ) :
    Q.map (HomologicalComplex₂.total.map (schemeCharacteristicDouble f M) upZ) ≫
      exteriorComponent f M n = genuineAdjointClass f M n := by
  let t := HomologicalComplex₂.total.map (schemeCharacteristicDouble f M) upZ
  let a := rowCocycle (n : ℤ) (ordinaryRowToForms f M n) (rowToForms_closed f M n)
  let b := rowCocycle (n : ℤ) (actedAdjointHKR f M n) (actedAdjointHKR_closed f M n)
  have h : a.precomp t = b := by
    apply Subtype.ext
    change (Cochain.ofHom _).comp (rowCochain _ _) (zero_add (n : ℤ)) = rowCochain _ _
    rw [rowCochain_precomp, schemeCharacteristicDouble_row]
  change Q.map t ≫ Q.map (Cocycle.equivHomShift.symm a) ≫ _ =
    Q.map (Cocycle.equivHomShift.symm b) ≫ _
  rw [← Q.map_comp_assoc, ← Cocycle.equivHomShift_symm_precomp, h]

theorem characteristicRoof_double :
    Q.map (globalJetAugmentation f M) ≫ complexHodgeCharacteristic f M =
      Q.map (HomologicalComplex₂.total.map (schemeCharacteristicDouble f M) upZ) ≫
        Q.map (exteriorImageIso f M).hom := by
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  let N := complexChartCoefficient M
  let u := coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) N
  let v := siteUnboundedHKR f N
  have ht := totalImageMap_naturality (ordinaryModuleSheafification X) (rawKernelDouble f N) (characteristicDouble f N)
  have ha : HomologicalComplex₂.total.map (schemeCharacteristicDouble f M) upZ ≫ (exteriorImageIso f M).hom =
      (barImageIso f M).hom ≫ V.map u ≫ V.map v := by
    unfold schemeCharacteristicDouble
    rw [HomologicalComplex₂.total.map_comp, Category.assoc]
    change _ ≫ (_ ≫ totalImageMap _ _) = (_ ≫ totalImageMap _ _) ≫ _
    rw [ht, characteristicDouble_total, V.map_comp, Category.assoc]
    rfl
  change Q.map (_ ≫ complexSchemeAugmentation f M) ≫
      (inv (Q.map (complexSchemeAugmentation f M)) ≫ Q.map (V.map u)) ≫ Q.map (V.map v) =
    Q.map _ ≫ Q.map (exteriorImageIso f M).hom
  rw [← Q.map_comp, ha, Q.map_comp, Q.map_comp]
  simp only [Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/-- Project the independently defined Hochschild characteristic to its
actual q-th Hodge summand, never defining it by Atiyah classes. -/
def projectedGeometricCharacteristic (n : ℕ) : ShiftedHom (Q.obj M)
    (Q.obj (((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M)) (n : ℤ) :=
  complexHodgeCharacteristic f M ≫ Q.map (exteriorImageIso f M).inv ≫ exteriorComponent f M n

theorem projectedGeometricCharacteristic_roof (n : ℕ) :
    Q.map (globalJetAugmentation f M) ≫ projectedGeometricCharacteristic f M n = genuineAdjointClass f M n := by
  unfold projectedGeometricCharacteristic
  have hc : Q.map (exteriorImageIso f M).hom ≫ Q.map (exteriorImageIso f M).inv = 𝟙 _ := by
    rw [← Q.map_comp, Iso.hom_inv_id, Q.map_id]
  rw [← Category.assoc, characteristicRoof_double, Category.assoc, ← Category.assoc (Q.map (exteriorImageIso f M).hom), hc, Category.id_comp, doubleClass_component]

/-- The signed normalized image of the actual iterated connecting maps
is precisely the q-th projection of the two-ended HKR characteristic. -/
theorem characteristic_eq_normalized_jet_power (n : ℕ) :
    inv (Q.map (globalJetAugmentation f M)) ≫
        (complexOrderedJetPower f M n).comp
          (ShiftedHom.mk₀ (0 : ℤ) rfl (Q.map (exteriorJetProjection f M n))) (zero_add _) =
      ((jetSign n : ℤˣ) : ℤ) • projectedGeometricCharacteristic f M n := by
  rw [complexOrderedJetPower_post_exterior, ← projectedGeometricCharacteristic_roof,
    Linear.comp_smul, IsIso.inv_hom_id_assoc]
end UnboundedCharacteristicComponents

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
