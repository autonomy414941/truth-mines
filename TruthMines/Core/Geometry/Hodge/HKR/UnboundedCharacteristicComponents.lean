module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricHKRProjection

/-! # Every component of the true derived Hochschild unit is a normalized jet power

This compares the original two-ended characteristic roof, followed by
normalized HKR and projection to the actual sheaf of exterior powers,
against the iterated native connecting morphisms of the jet sequences.
The equality lives globally on the scheme and requires no boundedness
or flatness of the coefficient. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
open CochainComplex.HomComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
