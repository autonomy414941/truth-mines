module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SplitHorizontalTotal
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.UnboundedCharacteristicComponents
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.IntrinsicHochschildCharacter

/-! # Compact Atiyah Character

The signed row projections and ordinary inclusions form a finite partition of the identity for a quasi-compact smooth scheme. This proves the full exponential globally for arbitrary unbounded coefficients. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex _root_.AlgebraicGeometry DerivedCategory GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section CompactHodgeInclusions
open CochainComplex.HomComplex
universe v
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)
variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

theorem ordinaryExteriorDouble_zero (p q : ℤ) : (ordinaryExteriorDouble f M).d p q = 0 := by
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  change V.map ((siteExteriorTensorDouble f (complexChartCoefficient M)).d p q) = 0
  rw [exteriorTensorDouble_horizontal_zero, V.map_zero]

instance ordinaryRowToForms_isIso (n : ℕ) : IsIso (ordinaryRowToForms f M n) := by
  let e := NatIso.mapHomologicalComplex ((MonoidalCategory.curriedTensor _).mapIso (exteriorRowIso f n)) upZ
  exact ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map_isIso (e.hom.app (complexChartCoefficient M))

abbrev hodgeProjection (n : ℕ) := Cocycle.equivHomShift.symm
  (rowCocycle (n : ℤ) (ordinaryRowToForms f M n) (rowToForms_closed f M n))

abbrev hodgeRowIn (p : ℤ) := rowToTotal (ordinaryExteriorDouble f M) (ordinaryExteriorDouble_zero f M) p

theorem hodgeRowIn_other (a : ℤ) (n : ℕ) (h : a ≠ -(n : ℤ)) :
    hodgeRowIn f M a ≫ hodgeProjection f M n = 0 := by
  ext i : 1
  change _ ≫ (Cocycle.equivHomShift.symm _).f i = 0
  rw [ResolvedYoneda.cocycleToShift_f]
  exact ι_rowCochain_other (n : ℤ) (ordinaryRowToForms f M n) h (i + -a) i _ (rowIndex a i) rfl

abbrev hodgeRowIdentification (n : ℕ) := hodgeRowIn f M (-(n : ℤ)) ≫ hodgeProjection f M n

instance hodgeRowIdentification_isIso (n : ℕ) : IsIso (hodgeRowIdentification f M n) := by
  suffices h : ∀ i, IsIso ((hodgeRowIdentification f M n).f i) by
    letI := h
    exact HomologicalComplex.Hom.isIso_of_components _
  intro i
  let u := ordinaryRowToForms f M n
  let P := ((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M
  have hi : i + - -(n : ℤ) = i + (n : ℤ) := by omega
  have h : (hodgeRowIdentification f M n).f i = u.f (i + - -(n : ℤ)) ≫ (P.XIsoOfEq hi).hom := by
    change _ ≫ (Cocycle.equivHomShift.symm _).f i = _
    rw [ResolvedYoneda.cocycleToShift_f]
    exact ι_rowCochain_same (n : ℤ) u _ i _ _ rfl
  rw [h]
  infer_instance

abbrev hodgeInclusion (n : ℕ) := inv (hodgeRowIdentification f M n) ≫ hodgeRowIn f M (-(n : ℤ))
end CompactHodgeInclusions

section CompactAtiyahCharacter
open CategoryTheory.Functor MonoidalCategory
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S) (M : CochainComplex X.Modules ℤ)
variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f] [CompactSpace X]

private abbrev hodgeIndices := (Finset.range (exteriorBound f + 1)).image (fun n : ℕ => -(n : ℤ))

private theorem excludedHodgeRow (a : ℤ) (ha : a ∉ hodgeIndices f) :
    IsZero (horizontalRow (ordinaryExteriorDouble f M) a) := by
  let B := (siteExteriorComplex f).extend ComplexShape.embeddingDownNat
  have hb : IsZero (B.X a) := by
    by_cases hpos : 0 < a
    · exact (siteExteriorComplex f).isZero_extend_X ComplexShape.embeddingDownNat a
        (fun n hn => by change -(n : ℤ) = a at hn; omega)
    · let n := (-a).toNat
      have hn : a = -(n : ℤ) := by dsimp [n]; omega
      have hv : exteriorBound f < n := by
        by_contra! h
        exact ha (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), hn.symm⟩)
      have hz := (ordinaryModuleEquiv X).inverse.map_isZero (exteriorBound_spec f n hv)
      have hp : IsZero (formsZariskiSheaf f n) := hz.of_iso ((ordinaryModuleEquiv X).unitIso.app _)
      have hpres : IsZero (siteFormsPresheaf f n) := (SheafOfModules.forget (siteRingSheaf X)).map_isZero hp
      rw [hn]
      exact hpres.of_iso (exteriorRowIso f n)
  apply (IsZero.iff_id_eq_zero _).mpr
  ext i : 1
  exact ((ordinaryModuleSheafification X).map_isZero
    ((tensorRight ((complexChartCoefficient M).X (i + -a))).map_isZero hb)).eq_of_src _ _

theorem hodgeIdentity_partition :
    (∑ n ∈ Finset.range (exteriorBound f + 1), hodgeProjection f M n ≫ hodgeInclusion f M n) = 𝟙 _ := by
  classical
  let K := ordinaryExteriorDouble f M
  let hd := ordinaryExteriorDouble_zero f M
  have h (a : ℤ) : hodgeRowIn f M a ≫
      (∑ n ∈ Finset.range (exteriorBound f + 1), hodgeProjection f M n ≫ hodgeInclusion f M n) =
      hodgeRowIn f M a := by
    by_cases ha : a ∈ hodgeIndices f
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      rw [Preadditive.comp_sum, Finset.sum_eq_single n]
      · change hodgeRowIn f M _ ≫ hodgeProjection f M n ≫ inv (hodgeRowIdentification f M n) ≫ _ = _
        rw [← Category.assoc]
        exact IsIso.hom_inv_id_assoc (hodgeRowIdentification f M n) _
      · intro k _ hkn
        have hdif : -(n : ℤ) ≠ -(k : ℤ) := by omega
        rw [← Category.assoc, hodgeRowIn_other f M _ k hdif, zero_comp]
      · exact fun hnot => (hnot hn).elim
    · exact (excludedHodgeRow f M a ha).eq_of_src _ _
  apply (cancel_epi (splitHorizontalTotalIso K hd).hom).mp
  apply Sigma.hom_ext
  intro a
  change Sigma.ι _ a ≫ Sigma.desc (rowToTotal K hd) ≫ _ = Sigma.ι _ a ≫ Sigma.desc (rowToTotal K hd) ≫ 𝟙 _
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.comp_id]
  exact h a

def returnedHodgeInclusion (n : ℕ) :
    (Q.obj (((ordinaryExteriorAction f n).mapHomologicalComplex upZ).obj M))⟦(n : ℤ)⟧ ⟶
      Q.obj (complexSchemeExterior f M) :=
  (Q.commShiftIso (n : ℤ)).inv.app _ ≫ Q.map (hodgeInclusion f M n) ≫ Q.map (exteriorImageIso f M).hom

/-- Buchweitz–Flenner's complete untraced exponential for the smooth
quasi-compact characteristic-zero case. Both maps have their true
geometric targets; the bound on the finite sum is not an input. -/
theorem geometricHKR_eq_AtiyahExponential :
    complexHodgeCharacteristic f M = ∑ n ∈ Finset.range (exteriorBound f + 1),
      (((-1 : ℤ)^n) • originalExteriorAtiyahPower f M n) ≫ returnedHodgeInclusion f M n := by
  classical
  let a := complexHodgeCharacteristic f M
  let e := Q.mapIso (exteriorImageIso f M)
  have hs (n : ℕ) : projectedGeometricCharacteristic f M n ≫ returnedHodgeInclusion f M n =
      (a ≫ e.inv) ≫ Q.map (hodgeProjection f M n ≫ hodgeInclusion f M n) ≫ e.hom := by
    change (a ≫ e.inv ≫ (Q.map (hodgeProjection f M n) ≫ _)) ≫
      (Q.commShiftIso (n : ℤ)).inv.app _ ≫ _ ≫ _ = _
    simp only [Q.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
    rfl
  simp_rw [← hochschildCharacter_eq_originalAtiyah, hs]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Q.map_sum,
    hodgeIdentity_partition, Q.map_id, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
end CompactAtiyahCharacter

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
