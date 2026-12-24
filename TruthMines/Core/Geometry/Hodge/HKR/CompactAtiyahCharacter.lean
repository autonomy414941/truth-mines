module

public import TruthMines.Core.Geometry.Hodge.HKR.CompactHodgeInclusions
public import TruthMines.Core.Geometry.Hodge.HKR.IntrinsicHochschildCharacter

/-! # Complete finite exponential on a quasi-compact smooth scheme

The exterior bound follows from the scheme itself. The coefficient
may be unbounded. The equality is of global derived morphisms to
the actual HKR total, not only of their separate projections. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicGeometry DerivedCategory HomologicalComplex MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
  have h := finiteTotal_identity (ordinaryExteriorDouble f M) (ordinaryExteriorDouble_zero f M)
    (hodgeIndices f) (excludedHodgeRow f M)
  unfold hodgeIndices at h
  rw [Finset.sum_image (by intro i _ j _ hij; simpa using hij)] at h
  simpa only [hodgeProjector] using h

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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
