module

public import TruthMines.Core.Geometry.Hodge.HKR.CompactHodgeProjectors
public import TruthMines.Core.Geometry.Hodge.HKR.UnboundedCharacteristicComponents

/-! # Canonical inclusions matching the actual geometric Hodge projections -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex AlgebraicGeometry DerivedCategory
open CochainComplex.HomComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

theorem hodgeProjector (n : ℕ) :
    hodgeProjection f M n ≫ hodgeInclusion f M n =
      totalRowProjection _ (ordinaryExteriorDouble_zero f M) (-(n : ℤ)) ≫ hodgeRowIn f M (-(n : ℤ)) := by
  let K := ordinaryExteriorDouble f M
  let hd := ordinaryExteriorDouble_zero f M
  apply (cancel_epi (splitHorizontalTotalIso K hd).hom).mp
  apply Sigma.hom_ext
  intro a
  change Sigma.ι _ a ≫ Sigma.desc (rowToTotal K hd) ≫ _ = Sigma.ι _ a ≫ Sigma.desc (rowToTotal K hd) ≫ _
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
  by_cases ha : a = -(n : ℤ)
  · subst a
    change hodgeRowIn f M _ ≫ hodgeProjection f M n ≫ inv (hodgeRowIdentification f M n) ≫ _ =
      rowToTotal K hd _ ≫ totalRowProjection K hd _ ≫ _
    rw [reassoc_of% (totalRow_same K hd (-(n : ℤ))), ← Category.assoc]
    exact IsIso.hom_inv_id_assoc (hodgeRowIdentification f M n) _
  · rw [reassoc_of% (hodgeRowIn_other f M a n ha), reassoc_of% (totalRow_other K hd a _ ha)]
    simp only [zero_comp]

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
