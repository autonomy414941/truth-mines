module

public import TruthMines.Core.Geometry.Hodge.HKR.KernelCharacteristicDouble
public import TruthMines.Core.Geometry.Hodge.HKR.UnboundedExteriorCharacter

/-! # Hodge projections of the genuine Hochschild characteristic -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
open CochainComplex.HomComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u v
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
