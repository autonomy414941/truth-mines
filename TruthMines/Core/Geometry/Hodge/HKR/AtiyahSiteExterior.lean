module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahSiteYoneda
public import TruthMines.Core.Geometry.Hodge.HKR.DiagramScalarAdjunction

/-! # Exterior projection and factorial normalization of the coherent universal jet -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory ChangeOfRings Simplicial
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR SignedBar DiagonalDegreeOne ExplicitHKRDetail.KoszulWords
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Antisymmetrization in the canonical exterior-power model, on each chart. -/
def chartExteriorProjection (U : X.AffineZariskiSite) (n : ℕ) :
    (siteOrderedForms f n).obj (op U) ⟶ (siteFormsPresheaf f n).obj (op U) :=
  (siteOrderedFormsIso f U n).hom ≫ ModuleCat.ofHom (tensorToExterior (barChartAlgebra f U) n)

theorem chartExteriorProjection_word (U : X.AffineZariskiSite) (n : ℕ)
    (v : Fin n → (siteDifferentials f).obj (op U)) :
    letI := siteGroundAlgebra f U
    chartExteriorProjection f U n (siteOrderedWord f U n v) =
      exteriorPower.ιMulti (affineSectionRing U) n v := by
  letI := siteGroundAlgebra f U
  change tensorToExterior (barChartAlgebra f U) n ((siteOrderedFormsIso f U n).hom _) = _
  rw [siteOrderedFormsIso_word]
  exact PiTensorProduct.lift.tprod _

/-- The universal exterior projection is natural on *all* global sections
of tensor powers, not just on a list of exact differential words. -/
def siteExteriorProjection (n : ℕ) : siteOrderedForms f n ⟶ siteFormsPresheaf f n :=
  PresheafOfModulesOfCommRing.homMk (fun U => chartExteriorProjection f U.unop n) (by
    intro U V g
    let A := barChartAlgebra f U.unop
    letI := siteGroundAlgebra f U.unop
    letI := siteGroundAlgebra f V.unop
    let q := siteOrderedFormsIso f U.unop n
    apply (cancel_epi q.inv).1
    apply ModuleCat.hom_ext
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    have hv : q.inv (PiTensorProduct.tprod A v) = siteOrderedWord f U.unop n v := by
      apply q.toLinearEquiv.injective
      change q.toLinearEquiv (q.toLinearEquiv.symm _) = _
      rw [LinearEquiv.apply_symm_apply]
      exact (siteOrderedFormsIso_word f U.unop n v).symm
    change chartExteriorProjection f V.unop n (((siteOrderedForms f n).map g) (q.inv (PiTensorProduct.tprod A v))) =
      siteFormRes f g.unop n (chartExteriorProjection f U.unop n (q.inv (PiTensorProduct.tprod A v)))
    rw [hv, chartExteriorProjection_word]
    have hw := siteOrderedWord_res f g.unop n v
    refine (congrArg (fun z => chartExteriorProjection f V.unop n z) hw).trans ?_
    rw [chartExteriorProjection_word]
    exact (siteFormRes_wedge f g.unop n v).symm)

local instance siteExteriorGroundField [h : Fact (IsField (baseGlobalSections S))] :
    Field (baseGlobalSections S) := h.out.toField

variable [hfield : Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

def chartFactorial (n : ℕ) (U : X.AffineZariskiSite) :
    (siteFormsPresheaf f n).obj (op U) ⟶ (siteFormsPresheaf f n).obj (op U) :=
  letI : Field (baseGlobalSections S) := hfield.out.toField
  letI := siteGroundAlgebra f U
  ModuleCat.ofHom ((algebraMap (baseGlobalSections S) (affineSectionRing U)
    ((n.factorial : baseGlobalSections S)⁻¹)) •
    (LinearMap.id : siteForms f n U →ₗ[affineSectionRing U] siteForms f n U))

/-- Global multiplication by the inverse factorial from the base field. -/
def siteInverseFactorial (n : ℕ) : siteFormsPresheaf f n ⟶ siteFormsPresheaf f n :=
  PresheafOfModulesOfCommRing.homMk (fun U => chartFactorial f n U.unop) (by
    intro U V g
    let A := barChartAlgebra f U.unop
    let B := barChartAlgebra f V.unop
    let k := baseGlobalSections S
    letI := siteGroundAlgebra f U.unop
    letI := siteGroundAlgebra f V.unop
    let e := (barChartHom f g.unop).hom
    let a := (n.factorial : k)⁻¹
    let φ := (siteFormsPresheaf f n).map g
    ext v
    change (algebraMap k B a) • (show siteForms f n V.unop from φ v) =
      φ ((algebraMap k A a) • v)
    exact (congrArg (fun b : B => b • (show siteForms f n V.unop from φ v)) (e.commutes a).symm).trans
      (φ.hom.map_smul _ v).symm)

/-- HKR's existing normalized global Hochschild-to-forms map lifted through
the actual (diagram-level) tensor/restriction adjunction. -/
def siteNormalizedBarForm (n : ℕ) : (diagramBarComplex (siteChartDiagram f)).X n ⟶
    (GlobalHKR.restrictSiteFold f).obj (siteFormsPresheaf f n) :=
  (GlobalHKR.diagramExtensionAdjunction (siteFoldRings f)).homEquiv _ _
    ((siteScalarBarDegreeIso f n).hom ≫ siteSignedComparisonLevel f n)


/-- The global morphism projecting the tensor words and dividing by `n!`
is the adjoint of the *existing* normalized signed HKR map, before deriving. -/
theorem siteTensor_normalization (n : ℕ) :
    siteBarTensorCochain f n ≫ (GlobalHKR.restrictSiteFold f).map
      (siteExteriorProjection f n ≫ siteInverseFactorial f n) = siteNormalizedBarForm f n := by
  ext U : 1
  let A := barChartAlgebra f U.unop
  letI := siteGroundAlgebra f U.unop
  apply bar_bordered_ext A n
  intro y
  let b := bordered A n 1 1 y
  let F := inverseFactorialForms A n
  change F (tensorToExterior A n ((siteOrderedFormsIso f U.unop n).hom
    ((siteBarTensorCochain f n).app U b))) = normalizedBarForm A n b
  have hb := siteBarTensorCochain_unit f U.unop n y
  have h₁ : (siteOrderedFormsIso f U.unop n).hom ((siteBarTensorCochain f n).app U b) =
      tensorDifferentials A y := by
    refine (congrArg (fun z => (siteOrderedFormsIso f U.unop n).hom z) hb).trans ?_
    exact siteOrderedFormsIso_word f U.unop n _
  have h₂ : (show cotangentTensor A n from barTensorCochain A n b) = tensorDifferentials A y := by
    simpa only [one_mul, one_smul] using barTensorCochain_bordered A 1 1 y
  have hs := ConcreteCategory.congr_hom (barTensorCochain_normalization A n) b
  change F (tensorToExterior A n (show cotangentTensor A n from barTensorCochain A n b)) = _ at hs
  rw [h₁, ← h₂]
  exact hs

/-- The factorial-normalized exterior projection of the independent native
global Yoneda powers. -/
def siteNormalizedPower (n : ℕ) :=
  (siteUncontractedPower f n).comp (CategoryTheory.Abelian.Ext.mk₀ ((GlobalHKR.restrictSiteFold f).map
    (siteExteriorProjection f n ≫ siteInverseFactorial f n))) (Nat.add_zero n)

/-- Native global Atiyah powers are computed by HKR's fixed normalized
bar formula on any one global resolution mapping to the bar over its augmentation. -/
theorem siteNormalizedPower_onResolution (P : GlobalHKR.siteEnvelopeResolution f)
    (c : P.complex ⟶ diagramBarComplex (siteChartDiagram f))
    (h : Homotopy (c ≫ diagramBarEpsilon (siteChartDiagram f)) P.π) (n : ℕ) :
    ∃ hclosed : P.complex.d (n+1) n ≫ (jetSign n • (c.f n ≫ siteNormalizedBarForm f n)) = 0,
      siteNormalizedPower f n =
        P.extMk (jetSign n • (c.f n ≫ siteNormalizedBarForm f n)) (n+1) rfl hclosed := by
  obtain ⟨hc, hp⟩ := siteUncontractedPower_onResolution f P c h n
  let g := (GlobalHKR.restrictSiteFold f).map (siteExteriorProjection f n ≫ siteInverseFactorial f n)
  have he : (jetSign n • (c.f n ≫ siteBarTensorCochain f n)) ≫ g =
      jetSign n • (c.f n ≫ siteNormalizedBarForm f n) := by
    rw [Linear.units_smul_comp, Category.assoc, siteTensor_normalization]
  have hz : P.complex.d (n+1) n ≫ (jetSign n • (c.f n ≫ siteNormalizedBarForm f n)) = 0 := by
    rw [← he, ← Category.assoc, hc, Limits.zero_comp]
  refine ⟨hz, ?_⟩
  unfold siteNormalizedPower
  rw [hp, ProjectiveResolution.extMk_comp_mk₀]
  congr 1

/-- On a smooth scheme over an affine characteristic-zero field, *one*
global projective resolution simultaneously computes all normalized powers
and gives the quasi-isomorphism with the genuine exterior sheaves. Neither a
choice of local extensions nor the existence of any comparison is assumed. -/
theorem exists_globalAtiyahComparison [IsAffine S] [Smooth f] :
    ∃ (P : GlobalHKR.siteEnvelopeResolution f) (c : P.complex ⟶ diagramBarComplex (siteChartDiagram f)),
      Nonempty (Homotopy (c ≫ diagramBarEpsilon (siteChartDiagram f)) P.π) ∧
      QuasiIso (((ordinaryModuleSheafification X).mapHomologicalComplex (ComplexShape.down ℕ)).map
        ((GlobalHKR.extendSiteDiagonal f).map c ≫ (siteScalarBarChainIso f).hom) ≫
        ordinarySignedBarHKR f) ∧
      ∀ n : ℕ, ∃ hclosed : P.complex.d (n+1) n ≫ (jetSign n • (c.f n ≫ siteNormalizedBarForm f n)) = 0,
        siteNormalizedPower f n =
          P.extMk (jetSign n • (c.f n ≫ siteNormalizedBarForm f n)) (n+1) rfl hclosed := by
  have := GlobalHKR.modulePresheaf_enoughProjectives (siteTensorEnvelope f ⋙ forget₂ CommRingCat RingCat)
  let P := ProjectiveResolution.of (diagramBimoduleAugmented (siteChartDiagram f)).right
  obtain ⟨c, ⟨h⟩, hq⟩ := GlobalHKR.projectiveResolutionToOrdinaryExterior f P
  exact ⟨P, c, ⟨h⟩, hq, siteNormalizedPower_onResolution f P c h⟩

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
