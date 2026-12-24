module

public import TruthMines.Core.Geometry.Hodge.HKR.OrdinaryHodgeRows
public import TruthMines.Core.Geometry.Hodge.HKR.HodgeSumFunctorial
public import TruthMines.Core.Geometry.Hodge.HKR.ComplexHKRNaturality
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules

/-! # The geometric Hochschild action preserves arbitrary coefficient quasi-isomorphisms

One must not claim exactness of affine sections on arbitrary sheaves.
After comparison with HKR the individual sheafified rows are exact and
their actual direct sum preserves quasi-isomorphisms by AB4. Thus the
target of the independent kernel characteristic really descends to the
unbounded derived category. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex MonoidalCategory AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}}
variable {M N : CochainComplex X.Modules ℤ} (g : M ⟶ N) [QuasiIso g]

private theorem fixedExactRow (A : PresheafOfModulesOfCommRing.{u} (siteRings X))
    [PreservesFiniteLimits (sectionTensorAction A)] [PreservesFiniteColimits (sectionTensorAction A)] (p : ℤ) :
    let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
    let d := ((tensorLeft A).mapHomologicalComplex upZ).map
      (((ordinaryChartSections X).mapHomologicalComplex upZ).map g)
    QuasiIso (V.map (d⟦(-p)⟧')) := by
  dsimp only
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  let d := ((tensorLeft A).mapHomologicalComplex upZ).map
      (((ordinaryChartSections X).mapHomologicalComplex upZ).map g)
  let e := V.commShiftIso (-p)
  let T := sectionTensorAction A
  let : T.Additive := T.additive_of_preserves_binary_products
  have h : QuasiIso (V.map d) := HomologicalComplex.quasiIso_map_of_preservesHomology g T
  apply (quasiIso_iff_of_arrow_mk_iso _ ((V.map d)⟦(-p)⟧') (Arrow.isoMk' _ _ (e.app _) (e.app _) (e.hom.naturality d).symm)).mpr
  infer_instance

variable (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

private abbrev exteriorCoefficientMap :=
  (((curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ).obj
    ((siteExteriorComplex f).extend ComplexShape.embeddingDownNat)).map
      (((ordinaryChartSections X).mapHomologicalComplex upZ).map g)

omit [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] in
private theorem singleHodgeRowQuasiIso (p : ℤ) :
    QuasiIso (((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map (rowMap (exteriorCoefficientMap g f) p)) := by
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  let a := V.map (rowMap (exteriorCoefficientMap g f) p)
  change QuasiIso a
  by_cases hp : 0 < p
  · have : IsIso a := (geometricHodgeRow_isZero f hp M).isIso (geometricHodgeRow_isZero f hp N) a
    infer_instance
  · let q := (-p).toNat
    let P := (siteExteriorComplex f).extend ComplexShape.embeddingDownNat
    have hq : ComplexShape.embeddingDownNat.f q = p := by change -(q : ℤ) = p; dsimp [q]; omega
    let i : P.X p ≅ siteFormsPresheaf f q := (siteExteriorComplex f).extendXIso ComplexShape.embeddingDownNat hq
    let e : sectionTensorAction (P.X p) ≅ ordinaryExteriorAction f q :=
      isoWhiskerLeft (ordinaryChartSections X) (isoWhiskerRight ((curriedTensor _).mapIso i) (ordinaryModuleSheafification X))
    let : PreservesFiniteLimits (sectionTensorAction (P.X p)) := preservesFiniteLimits_of_natIso e.symm
    let : PreservesFiniteColimits (sectionTensorAction (P.X p)) := preservesFiniteColimits_of_natIso e.symm
    exact fixedExactRow g (P.X p) p

omit [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] in
theorem schemeExteriorAction_quasiIso : QuasiIso ((schemeExteriorAction f).map g) := by
  let B := (curriedTensor (PresheafOfModulesOfCommRing.{u} (siteRings X))).mapBifunctorHomologicalComplex upZ upZ
  let T := (siteExteriorComplex f).extend ComplexShape.embeddingDownNat
  let V := (ordinaryModuleSheafification X).mapHomologicalComplex upZ
  have h := quasiIso_imageOfSplitTotal (exteriorTensorDouble_horizontal_zero f (complexChartCoefficient M))
    (exteriorTensorDouble_horizontal_zero f (complexChartCoefficient N)) V (exteriorCoefficientMap g f) (singleHodgeRowQuasiIso g f)
  change QuasiIso (V.map (HomologicalComplex₂.total.map ((B.map (𝟙 T)).app (complexChartCoefficient M) ≫ exteriorCoefficientMap g f) upZ))
  rwa [B.map_id, NatTrans.id_app, Category.id_comp]

/-- Genuine invariance of the original (not HKR-defined) reduced kernel
under arbitrary quasi-isomorphisms of coefficient sheaf complexes. -/
theorem schemeReducedAction_quasiIso : QuasiIso ((schemeReducedAction f).map g) := by
  let u := schemeUnboundedHKRNat f
  have := schemeExteriorAction_quasiIso g f
  have h : QuasiIso (u.app M ≫ (schemeExteriorAction f).map g) := inferInstance
  rw [← u.naturality g] at h
  exact quasiIso_of_comp_right (hφφ' := h)

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
