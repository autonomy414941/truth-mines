module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorRowExact
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.HodgeSumFunctorial
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexHKRNaturality
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules

/-! # Derived Coefficient Descent

Split Hodge rows show that the exterior functor preserves quasi-isomorphisms; independent HKR then proves the same for the geometric reduced bar action. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory CategoryTheory.Limits MonoidalCategory _root_.AlgebraicGeometry HomologicalComplex GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section OrdinaryHodgeRows
variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

omit [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f] in
theorem geometricHodgeRow_isZero {p : ℤ} (hp : 0 < p) (M : CochainComplex X.Modules ℤ) :
    IsZero (geometricHodgeRow f M p) := by
  have h := (siteExteriorComplex f).isZero_extend_X ComplexShape.embeddingDownNat p (fun q he => by
    change -(q : ℤ) = p at he
    omega)
  apply (IsZero.iff_id_eq_zero _).mpr
  ext n : 1
  exact ((ordinaryModuleSheafification X).map_isZero
    ((tensorRight ((complexChartCoefficient M).X (n + -p))).map_isZero h)).eq_of_src _ _
end OrdinaryHodgeRows

section DerivedCoefficientDescent
open CategoryTheory.Functor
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
end DerivedCoefficientDescent

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
