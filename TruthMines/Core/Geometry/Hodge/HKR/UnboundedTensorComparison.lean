module

public import TruthMines.Core.Geometry.Hodge.HKR.ChartHKRHomotopy

/-! # Tensoring a chartwise split comparison with an arbitrary complex

Only the maps, and not the local homotopy inverses, need commute with
restriction. Coproduct-preserving chart evaluation and both Koszul
differentials identify the tensor of the chart map with the evaluated
global total; this lets chartwise homotopy equivalences detect the
global quasi-isomorphism. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR SignedBar
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable {P D : CochainComplex (PresheafOfModulesOfCommRing.{u} R) ℤ} (a : P ⟶ D)
variable (M : CochainComplex (PresheafOfModulesOfCommRing.{u} R) ℤ)

instance presheafTensorFirst_zero :
    (curriedTensor (PresheafOfModulesOfCommRing.{u} R)).PreservesZeroMorphisms where
  map_zero X Y := by
    apply NatTrans.ext
    funext N
    exact (tensorRight N).map_zero X Y

theorem tensorFirst_chartwise_quasiIso
    (ha : ∀ U, homotopyEquivalences _ upZ (((chartEval R U).mapHomologicalComplex upZ).map a)) :
    QuasiIso (mapBifunctorMap a (𝟙 M) (curriedTensor _) upZ) := by
  apply presheafQuasiIsoOfEvaluations
  intro U
  let V := chartEval R U
  let T := V.mapHomologicalComplex upZ
  let G := curriedTensor (ModuleCat.{u} (R.obj U))
  let : G.PreservesZeroMorphisms := inferInstanceAs
    (curriedTensor (ModuleCat.{u} (R.obj U))).PreservesZeroMorphisms
  let (P₀ : ModuleCat.{u} (R.obj U)) : (G.obj P₀).PreservesZeroMorphisms := inferInstanceAs
    (tensorLeft P₀).PreservesZeroMorphisms
  let H := curriedTensor (PresheafOfModulesOfCommRing.{u} R)
  let M' := T.obj M
  let B := H.mapBifunctorHomologicalComplex upZ upZ
  let K := (B.obj P).obj M
  let L := (B.obj D).obj M
  let t := (B.map a).app M
  let x := HomologicalComplex₂.total.map (((V.mapHomologicalComplex upZ).mapHomologicalComplex upZ).map t) upZ
  let y := HomologicalComplex₂.total.map t upZ
  obtain ⟨z, hz⟩ := ha U
  have hx : QuasiIso x := by
    let hm := tensorFirstHomotopyEquiv (R := R.obj U) z M'
    have he : hm.hom = x := by
      change mapBifunctorMap z.hom (𝟙 M') G upZ = x
      rw [hz]
      unfold mapBifunctorMap
      rw [((G.mapBifunctorHomologicalComplex upZ upZ).obj _).map_id, Category.comp_id]
      apply congrArg (fun t => HomologicalComplex₂.total.map t upZ)
      ext i j : 2
      rfl
    exact he ▸ (inferInstanceAs (QuasiIso hm.hom))
  have hy : QuasiIso (T.map y) :=
    (quasiIso_iff_of_arrow_mk_iso x (T.map y) (Arrow.isoMk' _ _ (totalImageIso V K) (totalImageIso V L)
      (totalImageMap_naturality V K t).symm)).mp hx
  change QuasiIso (T.map (HomologicalComplex₂.total.map (t ≫ (B.obj D).map (𝟙 M)) upZ))
  rw [(B.obj D).map_id M, Category.comp_id]
  exact hy

variable {X S : Scheme.{u}} (f : X ⟶ S) [Fact (IsField (baseGlobalSections S))]
variable [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]
abbrev siteFoldedBarHKR := (siteScalarBarChainIso f).hom ≫ siteSignedComparison f

/-- Smooth normalized HKR after tensoring even an unbounded and
nonflat coefficient. The target uses actual exterior powers. -/
theorem siteComplexHKR_quasiIso (N : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) ℤ) :
    QuasiIso (mapBifunctorMap (extendMap (siteFoldedBarHKR f) ComplexShape.embeddingDownNat)
      (𝟙 N) (curriedTensor _) upZ) := by
  apply tensorFirst_chartwise_quasiIso
  intro U
  obtain ⟨z, hz⟩ := chartHKRHomotopy f U.unop
  exact ⟨mappedExtendedEquiv (chartEval _ U) z,
    mappedExtendedEquiv_hom (chartEval _ U) (siteFoldedBarHKR f) z hz⟩

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
