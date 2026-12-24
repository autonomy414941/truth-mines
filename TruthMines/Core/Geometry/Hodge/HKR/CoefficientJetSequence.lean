module

public import TruthMines.Core.Geometry.Hodge.HKR.KernelExtensionTensor
public import TruthMines.Core.Geometry.Hodge.HKR.DerivedCoefficientCharacter
public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahSheafPrincipalSequence

/-! # The nonreduced first principal-parts term under the two-ended kernel action

The middle term must use the right endpoint before reducing by the
square of the diagonal ideal. In particular this comparison retains
the conormal direction. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR GlobalHKR.DiagramExtension ZariskiHKR Atiyah
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem jetRight_composite : siteEnvelopeRight f ≫ siteJetQuotientRings f = siteJetRightRings f := by
  ext U z
  rfl

variable (N M : PresheafOfModulesOfCommRing.{u} (siteRings X))

/-- A coefficient applied to the first infinitesimal neighborhood is
the first neighborhood of the tensor coefficient, still as a module
over the whole two-ended algebra. -/
def extendedJetMiddle :
    (siteJetCoefficient f).obj N ⊗ (diagramExtension (siteEnvelopeRight f)).obj M ≅
      (siteJetCoefficient f).obj (N ⊗ M) := by
  let a := siteEnvelopeRight f
  let q := siteJetQuotientRings f
  let s := siteJetRightRings f
  let Q := PresheafOfModulesOfCommRing.restrictScalars q
  let A := (diagramExtension s).obj N
  exact scalarProjectionDiagram q A ((diagramExtension a).obj M) ≪≫
    Q.mapIso (((tensorLeft A).mapIso (extendCompTo a q s (jetRight_composite f) M)) ≪≫
      (extendTensorDiagram s N M).symm)

/-- On a pure tensor, the leading jet scalar survives unchanged. -/
theorem extendedJetMiddle_tmul (U : X.AffineZariskiSiteᵒᵖ)
    (j : (siteJetRings f).obj U) (n : N.obj U) (m : M.obj U) :
    ((extendedJetMiddle f N M).hom.app U)
      ((siteJetTmul f N U.unop j n) ⊗ₜ[(siteTensorEnvelope f).obj U] unitTensor (siteEnvelopeRight f) M U m) =
      siteJetTmul f (N ⊗ M) U.unop j (n ⊗ₜ[(siteRings X).obj U] m) := by
  let a := siteEnvelopeRight f
  let q := siteJetQuotientRings f
  let s := siteJetRightRings f
  let A := (diagramExtension s).obj N
  let T := (diagramExtension a).obj M
  let p : A.obj U := siteJetTmul f N U.unop j n
  let t := unitTensor a M U m
  let F := (extendCompTo a q s (jetRight_composite f) M).hom.app U
  let G := (extendTensorDiagram s N M).inv.app U
  have h := scalarProjectionChart_tmul (q.app U).hom (A.obj U) (T.obj U) p t
  change G (((tensorLeft (A.obj U)).map F) ((scalarProjectionChart (q.app U).hom (A.obj U) (T.obj U)).hom _)) = _
  rw [h]
  change G (p ⊗ₜ[(siteJetRings f).obj U] (F (unitTensor q T U t))) = _
  rw [show F (unitTensor q T U t) = unitTensor s M U m from extendCompTo_unit a q s (jetRight_composite f) M U m]
  exact extendTensorDiagram_inv_generator s N M U j n m

/-- Inverse comparison on generators, as a module through the left
endpoint. This formula tests its full jet, including nilpotents. -/
theorem extendedJetMiddle_inv (U : X.AffineZariskiSiteᵒᵖ)
    (j : (siteJetRings f).obj U) (n : N.obj U) (m : M.obj U) :
    ((extendedJetMiddle f N M).inv.app U) (siteJetTmul f (N ⊗ M) U.unop j (n ⊗ₜ[(siteRings X).obj U] m)) =
      (siteJetTmul f N U.unop j n) ⊗ₜ[(siteTensorEnvelope f).obj U] unitTensor (siteEnvelopeRight f) M U m := by
  let e := (PresheafOfModules.evaluation _ U).mapIso (extendedJetMiddle f N M)
  exact e.toLinearEquiv.symm_apply_eq.mpr (extendedJetMiddle_tmul f N M U j n m).symm

abbrev diagonalCoefficient (T : PresheafOfModulesOfCommRing.{u} (siteRings X)) :=
  diagramDiagonalKernelIso _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) M T

abbrev actJets := (siteCoefficientSequence f N).map (siteUnreduced f M)

abbrev actJetRight : (basisFirstJetSequence f (N ⊗ M)).X₃ ≅ (actJets f N M).X₃ :=
  foldLeftBasisIso f (N ⊗ M) ≪≫ (diagonalCoefficient f M N).symm

abbrev actJetLeft : (basisFirstJetSequence f (N ⊗ M)).X₁ ≅ (actJets f N M).X₁ :=
  foldLeftBasisIso f (siteDifferentials f ⊗ (N ⊗ M)) ≪≫
    (α_ (siteDifferentials f) N M).symm ≪≫ (diagonalCoefficient f M (siteDifferentials f ⊗ N)).symm

abbrev actJetMid : (basisFirstJetSequence f (N ⊗ M)).X₂ ≅ (actJets f N M).X₂ :=
  (PresheafOfModulesOfCommRing.restrictScalars (siteEnvelopeLeft f)).mapIso (extendedJetMiddle f N M).symm

theorem actJetRight_tmul (U : X.AffineZariskiSiteᵒᵖ) (n : N.obj U) (m : M.obj U) :
    ((actJetRight f N M).hom.app U) (n ⊗ₜ[(siteRings X).obj U] m) =
      (show ((restrictSiteFold f).obj N).obj U from n) ⊗ₜ[(siteTensorEnvelope f).obj U] unitTensor (siteEnvelopeRight f) M U m :=
  diagonalKernelIso_inv_tmul ((siteEnvelopeLeft f).app U).hom ((siteEnvelopeRight f).app U).hom
    ((siteFoldRings f).app U).hom (congrArg CommRingCat.Hom.hom (NatTrans.congr_app (envelopeLeft_fold f) U))
    (congrArg CommRingCat.Hom.hom (NatTrans.congr_app (envelopeRight_fold f) U)) (M.obj U) _ _ m

theorem actJetLeft_tmul (U : X.AffineZariskiSiteᵒᵖ) (v : (siteDifferentials f).obj U)
    (n : N.obj U) (m : M.obj U) :
    ((actJetLeft f N M).hom.app U) (v ⊗ₜ[(siteRings X).obj U] (n ⊗ₜ[(siteRings X).obj U] m)) =
      (show ((restrictSiteFold f).obj (siteDifferentials f ⊗ N)).obj U from v ⊗ₜ[(siteRings X).obj U] n)
        ⊗ₜ[(siteTensorEnvelope f).obj U] unitTensor (siteEnvelopeRight f) M U m :=
  diagonalKernelIso_inv_tmul ((siteEnvelopeLeft f).app U).hom ((siteEnvelopeRight f).app U).hom
    ((siteFoldRings f).app U).hom (congrArg CommRingCat.Hom.hom (NatTrans.congr_app (envelopeLeft_fold f) U))
    (congrArg CommRingCat.Hom.hom (NatTrans.congr_app (envelopeRight_fold f) U)) (M.obj U) _ _ m

theorem actJets_conormal :
    (actJetLeft f N M).hom ≫ (actJets f N M).f =
      (basisFirstJetSequence f (N ⊗ M)).f ≫ (actJetMid f N M).hom := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let R := (siteRings X).obj U
  let L := ((actJetLeft f N M).hom ≫ (actJets f N M).f).app U
  let H := ((basisFirstJetSequence f (N ⊗ M)).f ≫ (actJetMid f N M).hom).app U
  change L z = H z
  induction (show (siteDifferentials f).obj U ⊗[R] (N ⊗ M).obj U from z) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v t =>
    induction (show N.obj U ⊗[R] M.obj U from t) using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul n m =>
      change (actJets f N M).f.app U (((actJetLeft f N M).hom.app U)
          (v ⊗ₜ[R] (n ⊗ₜ[R] m))) =
        ((extendedJetMiddle f N M).inv.app U)
          (chartConormal f (N ⊗ M) U.unop (v ⊗ₜ[R] (n ⊗ₜ[R] m)))
      rw [actJetLeft_tmul, chartConormal_tmul, extendedJetMiddle_inv]
      change (chartConormal f N U.unop (v ⊗ₜ[R] n)) ⊗ₜ[(siteTensorEnvelope f).obj U]
        unitTensor (siteEnvelopeRight f) M U m = _
      rw [chartConormal_tmul]

theorem actJets_reduction :
    (actJetMid f N M).hom ≫ (actJets f N M).g =
      (basisFirstJetSequence f (N ⊗ M)).g ≫ (actJetRight f N M).hom := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let R := (siteRings X).obj U
  let J := (siteJetRings f).obj U
  let a := ((siteJetRightRings f).app U).hom
  let B := (ModuleCat.restrictScalars a).obj (ModuleCat.of J J)
  let L := ((actJetMid f N M).hom ≫ (actJets f N M).g).app U
  let H := ((basisFirstJetSequence f (N ⊗ M)).g ≫ (actJetRight f N M).hom).app U
  change L z = H z
  induction (show B ⊗[R] (N ⊗ M).obj U from z) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul j t =>
    induction (show N.obj U ⊗[R] M.obj U from t) using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul n m =>
      change (actJets f N M).g.app U (((extendedJetMiddle f N M).inv.app U)
          (siteJetTmul f (N ⊗ M) U.unop j (n ⊗ₜ[R] m))) =
        ((actJetRight f N M).hom.app U) (chartReduction f (N ⊗ M) U.unop
          (siteJetTmul f (N ⊗ M) U.unop j (n ⊗ₜ[R] m)))
      rw [extendedJetMiddle_inv, chartReduction_tmul]
      let b : R := rightReduction (barChartAlgebra f U.unop) j
      change _ = ((actJetRight f N M).hom.app U) (b • (n ⊗ₜ[R] m))
      rw [TensorProduct.smul_tmul', actJetRight_tmul]
      change (show ((restrictSiteFold f).obj N).obj U from chartReduction f N U.unop (siteJetTmul f N U.unop j n))
        ⊗ₜ[(siteTensorEnvelope f).obj U] unitTensor (siteEnvelopeRight f) M U m = _
      rw [chartReduction_tmul]

/-- Coefficient action carries the actual two-ended extension to the
left-module first jet of the tensor coefficient, even when neither
coefficient is flat. Both maps, not just the middle terms, agree. -/
def coefficientJetSequenceIso :
    basisFirstJetSequence f (N ⊗ M) ≅ actJets f N M :=
  ShortComplex.isoMk (actJetLeft f N M) (actJetMid f N M) (actJetRight f N M)
    (actJets_conormal f N M) (actJets_reduction f N M)

theorem actJets_shortExact : (actJets f N M).ShortExact :=
  ShortComplex.shortExact_of_iso (coefficientJetSequenceIso f N M) (basisFirstJetSequence_shortExact f _)

/-- The extension classes agree through the two endpoint identifications
of the sequence isomorphism, in native Yoneda Ext (not just fibers). -/
theorem actJets_extClass :
    (basisFirstJetSequence_shortExact f (N ⊗ M)).extClass.comp
        (CategoryTheory.Abelian.Ext.mk₀ (actJetLeft f N M).hom) (add_zero 1) =
      (CategoryTheory.Abelian.Ext.mk₀ (actJetRight f N M).hom).comp
        (actJets_shortExact f N M).extClass (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality _ _ (coefficientJetSequenceIso f N M).hom

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
