module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteJets
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EnvelopeCoefficientDescent

/-! # The coherent right-tensored infinitesimal diagonal sequence on the affine site

Its two arrows are maps of modules over the *entire varying enveloping
algebra*. In particular the short exact sequences on different charts are
restrictions of a single short exact sequence, not unrelated local Ext classes.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR SignedBar DiagonalDegreeOne
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul
  envelopeJetAlg envelopeJetComm groundJetComm groundEnvelopeJetTower groundRightJetTower

/-- The actual map from the conormal to the first neighborhood commutes
with restriction of *all* Kähler forms, not only exact forms. -/
theorem rightConormal_res {U V : X.AffineZariskiSite} (g : V ⟶ U)
    (v : (siteDifferentials f).obj (op U)) :
    ((siteJetRings f).map g.op) (rightConormal (barChartAlgebra f U) v) =
      rightConormal (barChartAlgebra f V) ((siteDifferentials f).map g.op v) := by
  letI := siteGroundAlgebra f U
  letI := siteGroundAlgebra f V
  let A := barChartAlgebra f U
  let B := barChartAlgebra f V
  let e := (barChartHom f g).hom
  let k := baseGlobalSections S
  have H (a : A) (j : principalParts k A) :
      principalMap e (rightJetEntry A a * j) = rightJetEntry B (e a) * principalMap e j := by
    rw [map_mul]
    apply congrArg (· * principalMap e j)
    change principalMap e (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] a)) = _
    rw [principalMap_mk, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hz : (show Ω[A⁄k] from v) ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  change principalMap e (rightConormal A v) = rightConormal B ((siteDifferentials f).map g.op v)
  refine Submodule.span_induction (p := fun z _ =>
    principalMap e (rightConormal A z) = rightConormal B ((siteDifferentials f).map g.op z))
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, rfl⟩
    refine (principalMap_conormalInclusion_D e a).trans ?_
    exact congrArg (rightConormal B)
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
        (siteGroundNat f) g.op a).symm
  · simp only [map_zero]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro a z _ ih
    have hs : ((siteDifferentials f).map g.op) (a • z) =
        e a • (show Ω[B⁄k] from ((siteDifferentials f).map g.op) z) :=
      ((siteDifferentials f).map g.op).hom.map_smul a z
    rw [hs]
    have hA : rightConormal A (a • z) = rightJetEntry A a * rightConormal A z :=
      conormalInclusion_right_smul k A a z
    have hB (w : Ω[B⁄k]) : rightConormal B (e a • w) = rightJetEntry B (e a) * rightConormal B w :=
      conormalInclusion_right_smul k B (e a) w
    rw [hA, hB, H, ih]

variable (M : PresheafOfModulesOfCommRing (siteRings X))

/-- Inclusion in the chart diagram, with the monoidal relative cotangent
tensor in its domain. -/
def chartConormal (U : X.AffineZariskiSite) :
    ((GlobalHKR.restrictSiteFold f).obj (siteDifferentials f ⊗ M)).obj (op U) ⟶
      ((siteJetCoefficient f).obj M).obj (op U) :=
  coefficientConormal (barChartAlgebra f U) (M.obj (op U)) ≫ (siteJetCoefficientIso f M U).inv

/-- Augmentation on one chart, with both endpoint actions retained. -/
def chartReduction (U : X.AffineZariskiSite) :
    ((siteJetCoefficient f).obj M).obj (op U) ⟶ ((GlobalHKR.restrictSiteFold f).obj M).obj (op U) :=
  (siteJetCoefficientIso f M U).hom ≫ coefficientReduction (barChartAlgebra f U) (M.obj (op U))

theorem chartConormal_tmul (U : X.AffineZariskiSite)
    (v : (siteDifferentials f).obj (op U)) (m : M.obj (op U)) :
    chartConormal f M U (v ⊗ₜ[(siteRings X).obj (op U)] m) =
      siteJetTmul f M U (rightConormal (barChartAlgebra f U) v) m := by
  apply (siteJetCoefficientIso f M U).toLinearEquiv.injective
  change (siteJetCoefficientIso f M U).hom ((siteJetCoefficientIso f M U).inv
      (coefficientConormal (barChartAlgebra f U) (M.obj (op U)) _)) = _
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
  rfl

theorem chartReduction_tmul (U : X.AffineZariskiSite)
    (j : (siteJetRings f).obj (op U)) (m : M.obj (op U)) :
    chartReduction f M U (siteJetTmul f M U j m) =
      rightReduction (barChartAlgebra f U) j • m := rfl

/-- Global conormal map as a single morphism rather than local extension classes. -/
def siteCoefficientConormal :
    (GlobalHKR.restrictSiteFold f).obj (siteDifferentials f ⊗ M) ⟶ (siteJetCoefficient f).obj M :=
  PresheafOfModulesOfCommRing.homMk (fun U => chartConormal f M U.unop) (by
    intro U V g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (chartConormal f M V.unop) (((siteDifferentials f ⊗ M).map g) x) =
      (((siteJetCoefficient f).obj M).map g) ((chartConormal f M U.unop) x)
    induction (show ((siteDifferentials f).obj U) ⊗[(siteRings X).obj U] (M.obj U) from x)
      using TensorProduct.inductionOn with
    | tmul v m =>
      change chartConormal f M V.unop (((siteDifferentials f).map g v) ⊗ₜ[(siteRings X).obj V]
        (M.map g m)) = ((siteJetCoefficient f).obj M).map g (chartConormal f M U.unop _)
      rw [chartConormal_tmul, chartConormal_tmul]
      refine (congrArg (fun j => siteJetTmul f M V.unop j (M.map g m))
        (rightConormal_res f g.unop v).symm).trans ?_
      exact (siteJetTmul_res f M g.unop _ m).symm
    | add x y hx hy => simp only [map_add, hx, hy])


/-- Augmentation of the jet diagram, natural even for a nonflat coefficient. -/
def siteCoefficientReduction :
    (siteJetCoefficient f).obj M ⟶ (GlobalHKR.restrictSiteFold f).obj M :=
  PresheafOfModulesOfCommRing.homMk (fun U => chartReduction f M U.unop) (by
    intro U V g
    letI := siteGroundAlgebra f U.unop
    letI := siteGroundAlgebra f V.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let R := (siteRings X).obj U
    let J := (siteJetRings f).obj U
    let a := ((siteJetRightRings f).app U).hom
    let B := (ModuleCat.restrictScalars a).obj (ModuleCat.of J J)
    change (chartReduction f M V.unop) ((((siteJetCoefficient f).obj M).map g) x) =
      (M.map g) ((chartReduction f M U.unop) x)
    induction (show B ⊗[R] (M.obj U) from x) using TensorProduct.inductionOn with
    | tmul j m =>
      change chartReduction f M V.unop ((((siteJetCoefficient f).obj M).map g)
        (siteJetTmul f M U.unop j m)) = M.map g (chartReduction f M U.unop (siteJetTmul f M U.unop j m))
      refine (congrArg (fun t => chartReduction f M V.unop t)
        (siteJetTmul_res f M g.unop j m)).trans ?_
      rw [chartReduction_tmul, chartReduction_tmul]
      refine (congrArg (fun b : (siteRings X).obj V => b • (show M.obj V from M.map g m))
        (principalAugmentation_natural (barChartHom f g.unop).hom j)).trans ?_
      exact ((M.map g).hom.map_smul _ m).symm
    | add x y hx hy => simp only [map_add, hx, hy])

/-- A single sequence of diagrams; the second endpoint acts on every tensor. -/
def siteCoefficientSequence : ShortComplex (PresheafOfModulesOfCommRing (siteTensorEnvelope f)) :=
  ShortComplex.mk (siteCoefficientConormal f M) (siteCoefficientReduction f M) (by
    ext U : 1
    change (coefficientConormal _ _ ≫ (siteJetCoefficientIso f M U.unop).inv) ≫
      ((siteJetCoefficientIso f M U.unop).hom ≫ coefficientReduction _ _) = 0
    rw [Category.assoc, Iso.inv_hom_id_assoc, coefficientConormal_reduction])

/-- Evaluation at any chart gives the genuine right-tensored first neighborhood. -/
def siteCoefficientSequenceIso (U : X.AffineZariskiSiteᵒᵖ) :
    (siteCoefficientSequence f M).map (PresheafOfModules.evaluation _ U) ≅
      coefficientSequence (barChartAlgebra f U.unop) (M.obj U) :=
  ShortComplex.isoMk (Iso.refl _) (siteJetCoefficientIso f M U.unop) (Iso.refl _) (by
    change 𝟙 _ ≫ coefficientConormal _ _ =
      (coefficientConormal _ _ ≫ (siteJetCoefficientIso f M U.unop).inv) ≫
        (siteJetCoefficientIso f M U.unop).hom
    simp) (by
    change (siteJetCoefficientIso f M U.unop).hom ≫ coefficientReduction _ _ =
      ((siteJetCoefficientIso f M U.unop).hom ≫ coefficientReduction _ _) ≫ 𝟙 _
    simp)

open CategoryTheory.Limits

/-- The global diagram sequence is short exact, even when the coefficient
is not flat. This follows by checking the kernel and cokernel universally
under the jointly conservative evaluation functors. -/
theorem siteCoefficientSequence_shortExact : (siteCoefficientSequence f M).ShortExact := by
  let Q := siteCoefficientSequence f M
  have h (U : X.AffineZariskiSiteᵒᵖ) :
      (Q.map (PresheafOfModules.evaluation _ U)).ShortExact :=
    (ShortComplex.shortExact_iff_of_iso (siteCoefficientSequenceIso f M U)).mpr
      (coefficientSequence_shortExact _ _)
  have hk : IsLimit (KernelFork.ofι Q.f Q.zero) :=
    PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun U =>
      (isLimitMapConeForkEquiv' (PresheafOfModules.evaluation _ U) Q.zero).symm
        (h U).fIsKernel)
  have hc : IsColimit (CokernelCofork.ofπ Q.g Q.zero) :=
    PresheafOfModules.evaluationJointlyReflectsColimits _ _ (fun U =>
      (isColimitMapCoconeCoforkEquiv' (PresheafOfModules.evaluation _ U) Q.zero).symm
        (h U).gIsCokernel)
  exact { exact := Q.exact_of_f_is_kernel hk, mono_f := mono_of_isLimit_fork hk,
          epi_g := epi_of_isColimit_cofork hc }

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
