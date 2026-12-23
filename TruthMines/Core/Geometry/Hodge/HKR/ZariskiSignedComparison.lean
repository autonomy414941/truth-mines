module

public import TruthMines.Core.Geometry.Hodge.HKR.OrdinarySignedBarHKR

/-!
# Gluing the signed HKR map before sheafification

The normalized component maps, with the exact tensor-word convention of
the affine comparison, give one chain map on the affine Zariski basis.
Its compatibility with restriction is the adjoint of the actual affine
naturality square, using the existing restriction maps of relative forms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct ChangeOfRings TruthMines.Core.Geometry.Hodge.Hochschild

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR

open SignedBar EtaleHKR

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)

local instance groundSectionsField {S : Scheme.{u}} [h : Fact (IsField (baseGlobalSections S))] :
    Field (baseGlobalSections S) := h.out.toField

variable [Fact (IsField (baseGlobalSections S))]

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary étale form restriction is the adjoint of the
differential map in the normalized affine HKR square. -/
theorem siteFormRes_eq_affineAdjoint {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) :
    siteFormRes f e n =
      (ModuleCat.extendRestrictScalarsAdj (rf (barChartHom f e))).homEquiv _ _
        (formsChangeLevel (barChartHom f e) n) := by
  let A := affineSectionRing U
  let B := affineSectionRing V
  let R := baseGlobalSections S
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  let g := barChartHom f e
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  let w := exteriorPower.ιMulti A n v
  change (etaleFormsBaseChangeIso R A B n).hom
      ((1 : B) ⊗ₜ[A,algebraMap A B] (show siteForms f n U from w)) =
    formsChangeLevel g n ((1 : B) ⊗ₜ[A,rf g] (show siteForms f n U from w))
  rw [etaleFormsBaseChangeIso_one]
  change etaleFormsBaseChange R A B n ((1 : B) ⊗ₜ[A] w) =
    exteriorPower.map n (kahlerTensorChange g) (exteriorBaseChange A B Ω[A⁄R] n
      ((extendScalarsTensorIso (B := B) (siteForms f n U)).hom ((1 : B) ⊗ₜ[A,rf g] w)))
  have h := extendScalarsTensorIso_tmul (siteForms f n U) (1 : B) w
  rw [h]
  unfold w
  rw [etaleFormsBaseChange_tmul_wedge, exteriorBaseChange_tmul_ιMulti]
  simp only [one_smul]
  change _ = exteriorPower.map n (KaehlerDifferential.mapBaseChange R A B)
    (exteriorPower.ιMulti B n (fun i => (1 : B) ⊗ₜ[A] v i))
  rw [exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti B n)
  funext j
  change KaehlerDifferential.map R R A B (v j) =
    KaehlerDifferential.mapBaseChange R A B ((1 : B) ⊗ₜ[A] v j)
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]

variable [CharZero (baseGlobalSections S)]

set_option backward.isDefEq.respectTransparency false in
/-- The actual affine normalized map is a map of presheaves in each degree. -/
def siteSignedComparisonLevel (n : ℕ) : siteSignedBarTerm f n ⟶ siteFormsPresheaf f n where
  app U := (explicitHKRChainMap (barChartAlgebra f U.unop)).f n
  naturality {U V} e := by
    let g := barChartHom f e.unop
    let E := ModuleCat.extendRestrictScalarsAdj (rf g)
    change signedBarRestriction g n ≫ (ModuleCat.restrictScalars (rf g)).map
        ((explicitHKRChainMap (barChartAlgebra f V.unop)).f n) =
      (explicitHKRChainMap (barChartAlgebra f U.unop)).f n ≫ siteFormRes f e.unop n
    rw [siteFormRes_eq_affineAdjoint f]
    apply (E.homEquiv _ _).symm.injective
    rw [E.homEquiv_naturality_right_symm, E.homEquiv_naturality_left_symm]
    change (E.homEquiv _ _).symm ((E.homEquiv _ _) (nextClassicalLevel g n)) ≫ _ =
      _ ≫ (E.homEquiv _ _).symm ((E.homEquiv _ _) (formsChangeLevel g n))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg (fun a => a.f n) (explicitHKRChainMap_natural g)

set_option backward.isDefEq.respectTransparency false in
/-- The actual affine factorial map glued on the small Zariski site. -/
def siteSignedComparison : siteSignedBar f ⟶ siteExteriorComplex f :=
  ChainComplex.ofHom (siteSignedComparisonLevel f) fun n => by
    apply PresheafOfModules.hom_ext
    intro U
    have hForm : (siteExteriorComplex f).d (n + 1) n = 0 := rfl
    simp only [PresheafOfModules.comp_app, hForm, siteSignedBar_d, PresheafOfModules.zero_app]
    let A := barChartAlgebra f U.unop
    let t := explicitHKRChainMap A
    change t.f (n + 1) ≫ 0 = (classicalHochschildComplex A).d (n + 1) n ≫ t.f n
    simpa only [affineKahlerFormsComplex_d] using t.comm (n + 1) n

end TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR
