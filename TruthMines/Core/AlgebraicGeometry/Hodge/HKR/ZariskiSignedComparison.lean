module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedCapPostExact
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiSignedBar
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiHKRSheaf
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian

/-!
# Gluing the signed HKR map before sheafification

The normalized component maps, with the exact tensor-word convention of
the affine comparison, give one chain map on the affine Zariski basis.
Its compatibility with restriction is the adjoint of the actual affine
naturality square, using the existing restriction maps of relative forms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct ChangeOfRings TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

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

/-- The existing exterior Kähler forms with zero differential, not de Rham's differential. -/
def siteExteriorComplex :
    ChainComplex (PresheafOfModulesOfCommRing (siteRings X)) ℕ where
  X := siteFormsPresheaf f
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp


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


/-- Evaluation in the genuine module category of the sections on an affine chart. -/
abbrev signedChartEvaluation (U : X.AffineZariskiSite) :
    PresheafOfModulesOfCommRing (siteRings X) ⥤ ModuleCat (affineSectionRing U) :=
  PresheafOfModules.evaluation.{u} (siteRings X ⋙ forget₂ CommRingCat RingCat) (op U)

instance signedChartEvaluation_additive (U : X.AffineZariskiSite) :
    (signedChartEvaluation U).Additive :=
  inferInstanceAs ((PresheafOfModules.evaluation.{u}
    (siteRings X ⋙ forget₂ CommRingCat RingCat) (op U)).Additive)

instance signedChartEvaluation_limits (U : X.AffineZariskiSite) :
    PreservesFiniteLimits (signedChartEvaluation U) :=
  inferInstanceAs (PreservesFiniteLimits (PresheafOfModules.evaluation.{u}
    (siteRings X ⋙ forget₂ CommRingCat RingCat) (op U)))

instance signedChartEvaluation_colimits (U : X.AffineZariskiSite) :
    PreservesFiniteColimits (signedChartEvaluation U) :=
  inferInstanceAs (PreservesFiniteColimits (PresheafOfModules.evaluation.{u}
    (siteRings X ⋙ forget₂ CommRingCat RingCat) (op U)))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the actual presheaf bar complex recovers the affine signed complex. -/
def siteSignedBarEvaluation (U : X.AffineZariskiSite) :
    ((signedChartEvaluation U).mapHomologicalComplex (ComplexShape.down ℕ)).obj (siteSignedBar f) ≅
      classicalHochschildComplex (barChartAlgebra f U) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) fun i j h => by
    have hi : j + 1 = i := h
    subst i
    let E := signedChartEvaluation U
    change 𝟙 _ ≫ _ = E.map ((siteSignedBar f).d (j + 1) j) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, siteSignedBar_d]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the exterior complex gives the actual affine Kähler forms complex. -/
def siteExteriorEvaluation (U : X.AffineZariskiSite) :
    ((signedChartEvaluation U).mapHomologicalComplex (ComplexShape.down ℕ)).obj (siteExteriorComplex f) ≅
      affineKahlerFormsComplex (barChartAlgebra f U) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) fun i j _ => by
    let E := signedChartEvaluation U
    let A := barChartAlgebra f U
    change (𝟙 ((affineKahlerFormsComplex A).X i)) ≫ (affineKahlerFormsComplex A).d i j =
      E.map ((siteExteriorComplex f).d i j) ≫ 𝟙 ((affineKahlerFormsComplex A).X j)
    have h : (siteExteriorComplex f).d i j = 0 := rfl
    simp only [affineKahlerFormsComplex_d, h, Functor.map_zero, comp_zero, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated comparison is the actual affine map under the component identities. -/
theorem siteSignedComparison_evaluation (U : X.AffineZariskiSite) :
    (siteSignedBarEvaluation f U).hom ≫ explicitHKRChainMap (barChartAlgebra f U) =
      ((signedChartEvaluation U).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (siteSignedComparison f) ≫ (siteExteriorEvaluation f U).hom := by
  ext n : 1
  change 𝟙 _ ≫ (explicitHKRChainMap (barChartAlgebra f U)).f n =
    (explicitHKRChainMap (barChartAlgebra f U)).f n ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

variable [IsAffine S] [Smooth f]

set_option backward.isDefEq.respectTransparency false in
/-- The normalized comparison is a quasi-isomorphism on every affine chart. -/
theorem siteSignedComparison_evaluation_quasiIso (U : X.AffineZariskiSite) :
    QuasiIso (((signedChartEvaluation U).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (siteSignedComparison f)) := by
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let t := explicitHKRChainMap (barChartAlgebra f U)
  exact (quasiIso_iff_of_arrow_mk_iso _ t
    (Arrow.isoMk' _ t (siteSignedBarEvaluation f U) (siteExteriorEvaluation f U)
      (siteSignedComparison_evaluation f U))).mpr
    (explicitHKRChainMap_quasiIso (barChartAlgebra f U))

set_option backward.isDefEq.respectTransparency false in
/-- Exact chart evaluation sends the map on homology to an isomorphism. -/
theorem siteSignedComparison_homology_app_isIso (n : ℕ) (U : X.AffineZariskiSite) :
    IsIso ((homologyMap (siteSignedComparison f) n).app (op U)) := by
  let E := signedChartEvaluation U
  let C := siteSignedBar f
  let D := siteExteriorComplex f
  let t := siteSignedComparison f
  let g := (E.mapHomologicalComplex (ComplexShape.down ℕ)).map t
  let a := (C.sc n).mapHomologyIso E
  let b := (D.sc n).mapHomologyIso E
  let : QuasiIso g := siteSignedComparison_evaluation_quasiIso f U
  let : IsIso (homologyMap g n) := (quasiIsoAt_iff_isIso_homologyMap g n).mp inferInstance
  let m := E.map (homologyMap t n)
  have h : homologyMap g n ≫ b.hom = a.hom ≫ m :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map t) E
  let : IsIso (a.hom ≫ m) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left a.hom m

set_option backward.isDefEq.respectTransparency false in
/-- The normalized map is a quasi-isomorphism of actual presheaf complexes. -/
theorem siteSignedComparison_quasiIso : QuasiIso (siteSignedComparison f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let m := homologyMap (siteSignedComparison f) n
  let e : (siteSignedBar f).homology n ≅ (siteExteriorComplex f).homology n :=
    PresheafOfModules.isoMk (fun U : X.AffineZariskiSiteᵒᵖ => by
      let : IsIso (m.app U) := siteSignedComparison_homology_app_isIso f n U.unop
      exact asIso (m.app U)) (by intro U V g; exact m.naturality g)
  change IsIso e.hom
  infer_instance

open ResolvedCap (zeroTermIso zeroTermIso_homologyπ mapHomologyIso_hom_π)
open CategoryTheory.Preadditive

/-- Homology of the presheaf exterior complex identifies with its degree term. -/
def siteExteriorHomologyIso (n : ℕ) :
    (siteExteriorComplex f).homology n ≅ siteFormsPresheaf f n :=
  zeroTermIso (siteExteriorComplex f) (fun _ _ => rfl) n

/-- The evaluated signed bar homology is the actual homology of the affine bar. -/
def siteSignedHomologyEvaluation (U : X.AffineZariskiSite) (n : ℕ) :
    (signedChartEvaluation U).obj ((siteSignedBar f).homology n) ≅
      (classicalHochschildComplex (barChartAlgebra f U)).homology n :=
  (((siteSignedBar f).sc n).mapHomologyIso (signedChartEvaluation U)).symm ≪≫
    (homologyFunctor _ _ n).mapIso (siteSignedBarEvaluation f U)

/-- The chartwise native Tor comparison is imported from the genuine affine bar.
Its definition does not use the normalized differential map. -/
def signedChartNativeIso (U : X.AffineZariskiSite) (n : ℕ) :
    nativeSections f n U ≅ ((siteSignedBar f).homology n).obj (op U) :=
  classicalHochschildHomology (barChartAlgebra f U) n ≪≫ (siteSignedHomologyEvaluation f U n).symm

set_option backward.isDefEq.respectTransparency false in
omit [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f] in
/-- The existing zero-differential identification is preserved by exact chart evaluation. -/
theorem siteExteriorHomologyEvaluation (U : X.AffineZariskiSite) (n : ℕ) :
    (((siteExteriorComplex f).sc n).mapHomologyIso (signedChartEvaluation U)).hom ≫
        (signedChartEvaluation U).map (siteExteriorHomologyIso f n).hom =
      homologyMap (siteExteriorEvaluation f U).hom n ≫
        (affineKahlerFormsHomologyIso (barChartAlgebra f U) n).hom := by
  let E := signedChartEvaluation U
  let D := siteExteriorComplex f
  let D' := (E.mapHomologicalComplex (ComplexShape.down ℕ)).obj D
  let A := barChartAlgebra f U
  let e := siteExteriorEvaluation f U
  let b := (D.sc n).mapHomologyIso E
  let z := siteExteriorHomologyIso f n
  let z' := affineKahlerFormsHomologyIso A n
  change b.hom ≫ E.map z.hom = homologyMap e.hom n ≫ z'.hom
  apply (cancel_epi (D'.homologyπ n)).mp
  have hE : D'.homologyπ n ≫ b.hom = ((D.sc n).mapCyclesIso E).hom ≫
      E.map (D.homologyπ n) := mapHomologyIso_hom_π E (D.sc n)
  have hπ : D.homologyπ n ≫ z.hom = D.iCycles n :=
    zeroTermIso_homologyπ D (fun _ _ => rfl) n
  have he : e.hom.f n = 𝟙 _ := rfl
  calc
    D'.homologyπ n ≫ b.hom ≫ E.map z.hom =
        ((D.sc n).mapCyclesIso E).hom ≫ E.map (D.homologyπ n) ≫ E.map z.hom := by
      rw [← Category.assoc, hE, Category.assoc]
    _ = D'.iCycles n := by
      rw [← Functor.map_comp, hπ]
      exact ShortComplex.mapCyclesIso_hom_iCycles (D.sc n) E
    _ = D'.homologyπ n ≫ homologyMap e.hom n ≫ z'.hom := by
      symm
      rw [homologyπ_naturality_assoc]
      change cyclesMap e.hom n ≫ (affineKahlerFormsComplex A).homologyπ n ≫
          (zeroTermIso _ (affineKahlerFormsComplex_d A) n).hom = _
      rw [zeroTermIso_homologyπ, cyclesMap_i, he, Category.comp_id]

/-- Homology of the normalized chain map, viewed in the actual presheaf of forms. -/
def siteSignedFormsIso (n : ℕ) :
    (siteSignedBar f).homology n ≅ siteFormsPresheaf f n := by
  let t := siteSignedComparison f
  let : QuasiIso t := siteSignedComparison_quasiIso f
  let : IsIso (homologyMap t n) := (quasiIsoAt_iff_isIso_homologyMap t n).mp inferInstance
  exact asIso (homologyMap t n) ≪≫ siteExteriorHomologyIso f n

set_option backward.isDefEq.respectTransparency false in
/-- Exact evaluation recovers the normalized map on genuine affine homology. -/
theorem siteSignedFormsIso_evaluation (U : X.AffineZariskiSite) (n : ℕ) :
    (signedChartEvaluation U).map (siteSignedFormsIso f n).hom =
      (siteSignedHomologyEvaluation f U n).hom ≫ explicitFormsHom (barChartAlgebra f U) n := by
  let E := signedChartEvaluation U
  let C := siteSignedBar f
  let D := siteExteriorComplex f
  let A := barChartAlgebra f U
  let t := siteSignedComparison f
  let g := (E.mapHomologicalComplex (ComplexShape.down ℕ)).map t
  let a := (C.sc n).mapHomologyIso E
  let b := (D.sc n).mapHomologyIso E
  let j := siteSignedBarEvaluation f U
  let k := siteExteriorEvaluation f U
  let z := siteExteriorHomologyIso f n
  let z' := affineKahlerFormsHomologyIso A n
  have ht : homologyMap g n ≫ b.hom = a.hom ≫ E.map (homologyMap t n) :=
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map t) E
  have hk : homologyMap j.hom n ≫ homologyMap (explicitHKRChainMap A) n =
      homologyMap g n ≫ homologyMap k.hom n := by
    simpa only [homologyMap_comp] using congrArg (fun q => homologyMap q n)
      (siteSignedComparison_evaluation f U)
  apply (cancel_epi a.hom).mp
  change a.hom ≫ E.map (homologyMap t n ≫ z.hom) =
    a.hom ≫ (a.inv ≫ homologyMap j.hom n) ≫ homologyMap (explicitHKRChainMap A) n ≫ z'.hom
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% ht]
  have hz : b.hom ≫ E.map z.hom = homologyMap k.hom n ≫ z'.hom :=
    siteExteriorHomologyEvaluation f U n
  calc
    _ = homologyMap g n ≫ homologyMap k.hom n ≫ z'.hom :=
      congrArg (fun m => homologyMap g n ≫ m) hz
    _ = _ := by rw [← reassoc_of% hk]

set_option backward.isDefEq.respectTransparency false in
/-- On every affine chart the intrinsic Tor comparison exhibits the degree sign. -/
theorem signedChartNativeIso_on_forms (U : X.AffineZariskiSite) (n : ℕ) :
    (signedChartNativeIso f U n).hom ≫ (siteSignedFormsIso f n).hom.app (op U) =
      (-1 : ℤ) ^ n • (siteIntrinsicHKR f U n).hom := by
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let A := barChartAlgebra f U
  let e := siteSignedHomologyEvaluation f U n
  let w := signedChartNativeIso f U n
  change w.hom ≫ (signedChartEvaluation U).map (siteSignedFormsIso f n).hom = _
  rw [siteSignedFormsIso_evaluation]
  change ((classicalHochschildHomology A n).hom ≫ e.inv) ≫
      e.hom ≫ explicitFormsHom A n = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [normalizedFormsHom_to_native, comp_zsmul]
  change (-1 : ℤ) ^ n • ((classicalHochschildHomology A n).hom ≫
    (classicalHochschildHomology A n).inv ≫ (siteIntrinsicHKR f U n).hom) = _
  rw [Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The individually specified affine bar-resolution isomorphisms glue to native
diagonal Tor. Naturality is detected after the normalized form comparison. -/
def siteSignedNativeIso (n : ℕ) :
    siteNativePresheaf f n ≅ (siteSignedBar f).homology n :=
  PresheafOfModules.isoMk (fun U : X.AffineZariskiSiteᵒᵖ => signedChartNativeIso f U.unop n) (by
    intro U V g
    let R := siteRings X ⋙ forget₂ CommRingCat RingCat
    let F := ModuleCat.restrictScalars (R.map g).hom
    let N := siteNativePresheaf f n
    let H := (siteSignedBar f).homology n
    let q := (siteSignedFormsIso f n).hom
    let wU := signedChartNativeIso f U.unop n
    let wV := signedChartNativeIso f V.unop n
    let p := (siteHKRIso f n).hom
    change N.map g ≫ F.map wV.hom = wU.hom ≫ H.map g
    have : IsIso (q.app V) := by
      change IsIso ((signedChartEvaluation V.unop).map q)
      infer_instance
    apply (cancel_mono (F.map (q.app V))).mp
    simp only [Category.assoc]
    rw [← F.map_comp, q.naturality g, ← Category.assoc,
      signedChartNativeIso_on_forms f V.unop n, signedChartNativeIso_on_forms f U.unop n,
      Functor.map_zsmul, comp_zsmul, zsmul_comp]
    change (-1 : ℤ) ^ n • (N.map g ≫ F.map (p.app V)) =
      (-1 : ℤ) ^ n • (p.app U ≫ (siteFormsPresheaf f n).map g)
    rw [p.naturality g])

set_option backward.isDefEq.respectTransparency false in
/-- The signed form comparison is the native HKR map after the independent bar
identification; its sign is the sign of the chosen affine bar convention. -/
theorem siteSignedNativeIso_on_forms (n : ℕ) :
    (siteSignedNativeIso f n).hom ≫ (siteSignedFormsIso f n).hom =
      (-1 : ℤ) ^ n • (siteHKRIso f n).hom := by
  apply PresheafOfModules.hom_ext
  intro U
  let E := signedChartEvaluation U.unop
  change (signedChartNativeIso f U.unop n).hom ≫ (siteSignedFormsIso f n).hom.app U =
    E.map ((-1 : ℤ) ^ n • (siteHKRIso f n).hom)
  rw [Functor.map_zsmul]
  exact signedChartNativeIso_on_forms f U.unop n


end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
