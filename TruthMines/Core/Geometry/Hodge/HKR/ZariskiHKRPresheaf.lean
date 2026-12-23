module

public import TruthMines.Core.Geometry.Hodge.HKR.EtaleHKRCap
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf

/-!
# Native affine HKR on the small Zariski site

For a smooth scheme over an affine base, ordinary diagonal Tor on
affine opens, with the native localization maps, is a presheaf of
modules. Its intrinsic HKR comparison is a presheaf isomorphism with
the exterior powers of the relative differential presheaf. The
Kähler morphisms on the latter are the maps in Mathlib's universal
differential construction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings
open TruthMines.Core.Geometry.Hodge.Hochschild TruthMines.Core.Geometry.Hodge.Hochschild.EtaleHKR

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The ring of sections of an affine open. -/
abbrev affineSectionRing (U : X.AffineZariskiSite) : CommRingCat := Γ(X, U.toOpens)
/-- The ring of global sections of the ground scheme. -/
abbrev baseGlobalSections (S : Scheme.{u}) : CommRingCat := Γ(S, ⊤)

/-- The structure algebra on sections over an affine open. -/
def groundMap (U : X.AffineZariskiSite) : baseGlobalSections S ⟶ affineSectionRing U :=
  f.appLE ⊤ U.toOpens (by simp)

/-- The actual restriction homomorphism on sections. -/
def siteRes {U V : X.AffineZariskiSite} (e : V ⟶ U) : affineSectionRing U ⟶ affineSectionRing V :=
  X.presheaf.map (Scheme.AffineZariskiSite.toOpensFunctor X |>.map e).op

/-- The structure homomorphisms commute with restriction. -/
theorem groundMap_res {U V : X.AffineZariskiSite} (e : V ⟶ U) :
    groundMap f U ≫ siteRes e = groundMap f V :=
  f.appLE_map _ _

/-- The ground algebra structure on each affine ring. -/
abbrev siteGroundAlgebra (U : X.AffineZariskiSite) : Algebra (baseGlobalSections S) (affineSectionRing U) :=
  (groundMap f U).hom.toAlgebra

/-- The algebra structure given by a basic-open restriction. -/
abbrev siteResAlgebra {U V : X.AffineZariskiSite} (e : V ⟶ U) : Algebra (affineSectionRing U) (affineSectionRing V) :=
  (siteRes e).hom.toAlgebra

/-- Restrictions form a tower of algebras with the ground sections. -/
theorem siteResTower {U V : X.AffineZariskiSite} (e : V ⟶ U) :
    letI := siteGroundAlgebra f U
    letI := siteGroundAlgebra f V
    letI := siteResAlgebra e
    IsScalarTower (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  apply IsScalarTower.of_algebraMap_eq'
  exact (congrArg CommRingCat.Hom.hom (groundMap_res f e)).symm

/-- Every arrow of the small affine site is a basic open restriction and is étale. -/
theorem siteResEtale {U V : X.AffineZariskiSite} (e : V ⟶ U) :
    letI := siteResAlgebra e
    Algebra.Etale (affineSectionRing U) (affineSectionRing V) := by
  obtain ⟨s, hs⟩ := e.le
  have h : U.basicOpen s = V := Subtype.ext hs
  subst V
  have he : e = homOfLE (U.basicOpen_le s) := Subsingleton.elim _ _
  subst e
  let := siteResAlgebra (homOfLE (U.basicOpen_le s))
  have : IsLocalization.Away s (affineSectionRing (U.basicOpen s)) := U.2.isLocalization_basicOpen s
  exact Algebra.Etale.of_isLocalizationAway s

/-- The affine section rings of a smooth morphism to an affine base are smooth. -/
theorem siteGroundSmooth [IsAffine S] [Smooth f] (U : X.AffineZariskiSite) :
    letI := siteGroundAlgebra f U
    Algebra.Smooth (baseGlobalSections S) (affineSectionRing U) := by
  exact f.smooth_appLE (isAffineOpen_top S) U.2 (by simp)

/-- Ordinary diagonal Tor on each affine section ring. -/
def nativeSections (n : ℕ) (U : X.AffineZariskiSite) : ModuleCat (affineSectionRing U) :=
  letI := siteGroundAlgebra f U
  relative (baseGlobalSections S) (affineSectionRing U) n

/-- The native Tor base-change map induces the restriction on a unit tensor. -/
def nativeRes {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) :
    nativeSections f n U ⟶ (ModuleCat.restrictScalars (siteRes e).hom).obj (nativeSections f n V) := by
  letI := siteGroundAlgebra f U
  letI := siteGroundAlgebra f V
  letI := siteResAlgebra e
  letI := siteResTower f e
  letI := siteResEtale e
  exact (ModuleCat.extendRestrictScalarsAdj (siteRes e).hom).homEquiv _ _
    (baseChangeMap (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the native restriction using the genuine Tor base-change map. -/
theorem nativeRes_on_one {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ)
    (x : nativeSections f n U) :
    letI := siteGroundAlgebra f U
    letI := siteGroundAlgebra f V
    letI := siteResAlgebra e
    letI := siteResTower f e
    letI := siteResEtale e
    (nativeRes f e n) x =
      baseChangeMap (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n ((1 : affineSectionRing V) ⊗ₜ[affineSectionRing U,(siteRes e).hom] x) := by
  rfl

/-- Exterior Kähler forms on an affine chart, relative to the constant
ring of global ground sections. For an affine ground scheme this is
the system of relative forms over that scheme. -/
abbrev siteForms (n : ℕ) (U : X.AffineZariskiSite) : ModuleCat (affineSectionRing U) :=
  letI := siteGroundAlgebra f U
  ModuleCat.of (affineSectionRing U) (⋀[affineSectionRing U]^n Ω[affineSectionRing U⁄baseGlobalSections S])

/-- Restriction of exterior Kähler forms by the actual base-change map. -/
def siteFormRes {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) :
    siteForms f n U ⟶ (ModuleCat.restrictScalars (siteRes e).hom).obj (siteForms f n V) := by
  letI := siteGroundAlgebra f U
  letI := siteGroundAlgebra f V
  letI := siteResAlgebra e
  letI := siteResTower f e
  letI := siteResEtale e
  exact (ModuleCat.extendRestrictScalarsAdj (siteRes e).hom).homEquiv _ _
    (etaleFormsBaseChangeIso (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n).hom

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of exterior forms exhibits their actual algebra base change. -/
theorem siteFormsBaseChange {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) :
    letI := siteGroundAlgebra f U
    letI := siteGroundAlgebra f V
    letI := siteResAlgebra e
    let j : (⋀[affineSectionRing U]^n Ω[affineSectionRing U⁄baseGlobalSections S]) →ₗ[affineSectionRing U] (⋀[affineSectionRing V]^n Ω[affineSectionRing V⁄baseGlobalSections S]) :=
      (siteFormRes f e n).hom
    IsBaseChange (affineSectionRing V) j := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  apply IsBaseChange.of_equiv (etaleFormsBaseChange (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n)
  intro w
  change etaleFormsBaseChange (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n ((1 : affineSectionRing V) ⊗ₜ[affineSectionRing U] w) =
    (etaleFormsBaseChangeIso (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n).hom ((1 : affineSectionRing V) ⊗ₜ[affineSectionRing U,(siteRes e).hom]
      (show siteForms f n U from w))
  exact (etaleFormsBaseChangeIso_one (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n w).symm

/-- The existing intrinsic smooth HKR equivalence on an affine chart. -/
def siteIntrinsicHKR [IsAffine S] [Smooth f] (U : X.AffineZariskiSite) (n : ℕ) :
    nativeSections f n U ≅ siteForms f n U := by
  letI := siteGroundAlgebra f U
  letI := siteGroundSmooth f U
  exact intrinsicSmoothAffineHKR (baseGlobalSections S) (affineSectionRing U) n

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic HKR chart equivalence intertwines the native restriction maps. -/
theorem siteIntrinsicHKR_natural [IsAffine S] [Smooth f]
    {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) :
    nativeRes f e n ≫ (ModuleCat.restrictScalars (siteRes e).hom).map (siteIntrinsicHKR f V n).hom =
      (siteIntrinsicHKR f U n).hom ≫ siteFormRes f e n := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  let := siteGroundSmooth f U
  let := siteGroundSmooth f V
  let E := ModuleCat.extendScalars (siteRes e).hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  have h := congrArg (fun m : E.obj (nativeSections f n U) ⟶ siteForms f n V =>
      m ((1 : affineSectionRing V) ⊗ₜ[affineSectionRing U,(siteRes e).hom] w))
    (smoothAffineEtaleHKR (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n)
  exact h.symm

/-- The structure presheaf restricted to the small affine Zariski site. -/
abbrev siteRings (X : Scheme.{u}) : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} :=
  (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf

/-- The structural map from the constant ring of ground sections. -/
def siteGroundNat : (Functor.const X.AffineZariskiSiteᵒᵖ).obj (baseGlobalSections S) ⟶ siteRings X where
  app U := groundMap f U.unop
  naturality U V e := by
    change 𝟙 (baseGlobalSections S) ≫ groundMap f V.unop = groundMap f U.unop ≫ siteRes e.unop
    rw [Category.id_comp, groundMap_res f e.unop]

open PresheafOfModulesOfCommRing.DifferentialsConstruction

/-- The universal differentials on the small affine Zariski site,
relative to the constant ring of global ground sections. -/
def siteDifferentials : PresheafOfModulesOfCommRing (siteRings X) :=
  relativeDifferentials' (siteGroundNat f)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction takes an exterior generator to the wedge of the universal restrictions. -/
theorem siteFormRes_wedge {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) :
    letI := siteGroundAlgebra f U
    letI := siteGroundAlgebra f V
    ∀ v : Fin n → Ω[affineSectionRing U⁄baseGlobalSections S],
      siteFormRes f e n (exteriorPower.ιMulti _ n v) =
        exteriorPower.ιMulti (affineSectionRing V) n (fun j => ((siteDifferentials f).map e.op) (v j)) := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  intro v
  let C := CommRingCat.KaehlerDifferential (groundMap f U)
  let D := CommRingCat.KaehlerDifferential (groundMap f V)
  let b : C ⟶ (ModuleCat.restrictScalars (siteRes e).hom).obj D :=
    ModuleCat.ofHom (X := C) (Y := (ModuleCat.restrictScalars (siteRes e).hom).obj D) {
      toFun := fun x => KaehlerDifferential.map (baseGlobalSections S) (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) x
      map_add' := by simp
      map_smul' := by simp }
  have h : b = (siteDifferentials f).map e.op := by
    apply CommRingCat.KaehlerDifferential.ext
    intro t
    change KaehlerDifferential.map (baseGlobalSections S) (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) (KaehlerDifferential.D _ _ t) = _
    rw [KaehlerDifferential.map_D]
    exact (relativeDifferentials'_map_d (siteGroundNat f) e.op t).symm
  change (etaleFormsBaseChangeIso (baseGlobalSections S) (affineSectionRing U) (affineSectionRing V) n).hom
      ((1 : affineSectionRing V) ⊗ₜ[affineSectionRing U,(siteRes e).hom] (show siteForms f n U from exteriorPower.ιMulti _ n v)) = _
  rw [etaleFormsBaseChangeIso_one, etaleFormsBaseChange_tmul_wedge, one_smul]
  have h' := congrArg (fun m : C ⟶ (ModuleCat.restrictScalars (siteRes e).hom).obj D =>
    exteriorPower.ιMulti (affineSectionRing V) n (fun j => m (v j))) h
  exact h'

/-- An identity restriction acts as the identity on sections, including the scalar transport. -/
theorem presheafMap_id_apply {D : Type*} [Category D]
    {R : Dᵒᵖ ⥤ RingCat} (M : PresheafOfModules R) (U : Dᵒᵖ) (x : M.obj U) :
    M.map (𝟙 U) x = x := by
  rw [M.map_id]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exterior Kähler powers relative to the constant ground ring
form a presheaf of modules. -/
def siteFormsPresheaf (n : ℕ) : PresheafOfModulesOfCommRing (siteRings X) := by
  refine PresheafOfModulesOfCommRing.mk (fun U => siteForms f n U.unop)
    (fun e => siteFormRes f e.unop n) ?_ ?_
  · intro U
    let := siteGroundAlgebra f U.unop
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change siteFormRes f (𝟙 U).unop n (exteriorPower.ιMulti _ n v) =
      exteriorPower.ιMulti _ n v
    rw [siteFormRes_wedge]
    congr 1
    funext i
    let D := siteDifferentials f
    let w : D.obj U := v i
    exact presheafMap_id_apply D U w
  · intro U V W e g
    let := siteGroundAlgebra f U.unop
    let := siteGroundAlgebra f V.unop
    let := siteGroundAlgebra f W.unop
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change siteFormRes f (e ≫ g).unop n (exteriorPower.ιMulti _ n v) =
      siteFormRes f g.unop n (siteFormRes f e.unop n (exteriorPower.ιMulti _ n v))
    let D := siteDifferentials f
    let v' : Fin n → Ω[affineSectionRing V.unop⁄baseGlobalSections S] := fun i => D.map e (show D.obj U from v i)
    calc
      _ = exteriorPower.ιMulti (affineSectionRing W.unop) n (fun i => D.map (e ≫ g) (show D.obj U from v i)) :=
        siteFormRes_wedge f (e ≫ g).unop n v
      _ = exteriorPower.ιMulti (affineSectionRing W.unop) n (fun i => D.map g (show D.obj V from v' i)) := by
        congr 1
        funext i
        exact D.map_comp_apply e g (show D.obj U from v i)
      _ = siteFormRes f g.unop n (exteriorPower.ιMulti (affineSectionRing V.unop) n v') :=
        (siteFormRes_wedge f g.unop n v').symm
      _ = _ := congrArg (fun w : siteForms f n V.unop => siteFormRes f g.unop n w)
        (siteFormRes_wedge f e.unop n v).symm

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise form of the intrinsic HKR naturality square. -/
theorem siteIntrinsicHKR_res_apply [IsAffine S] [Smooth f]
    {U V : X.AffineZariskiSite} (e : V ⟶ U) (n : ℕ) (w : nativeSections f n U) :
    (siteIntrinsicHKR f V n).hom (nativeRes f e n w) =
      siteFormRes f e n ((siteIntrinsicHKR f U n).hom w) :=
  congrArg (fun m : nativeSections f n U ⟶
    (ModuleCat.restrictScalars (siteRes e).hom).obj (siteForms f n V) => m w)
    (siteIntrinsicHKR_natural f e n)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Tor groups and native restriction maps form a presheaf. -/
def siteNativePresheaf [IsAffine S] [Smooth f] (n : ℕ) :
    PresheafOfModulesOfCommRing (siteRings X) := by
  refine PresheafOfModulesOfCommRing.mk (fun U => nativeSections f n U.unop)
    (fun e => nativeRes f e.unop n) ?_ ?_
  · intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change nativeRes f (𝟙 U).unop n w = w
    apply (ModuleCat.mono_iff_injective (siteIntrinsicHKR f U.unop n).hom).mp inferInstance
    rw [siteIntrinsicHKR_res_apply]
    let P := siteFormsPresheaf f n
    let z : P.obj U := (siteIntrinsicHKR f U.unop n).hom w
    exact presheafMap_id_apply P U z
  · intro U V W e g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change nativeRes f (e ≫ g).unop n w = nativeRes f g.unop n (nativeRes f e.unop n w)
    apply (ModuleCat.mono_iff_injective (siteIntrinsicHKR f W.unop n).hom).mp inferInstance
    rw [siteIntrinsicHKR_res_apply, siteIntrinsicHKR_res_apply, siteIntrinsicHKR_res_apply]
    exact (siteFormsPresheaf f n).map_comp_apply e g ((siteIntrinsicHKR f U.unop n).hom w)

/-- Intrinsic HKR for smooth schemes over an affine base on the small affine site. -/
def siteHKRIso [IsAffine S] [Smooth f] (n : ℕ) :
    siteNativePresheaf f n ≅ siteFormsPresheaf f n :=
  PresheafOfModulesOfCommRing.isoMk (fun U => siteIntrinsicHKR f U.unop n)
    (by
      intro U V e
      exact siteIntrinsicHKR_natural f e.unop n)

end TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR
