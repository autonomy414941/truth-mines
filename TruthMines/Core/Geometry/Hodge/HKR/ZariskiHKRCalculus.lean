module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import TruthMines.Core.Geometry.Hodge.HKR.ZariskiHKRCohomology

/-!
# The intrinsic HKR cap and Yoneda squares of Zariski module sheaves

The chart tensors of the native cohomology and homology sheaves are
already sheaves, by monoidal scalar extension and the finite projective
descent criterion. They therefore have the expected actual chart
sections, without requiring a sheafification comparison on generators.

The cap and Yoneda pairings are independently defined from the native
diagonal Ext and Tor. Exterior wedge and contraction are independently
defined on their usual exterior algebra chart modules. The intrinsic
HKR comparisons give commuting squares of module sheaves. This is a
comparison of binary pairings on the small affine Zariski site, not a
formalization of all graded module laws or a global derived calculation.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Abelian
open Functor.OplaxMonoidal
open scoped ModuleCat.Algebra TensorProduct ChangeOfRings TruthMines.Core.Geometry.Hodge.Hochschild
open PresheafOfModulesOfCommRing.Monoidal
open TruthMines.Core.Geometry.Hodge.Hochschild
open TruthMines.Core.Geometry.Hodge.Hochschild.EtaleHKR

namespace TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR
universe u w

section TensorDescent

variable {C : Type w} [Category.{w} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
variable (M N : PresheafOfModulesOfCommRing.{w} R)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- Base change of a chart tensor is the tensor of the two canonical comparisons. -/
theorem comparison_tensor {U V : Cᵒᵖ} (e : U ⟶ V) :
    comparison (tensorObj M N) e =
      δ (extensionFunctor (R := R) e) (M.obj U) (N.obj U) ≫
        MonoidalCategory.tensorHom (comparison M e) (comparison N e) := by
  let P := tensorObj M N
  let g := (R.map e).hom
  let a := (ModuleCat.extendRestrictScalarsAdj g).homEquiv (P.obj U) (P.obj V)
  apply a.injective
  change a (a.symm (P.map e)) = _
  rw [a.apply_symm_apply]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  change P.map e (m ⊗ₜ[R.obj U] n) =
    (MonoidalCategory.tensorHom (comparison M e) (comparison N e))
      (((1 : R.obj V) ⊗ₜ[R.obj U,g] m) ⊗ₜ[R.obj V]
        ((1 : R.obj V) ⊗ₜ[R.obj U,g] n))
  exact (tensorObj_map_tmul (M₁ := M) (M₂ := N) e m n).trans
    (congrArg₂ (fun x y => x ⊗ₜ[R.obj V] y)
      (comparison_one M e m).symm (comparison_one N e n).symm)

set_option backward.isDefEq.respectTransparency false in
theorem tensorComparisonIso {U V : Cᵒᵖ} (e : U ⟶ V)
    [IsIso (comparison M e)] [IsIso (comparison N e)] :
    IsIso (comparison (tensorObj M N) e) := by
  rw [comparison_tensor]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The chart tensor of two finite projective base-change presheaves is already a module sheaf. -/
theorem moduleTensorIsSheaf (J : GrothendieckTopology C)
    (hR : Presheaf.IsSheaf J R)
    (hM : ∀ ⦃U V : Cᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison M e))
    (hN : ∀ ⦃U V : Cᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison N e))
    (fM : ∀ U, Module.Finite (R.obj U) (M.obj U))
    (fN : ∀ U, Module.Finite (R.obj U) (N.obj U))
    (pM : ∀ U, Module.Projective (R.obj U) (M.obj U))
    (pN : ∀ U, Module.Projective (R.obj U) (N.obj U)) :
    Presheaf.IsSheaf J (tensorObj M N).presheaf := by
  apply module_isSheaf_of_projective J hR (tensorObj M N)
  · intro U V e
    let := hM e
    let := hN e
    exact tensorComparisonIso M N e
  · intro U
    let := fM U
    let := fN U
    change Module.Finite (R.obj U) ((M.obj U) ⊗[R.obj U] (N.obj U))
    infer_instance
  · intro U
    let := pM U
    let := pN U
    change Module.Projective (R.obj U) ((M.obj U) ⊗[R.obj U] (N.obj U))
    infer_instance

end TensorDescent

variable {X S : Scheme.{w}} (f : X ⟶ S)

section CapLinear

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

set_option backward.isDefEq.respectTransparency false in
/-- The actual cap action, bilinear over the smooth algebra. -/
def relativeCapLinear (i k : ℕ) :
    relativeCohomology R A (ModuleCat.of A A) i →ₗ[A] (relative R A (i + k) →ₗ[A] relative R A k) where
  toFun x := (relativeCap R A x (rfl : i + k = i + k)).hom
  map_add' x y := by
    change (relativeCap R A (x+y) (rfl : i + k = i + k)).hom = _
    rw [relativeCap_add, ModuleCat.hom_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro w
    apply (smoothAffineHKR R A k).toLinearEquiv.injective
    change (smoothAffineHKR R A k).hom (relativeCap R A (a • x) (rfl : i + k = i + k) w) =
      (smoothAffineHKR R A k).hom (a • relativeCap R A x (rfl : i + k = i + k) w)
    rw [map_smul, smoothAffineHKR_cap, smoothAffineHKR_cap]
    apply exteriorPairing_separates A Ω[A⁄R] k
    intro z
    simp only [map_smul, exteriorContraction_pairing, LinearMap.smul_apply]

end CapLinear

set_option backward.isDefEq.respectTransparency false in
theorem siteCapResNatural {U V : X.AffineZariskiSite} (e : V ⟶ U) (i k : ℕ)
    (x : extSections f U i) (w : nativeSections f (i + k) U) :
    letI := siteGroundAlgebra f U
    letI := siteGroundAlgebra f V
    nativeRes f e k (relativeCap (baseGlobalSections S) (affineSectionRing U) x
        (rfl : i + k = i + k) w) =
      relativeCap (baseGlobalSections S) (affineSectionRing V) (extRes f e i x)
        (rfl : i + k = i + k) (nativeRes f e (i + k) w) := by
  let R₀ := baseGlobalSections S
  let A := affineSectionRing U
  let B := affineSectionRing V
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  rw [extRes_value]
  let E := ModuleCat.extendScalars (siteRes e).hom
  have h := congrArg (fun g : E.obj (nativeSections f (i + k) U) ⟶ nativeSections f k V =>
    g ((1 : B) ⊗ₜ[A,(siteRes e).hom] w))
    (etaleHochschildCapNaturality R₀ A B x (rfl : i + k = i + k))
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- Native cap as a morphism out of the presheaf tensor product. -/
def siteCapPresheaf [IsAffine S] [Smooth f] (i k : ℕ) :
    tensorObj (siteExtPresheaf f i) (siteNativePresheaf f (i + k)) ⟶ siteNativePresheaf f k := by
  refine PresheafOfModulesOfCommRing.homMk
    (fun U => ?_) ?_
  · letI := siteGroundAlgebra f U.unop
    letI := siteGroundSmooth f U.unop
    exact ModuleCat.ofHom (TensorProduct.lift
      (relativeCapLinear (baseGlobalSections S) (affineSectionRing U.unop) i k))
  · intro U V e
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x w
    let := siteGroundAlgebra f U.unop
    let := siteGroundAlgebra f V.unop
    let := siteGroundSmooth f U.unop
    let := siteGroundSmooth f V.unop
    let L := TensorProduct.lift
      (relativeCapLinear (baseGlobalSections S) (affineSectionRing V.unop) i k)
    have ht := tensorObj_map_tmul
      (M₁ := siteExtPresheaf f i) (M₂ := siteNativePresheaf f (i + k)) e x w
    exact (congrArg (fun t => L t) ht).trans (siteCapResNatural f e.unop i k x w).symm

set_option backward.isDefEq.respectTransparency false in
theorem siteYonedaResNatural {U V : X.AffineZariskiSite} (e : V ⟶ U) (i j : ℕ)
    (x : extSections f U i) (y : extSections f U j) :
    letI := siteGroundAlgebra f U
    letI := siteGroundAlgebra f V
    extRes f e (i + j) (x.comp y (rfl : i + j = i + j)) =
      (extRes f e i x).comp (extRes f e j y) (rfl : i + j = i + j) := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  rw [extRes_value f e (i + j), extRes_value f e i, extRes_value f e j]
  exact (etaleCohomologyPullback_mul_degree (baseGlobalSections S)
    (affineSectionRing U) (affineSectionRing V) x y (rfl : i + j = i + j)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- Native Yoneda composition as a morphism out of the presheaf tensor product. -/
def siteYonedaPresheaf [IsAffine S] [Smooth f] (i j : ℕ) :
    tensorObj (siteExtPresheaf f i) (siteExtPresheaf f j) ⟶ siteExtPresheaf f (i + j) := by
  let L (U : X.AffineZariskiSiteᵒᵖ) :
      (extSections f U.unop i) ⊗[affineSectionRing U.unop] (extSections f U.unop j) →ₗ[affineSectionRing U.unop]
        extSections f U.unop (i + j) := by
    letI := siteGroundAlgebra f U.unop
    let A := affineSectionRing U.unop
    let D := diagonal (baseGlobalSections S) A
    exact TensorProduct.lift (Ext.bilinearCompOfLinear A D D D i j (i + j) rfl)
  refine PresheafOfModulesOfCommRing.homMk (fun U => ?_) ?_
  · exact ModuleCat.ofHom
      (X := (tensorObj (siteExtPresheaf f i) (siteExtPresheaf f j)).obj U)
      (Y := (siteExtPresheaf f (i + j)).obj U) (L U)
  intro U V e
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  have ht := tensorObj_map_tmul
    (M₁ := siteExtPresheaf f i) (M₂ := siteExtPresheaf f j) e x y
  exact (congrArg (fun t => L V t) ht).trans (siteYonedaResNatural f e.unop i j x y).symm

variable [IsAffine S] [Smooth f]

set_option backward.isDefEq.respectTransparency false in
/-- Native diagonal Tor fibers are finite projective by intrinsic HKR. -/
theorem siteNativeFiniteProjective (U : X.AffineZariskiSite) (n : ℕ) :
    Module.Finite (affineSectionRing U) (nativeSections f n U) ∧
    Module.Projective (affineSectionRing U) (nativeSections f n U) := by
  let := (siteFormsFiniteProjective f U n).1
  let := (siteFormsFiniteProjective f U n).2
  exact ⟨Module.Finite.equiv (R := affineSectionRing U) (siteIntrinsicHKR f U n).toLinearEquiv.symm,
    Module.Projective.of_equiv' (R := affineSectionRing U) (siteIntrinsicHKR f U n).toLinearEquiv.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual chartwise tensor of the native Ext and Tor component sheaves. -/
def siteCapTensorSheaf (i k : ℕ) : SheafOfModules (siteRingSheaf X) :=
  ⟨tensorObj (siteExtPresheaf f i) (siteNativePresheaf f (i + k)), by
    apply moduleTensorIsSheaf _ _
      (Scheme.AffineZariskiSite.grothendieckTopology X) (siteCommRingSheaf X).property
    · intro U V e
      exact siteExtComparisonIso f i e
    · intro U V e
      exact siteNativeComparisonIso f (i + k) e
    · intro U
      exact (siteExtFiniteProjective f U.unop i).1
    · intro U
      exact (siteNativeFiniteProjective f U.unop (i + k)).1
    · intro U
      exact (siteExtFiniteProjective f U.unop i).2
    · intro U
      exact (siteNativeFiniteProjective f U.unop (i + k)).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual chartwise tensor of the native self-Ext component sheaves. -/
def siteYonedaTensorSheaf (i j : ℕ) : SheafOfModules (siteRingSheaf X) :=
  ⟨tensorObj (siteExtPresheaf f i) (siteExtPresheaf f j), by
    apply moduleTensorIsSheaf _ _
      (Scheme.AffineZariskiSite.grothendieckTopology X) (siteCommRingSheaf X).property
    · intro U V e
      exact siteExtComparisonIso f i e
    · intro U V e
      exact siteExtComparisonIso f j e
    · intro U
      exact (siteExtFiniteProjective f U.unop i).1
    · intro U
      exact (siteExtFiniteProjective f U.unop j).1
    · intro U
      exact (siteExtFiniteProjective f U.unop i).2
    · intro U
      exact (siteExtFiniteProjective f U.unop j).2⟩

/-- The tensor of the presheaf HKR identifications for the cap source. -/
def capTensorHKR (i k : ℕ) :
    (siteCapTensorSheaf f i k).val ≅ tensorObj (sitePolyDual f i) (siteFormsPresheaf f (i + k)) :=
  MonoidalCategory.tensorIso (siteExtHKRIso f i) (siteHKRIso f (i + k))

/-- The tensor of the cohomological presheaf HKR identifications. -/
def yonedaTensorHKR (i j : ℕ) :
    (siteYonedaTensorSheaf f i j).val ≅ tensorObj (sitePolyDual f i) (sitePolyDual f j) :=
  MonoidalCategory.tensorIso (siteExtHKRIso f i) (siteExtHKRIso f j)

/-- The chart tensor of dual exterior forms and exterior forms. -/
def siteContractionTensorSheaf (i k : ℕ) : SheafOfModules (siteRingSheaf X) :=
  ⟨_, (Presheaf.isSheaf_of_iso_iff
    ((PresheafOfModules.toPresheaf _).mapIso (capTensorHKR f i k))).mp
      (siteCapTensorSheaf f i k).isSheaf⟩

/-- The chart tensor of two dual exterior form sheaves. -/
def siteWedgeTensorSheaf (i j : ℕ) : SheafOfModules (siteRingSheaf X) :=
  ⟨_, (Presheaf.isSheaf_of_iso_iff
    ((PresheafOfModules.toPresheaf _).mapIso (yonedaTensorHKR f i j))).mp
      (siteYonedaTensorSheaf f i j).isSheaf⟩

/-- HKR between the actual native and exterior tensor sheaves for cap. -/
def capSheafTensorHKR (i k : ℕ) : siteCapTensorSheaf f i k ≅ siteContractionTensorSheaf f i k :=
  (SheafOfModules.fullyFaithfulForget (siteRingSheaf X)).preimageIso (capTensorHKR f i k)

/-- HKR between the actual native and exterior tensor sheaves for Yoneda. -/
def yonedaSheafTensorHKR (i j : ℕ) : siteYonedaTensorSheaf f i j ≅ siteWedgeTensorSheaf f i j :=
  (SheafOfModules.fullyFaithfulForget (siteRingSheaf X)).preimageIso (yonedaTensorHKR f i j)

/-- The native Ext-on-Tor cap pairing of module sheaves. -/
def siteCapSheaf (i k : ℕ) : siteCapTensorSheaf f i k ⟶ nativeZariskiSheaf f k :=
  ⟨siteCapPresheaf f i k⟩

/-- The native Yoneda product map of module sheaves. -/
def siteYonedaSheaf (i j : ℕ) : siteYonedaTensorSheaf f i j ⟶ siteExtSheaf f (i + j) :=
  ⟨siteYonedaPresheaf f i j⟩

/-- The native cap pairing written in exterior coordinates, used to prove naturality. -/
def hkrContraction (i k : ℕ) : siteContractionTensorSheaf f i k ⟶ formsZariskiSheaf f k :=
  (capSheafTensorHKR f i k).inv ≫ siteCapSheaf f i k ≫ (zariskiHKRSheafIso f k).hom

/-- The native Yoneda map written in exterior coordinates, used to prove naturality. -/
def hkrWedge (i j : ℕ) : siteWedgeTensorSheaf f i j ⟶ sitePolyDualSheaf f (i + j) :=
  (yonedaSheafTensorHKR f i j).inv ≫ siteYonedaSheaf f i j ≫ (siteExtHKRSheafIso f (i + j)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem siteCapPresheaf_tmul (U : X.AffineZariskiSite)
    (i k : ℕ) (x : extSections f U i) (w : nativeSections f (i + k) U) :
    letI := siteGroundAlgebra f U
    ((siteCapPresheaf f i k).app' (op U))
        (x ⊗ₜ[(siteRings X).obj (op U)] w) =
      relativeCap (baseGlobalSections S) (affineSectionRing U) x
        (rfl : i + k = i + k) w := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem siteYonedaPresheaf_tmul (U : X.AffineZariskiSite)
    (i j : ℕ) (x : extSections f U i) (y : extSections f U j) :
    letI := siteGroundAlgebra f U
    ((siteYonedaPresheaf f i j).app' (op U))
      (x ⊗ₜ[(siteRings X).obj (op U)] y) = x.comp y (rfl : i + j = i + j) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Under intrinsic HKR, sheaf cap on pure chart tensors is ordinary contraction. -/
theorem siteCapSheaf_affine_hkr (U : X.AffineZariskiSite)
    (i k : ℕ) (x : extSections f U i) (w : nativeSections f (i + k) U) :
    letI := siteGroundAlgebra f U
    letI := siteGroundSmooth f U
    (siteIntrinsicHKR f U k).hom ((siteCapSheaf f i k).val.app' (op U) (x ⊗ₜ[(siteRings X).obj (op U)] w)) =
      exteriorContraction (affineSectionRing U)
        Ω[affineSectionRing U⁄baseGlobalSections S] i k
        ((exteriorDualIso (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S] i).symm
          ((extToPolyDual f U i).hom x)) ((siteIntrinsicHKR f U (i + k)).hom w) := by
  dsimp only
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  refine (congrArg (fun z : nativeSections f k U => (siteIntrinsicHKR f U k).hom z)
    (siteCapPresheaf_tmul f U i k x w)).trans ?_
  let A := affineSectionRing U
  let R₀ := baseGlobalSections S
  change (intrinsicSmoothAffineHKR R₀ A k).hom (relativeCap R₀ A x (rfl : i + k = i + k) w) =
    exteriorContraction A Ω[A⁄R₀] i k
      ((exteriorDualIso A Ω[A⁄R₀] i).symm
        ((exteriorDualIso A Ω[A⁄R₀] i) ((intrinsicSmoothAffineHKRClass R₀ A i).symm x)))
      ((intrinsicSmoothAffineHKR R₀ A (i + k)).hom w)
  rw [LinearEquiv.symm_apply_apply, intrinsicSmoothAffineHKRClass_eq,
    intrinsicSmoothAffineHKR_eq, intrinsicSmoothAffineHKR_eq]
  exact smoothAffineHKR_cap R₀ A i k x w

set_option backward.isDefEq.respectTransparency false in
/-- Under intrinsic HKR, sheaf Yoneda on pure chart tensors is wedge in diagrammatic order. -/
theorem siteYonedaSheaf_affine_hkr (U : X.AffineZariskiSite)
    (i j : ℕ) (x : extSections f U i) (y : extSections f U j) :
    letI := siteGroundAlgebra f U
    letI := siteGroundSmooth f U
    let A := affineSectionRing U
    let R₀ := baseGlobalSections S
    let AExt := ExteriorAlgebra A (Module.Dual A Ω[A⁄R₀])
    let K (n : ℕ) (u : extSections f U n) : AExt :=
      ((exteriorDualIso A Ω[A⁄R₀] n).symm ((extToPolyDual f U n).hom u) :
        ⋀[A]^n (Module.Dual A Ω[A⁄R₀]))
    K (i + j) ((siteYonedaSheaf f i j).val.app' (op U)
      (x ⊗ₜ[(siteRings X).obj (op U)] y)) = K i x * K j y := by
  dsimp only
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let A := affineSectionRing U
  let R₀ := baseGlobalSections S
  refine (congrArg (fun z : extSections f U (i + j) =>
    (((exteriorDualIso A Ω[A⁄R₀] (i + j)).symm ((extToPolyDual f U (i + j)).hom z)) :
      ExteriorAlgebra A (Module.Dual A Ω[A⁄R₀])))
    (siteYonedaPresheaf_tmul f U i j x y)).trans ?_
  change (((exteriorDualIso A Ω[A⁄R₀] (i + j)).symm
     ((exteriorDualIso A Ω[A⁄R₀] (i + j))
       ((intrinsicSmoothAffineHKRClass R₀ A (i + j)).symm (x.comp y (rfl : i + j = i + j))))) :
        ExteriorAlgebra A (Module.Dual A Ω[A⁄R₀])) =
     (((exteriorDualIso A Ω[A⁄R₀] i).symm
      ((exteriorDualIso A Ω[A⁄R₀] i) ((intrinsicSmoothAffineHKRClass R₀ A i).symm x))) :
        ExteriorAlgebra A (Module.Dual A Ω[A⁄R₀])) *
     (((exteriorDualIso A Ω[A⁄R₀] j).symm
      ((exteriorDualIso A Ω[A⁄R₀] j) ((intrinsicSmoothAffineHKRClass R₀ A j).symm y))) :
        ExteriorAlgebra A (Module.Dual A Ω[A⁄R₀]))
  simpa only [LinearEquiv.symm_apply_apply, intrinsicSmoothAffineHKRClass_eq] using
    (smoothAffineHKR_yoneda R₀ A x y (rfl : i + j = i + j))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
theorem hkrContraction_tmul (U : X.AffineZariskiSite) (i k : ℕ)
    (x : (sitePolyDual f i).obj (op U)) (w : siteForms f (i + k) U) :
    letI := siteGroundAlgebra f U
    letI := siteGroundSmooth f U
    (hkrContraction f i k).val.app' (op U) (x ⊗ₜ[(siteRings X).obj (op U)] w) =
      exteriorContraction (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S] i k
        ((exteriorDualIso (affineSectionRing U) Ω[affineSectionRing U⁄baseGlobalSections S] i).symm x) w := by
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let P := tensorObj (siteExtPresheaf f i) (siteNativePresheaf f (i + k))
  let x₀ : extSections f U i := (extToPolyDual f U i).inv x
  let w₀ : nativeSections f (i + k) U := (siteIntrinsicHKR f U (i + k)).inv w
  let t : P.obj (op U) := x₀ ⊗ₜ[(siteRings X).obj (op U)] w₀
  have hx : (extToPolyDual f U i).hom x₀ = x :=
    (extToPolyDual f U i).toLinearEquiv.apply_symm_apply x
  have hw : (siteIntrinsicHKR f U (i + k)).hom w₀ = w :=
    (siteIntrinsicHKR f U (i + k)).toLinearEquiv.apply_symm_apply w
  have h := siteCapSheaf_affine_hkr f U i k x₀ w₀
  dsimp only at h
  let K (p : P ⟶ siteNativePresheaf f k) := (siteIntrinsicHKR f U k).hom (p.app' (op U) t)
  change K (siteCapPresheaf f i k) = _
  refine h.trans ?_
  let A := affineSectionRing U
  let R₀ := baseGlobalSections S
  exact congrArg₂ (fun x w => exteriorContraction A Ω[A⁄R₀] i k
    ((exteriorDualIso A Ω[A⁄R₀] i).symm x) w) hx hw

set_option backward.isDefEq.respectTransparency false in
theorem hkrWedge_tmul (U : X.AffineZariskiSite) (i j : ℕ)
    (x : (sitePolyDual f i).obj (op U)) (y : (sitePolyDual f j).obj (op U)) :
    letI := siteGroundAlgebra f U
    letI := siteGroundSmooth f U
    let A := affineSectionRing U
    let R₀ := baseGlobalSections S
    let E := ExteriorAlgebra A (Module.Dual A Ω[A⁄R₀])
    let K (n : ℕ) (z : (sitePolyDual f n).obj (op U)) : E :=
      ((exteriorDualIso A Ω[A⁄R₀] n).symm z : ⋀[A]^n (Module.Dual A Ω[A⁄R₀]))
    K (i + j) ((hkrWedge f i j).val.app' (op U) (x ⊗ₜ[(siteRings X).obj (op U)] y)) =
      K i x * K j y := by
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let A := affineSectionRing U
  let R₀ := baseGlobalSections S
  let K (n : ℕ) (z : (sitePolyDual f n).obj (op U)) :
      ExteriorAlgebra A (Module.Dual A Ω[A⁄R₀]) :=
      ((exteriorDualIso A Ω[A⁄R₀] n).symm z : ⋀[A]^n (Module.Dual A Ω[A⁄R₀]))
  let P := tensorObj (siteExtPresheaf f i) (siteExtPresheaf f j)
  let x₀ : extSections f U i := (extToPolyDual f U i).inv x
  let y₀ : extSections f U j := (extToPolyDual f U j).inv y
  let t : P.obj (op U) := x₀ ⊗ₜ[(siteRings X).obj (op U)] y₀
  have hx : (extToPolyDual f U i).hom x₀ = x :=
    (extToPolyDual f U i).toLinearEquiv.apply_symm_apply x
  have hy : (extToPolyDual f U j).hom y₀ = y :=
    (extToPolyDual f U j).toLinearEquiv.apply_symm_apply y
  let L (p : P ⟶ siteExtPresheaf f (i + j)) :=
    K (i + j) ((extToPolyDual f U (i + j)).hom (p.app' (op U) t))
  have h := siteYonedaSheaf_affine_hkr f U i j x₀ y₀
  dsimp only at h
  change L (siteYonedaPresheaf f i j) = _
  refine h.trans ?_
  exact congrArg₂ (fun x y => K i x * K j y) hx hy

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary interior product on actual exterior modules of one chart. -/
def exteriorContractionChart (U : X.AffineZariskiSite) (i k : ℕ) :
    (siteContractionTensorSheaf f i k).val.obj (op U) ⟶ (formsZariskiSheaf f k).val.obj (op U) := by
  letI := siteGroundAlgebra f U
  letI := siteGroundSmooth f U
  let A := affineSectionRing U
  let R₀ := baseGlobalSections S
  exact ModuleCat.ofHom (X := (siteContractionTensorSheaf f i k).val.obj (op U))
    (Y := (formsZariskiSheaf f k).val.obj (op U)) (TensorProduct.lift
      ((exteriorContractionLinear A Ω[A⁄R₀] i k).comp (exteriorDualIso A Ω[A⁄R₀] i).symm.toLinearMap))

set_option backward.isDefEq.respectTransparency false in
theorem exteriorContractionChart_eq (U : X.AffineZariskiSite) (i k : ℕ) :
    exteriorContractionChart f U i k = (hkrContraction f i k).val.app' (op U) := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x w
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let A := affineSectionRing U
  let R₀ := baseGlobalSections S
  let ξ := (exteriorDualIso A Ω[A⁄R₀] i).symm x
  change exteriorContractionLinear A Ω[A⁄R₀] i k ξ w = _
  exact (exteriorContractionLinear_apply A Ω[A⁄R₀] i k ξ w).trans
    (hkrContraction_tmul f U i k x w).symm

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary exterior contraction pairing on the affine Zariski site. -/
def exteriorContractionSheaf (i k : ℕ) : siteContractionTensorSheaf f i k ⟶ formsZariskiSheaf f k :=
  ⟨PresheafOfModulesOfCommRing.homMk (fun U => exteriorContractionChart f U.unop i k) (by
    intro U V e
    rw [exteriorContractionChart_eq, exteriorContractionChart_eq]
    exact (hkrContraction f i k).val.naturality e)⟩

theorem exteriorContractionSheaf_eq (i k : ℕ) :
    exteriorContractionSheaf f i k = hkrContraction f i k := by
  apply SheafOfModules.Hom.ext
  ext1 U
  exact exteriorContractionChart_eq f U.unop i k

/-- Native sheaf cap commutes with genuine exterior contraction under HKR. -/
theorem siteCapHKRSquare (i k : ℕ) :
    (capSheafTensorHKR f i k).hom ≫ exteriorContractionSheaf f i k =
      siteCapSheaf f i k ≫ (zariskiHKRSheafIso f k).hom := by
  rw [exteriorContractionSheaf_eq]
  simp [hkrContraction]

section Exterior

variable (A V : Type w) [CommRing A] [AddCommGroup V] [Module A V]

/-- Multiplication in the actual exterior algebra restricted to two graded parts. -/
def gradeWedge (i j : ℕ) :
    (⋀[A]^i V) →ₗ[A] (⋀[A]^j V) →ₗ[A] (⋀[A]^(i + j) V) := by
  let K : Submodule A (ExteriorAlgebra A V) := LinearMap.range (ExteriorAlgebra.ι A)
  refine LinearMap.mk₂ A (fun x y => ⟨(x : ExteriorAlgebra A V) * (y : ExteriorAlgebra A V), ?_⟩)
    ?_ ?_ ?_ ?_
  · change (x : ExteriorAlgebra A V) * (y : ExteriorAlgebra A V) ∈ K ^ (i + j)
    rw [pow_add]
    exact Submodule.mul_mem_mul x.2 y.2
  · intro x y z
    apply Subtype.ext
    exact add_mul _ _ _
  · intro a x y
    apply Subtype.ext
    exact smul_mul_assoc a _ _
  · intro x y z
    apply Subtype.ext
    exact mul_add _ _ _
  · intro a x y
    apply Subtype.ext
    exact mul_smul_comm a _ _

end Exterior

set_option backward.isDefEq.respectTransparency false in
/-- The exterior wedge on one chart, written using the perfect exterior pairing. -/
def exteriorWedgeChart (U : X.AffineZariskiSite) (i j : ℕ) :
    (siteWedgeTensorSheaf f i j).val.obj (op U) ⟶ (sitePolyDualSheaf f (i + j)).val.obj (op U) := by
  letI := siteGroundAlgebra f U
  letI := siteGroundSmooth f U
  let A := affineSectionRing U
  let R₀ := baseGlobalSections S
  let D := exteriorDualIso A Ω[A⁄R₀]
  let L := ((gradeWedge A (Module.Dual A Ω[A⁄R₀]) i j).comp (D i).symm.toLinearMap)
    |>.compl₂ (D j).symm.toLinearMap
    |>.compr₂ (D (i + j)).toLinearMap
  exact ModuleCat.ofHom (X := (siteWedgeTensorSheaf f i j).val.obj (op U))
    (Y := (sitePolyDualSheaf f (i + j)).val.obj (op U)) (TensorProduct.lift L)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
theorem exteriorWedgeChart_eq (U : X.AffineZariskiSite) (i j : ℕ) :
    exteriorWedgeChart f U i j = (hkrWedge f i j).val.app' (op U) := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let A := affineSectionRing U
  let R₀ := baseGlobalSections S
  apply (exteriorDualIso A Ω[A⁄R₀] (i + j)).symm.injective
  apply Subtype.ext
  let D := exteriorDualIso A Ω[A⁄R₀]
  change (((D (i + j)).symm (D (i + j)
    (gradeWedge A (Module.Dual A Ω[A⁄R₀]) i j ((D i).symm x) ((D j).symm y)))) :
      ExteriorAlgebra A (Module.Dual A Ω[A⁄R₀])) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (hkrWedge_tmul f U i j x y).symm

set_option backward.isDefEq.respectTransparency false in
/-- The genuine exterior wedge pairing on the affine Zariski site. -/
def exteriorWedgeSheaf (i j : ℕ) : siteWedgeTensorSheaf f i j ⟶ sitePolyDualSheaf f (i + j) :=
  ⟨PresheafOfModulesOfCommRing.homMk (fun U => exteriorWedgeChart f U.unop i j) (by
    intro U V e
    rw [exteriorWedgeChart_eq, exteriorWedgeChart_eq]
    exact (hkrWedge f i j).val.naturality e)⟩

theorem exteriorWedgeSheaf_eq (i j : ℕ) :
    exteriorWedgeSheaf f i j = hkrWedge f i j := by
  apply SheafOfModules.Hom.ext
  ext1 U
  exact exteriorWedgeChart_eq f U.unop i j

/-- Native sheaf Yoneda commutes with genuine exterior wedge under HKR. -/
theorem siteYonedaHKRSquare (i j : ℕ) :
    (yonedaSheafTensorHKR f i j).hom ≫ exteriorWedgeSheaf f i j =
      siteYonedaSheaf f i j ≫ (siteExtHKRSheafIso f (i + j)).hom := by
  rw [exteriorWedgeSheaf_eq]
  simp [hkrWedge]

end TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR
