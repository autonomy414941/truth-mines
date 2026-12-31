module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SmoothAffineCohomology
import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulContractionCocycle
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ResolvedYoneda
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# Multiplicative smooth affine Hochschild–Kostant–Rosenberg

On diagonal coefficients the smooth affine cohomological HKR equivalence
takes the native derived Yoneda product on the enveloping algebra to the
ordinary exterior product of Kähler duals, with its ordinary unit.
This is the derived Yoneda-composition version of multiplicative
cohomological HKR over an arbitrary commutative base. Theorem 5.2 of
Hochschild, Kostant and Rosenberg's *Differential forms on regular affine
algebras* and Witherspoon's Theorem 3.3.6 use the cup product. The signed
comparison of that product with native Yoneda composition is separate.

Choose a lift of a Kähler covector to the finite projective module of
local Koszul generators. Contraction is a genuine closed shifted
endomorphism of the local resolution, so its Yoneda action is computed
on ordinary cochains. This becomes left wedge under the determinant
pairing and descends through the exact localization adjunction.
Associativity and decomposable generators give multiplication in all
degrees. This proof uses the chosen smooth diagonal data. The subsequent intrinsic
normalization identifies the resulting map without those choices. This
module does not compare with the bar cup product or cap product.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra
open CochainComplex HomComplex
open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ResolvedYoneda

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

section Localization

variable {D U B : Type u} [CommRing D] [CommRing U] [CommRing B]
  [Algebra D U] [Algebra D B] [Algebra U B] [IsScalarTower D U B]

set_option backward.isDefEq.respectTransparency false in
private theorem extend_self_one (t : D) [IsLocalization.Away t U]
    (h : IsUnit (algebraMap D B t)) (x : B) :
    (extendLocalizedSelf (U := U) t h).hom
      ((1 : U) ⊗ₜ[D,algebraMap D U]
        (show (ModuleCat.restrictScalars (algebraMap D B)).obj (ModuleCat.of B B) from x)) = x := by
  change (localizedSelfTensor (U := U) t h) ((1 : U) ⊗ₜ[D] x) = x
  simp [localizedSelfTensor, IsBaseChange.equiv_tmul]

end Localization

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

set_option backward.isDefEq.respectTransparency false in
/-- The unit tensor maps to the original diagonal element after localizing. -/
theorem smoothDiagonalExtensionIso_unit (x : diagonal R A) :
    let U := smoothDiagonalEnvelope R A
    (smoothDiagonalExtensionIso R A).hom
      ((1 : U) ⊗ₜ[Envelope R A,algebraMap (Envelope R A) U] x) = x := by
  let D := Envelope R A
  let d := smoothDiagonalDenominator R A
  let U := smoothDiagonalEnvelope R A
  let β := smoothDiagonalMultiplication R A
  let : Algebra D A := diagonalAlgebra R A
  let : Algebra U A := β.toAlgebra
  let : IsScalarTower D U A := IsScalarTower.of_algebraMap_eq'
    (liftedMultiplication_comp R A d (smoothDiagonalDenominator_mem R A)).symm
  have hβ : IsUnit (multiplication R A d) := by
    rw [diagonalDenominator_maps_one R A (smoothDiagonalDenominator_mem R A)]
    exact isUnit_one
  exact extend_self_one (U := U) d hβ x

set_option backward.isDefEq.respectTransparency false in
private theorem smoothDiagonalExtensionIso_adj :
    let α := algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)
    let β := smoothDiagonalMultiplication R A
    let μ := multiplication R A
    let h := (liftedMultiplication_comp R A (smoothDiagonalDenominator R A)
      (smoothDiagonalDenominator_mem R A)).symm
    (ModuleCat.extendRestrictScalarsAdj α).homEquiv _ _ (smoothDiagonalExtensionIso R A).hom =
      (ModuleCat.restrictScalarsComp'App α β μ h (ModuleCat.of A A)).hom := by
  dsimp only
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (ModuleCat.extendRestrictScalarsAdj
    (algebraMap (Envelope R A) (smoothDiagonalEnvelope R A))).homEquiv _ _
      (smoothDiagonalExtensionIso R A).hom x = x
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply, smoothDiagonalExtensionIso_unit]

/-- The inverse cohomological HKR equivalence on the diagonal coefficient
module, with the native tensor unitor used to remove the final copy of
the coefficient algebra. Its inverse identifies Ext with polyvectors. -/
@[expose] def smoothAffineHKRClass (n : ℕ) :
    (⋀[A]^n (Module.Dual A Ω[A⁄R])) ≃ₗ[A] relativeCohomology R A (ModuleCat.of A A) n :=
  (TensorProduct.rid A _).symm.trans (smoothCohomologicalHKR R A (ModuleCat.of A A) n).symm

/-- The class of a general homogeneous polyvector is the native Ext class of
its determinant-pairing linear form on the corresponding exterior degree. -/
private theorem gradeClass_eq_form (n : ℕ) (z : ⋀[A]^n (Module.Dual A Ω[A⁄R])) :
    smoothAffineHKRClass R A n z = smoothDiagonalCohomologyClass R A (ModuleCat.of A A) n
      (exteriorPower.pairingDual A Ω[A⁄R] n z) := by
  apply (smoothCohomologicalHKRHom R A (ModuleCat.of A A) n).injective
  rw [smoothCohomologicalHKRHom_on_class]
  have h : (smoothCohomologicalHKRHom R A (ModuleCat.of A A) n).toLinearMap.comp
      (smoothAffineHKRClass R A n).toLinearMap = exteriorPower.pairingDual A Ω[A⁄R] n := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change smoothCohomologicalHKRHom R A (ModuleCat.of A A) n
        (smoothAffineHKRClass R A n (exteriorPower.ιMulti A n v)) (exteriorPower.ιMulti A n w) =
      exteriorPower.pairingDual A Ω[A⁄R] n (exteriorPower.ιMulti A n v) (exteriorPower.ιMulti A n w)
    simp only [smoothAffineHKRClass, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply,
      exteriorPower.pairingDual_ιMulti_ιMulti]
    have he := smoothCohomologicalHKR_inverse_wedge R A (ModuleCat.of A A) n v w (1 : A)
    change _ = (Matrix.of (fun i j => v j (w i))).det * (1 : A) at he
    simpa only [mul_one] using he
  exact DFunLike.congr_fun h z

/-- The polyvector coordinates of diagonal self-Ext are normalized by
the native determinant pairing on the Kähler exterior degree. -/
theorem smoothAffineHKRClass_pairing (n : ℕ) (z : ⋀[A]^n (Module.Dual A Ω[A⁄R])) :
    smoothCohomologicalHKRHom R A (ModuleCat.of A A) n (smoothAffineHKRClass R A n z) =
      exteriorPower.pairingDual A Ω[A⁄R] n z := by
  rw [gradeClass_eq_form, smoothCohomologicalHKRHom_on_class]


/-- A single exterior generator is represented by its Kähler functional cocycle. -/
theorem smoothAffineHKRClass_one_form (ell : Module.Dual A Ω[A⁄R]) :
    smoothAffineHKRClass R A 1 (exteriorPower.ιMulti A 1 (fun _ => ell)) =
      smoothDiagonalCohomologyClass R A (ModuleCat.of A A) 1
        (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap) := by
  rw [gradeClass_eq_form]
  congr 1
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  change exteriorPower.pairingDual A Ω[A⁄R] 1 (exteriorPower.ιMulti A 1 (fun _ => ell))
      (exteriorPower.ιMulti A 1 w) =
    ell (exteriorPower.oneEquiv A Ω[A⁄R] (exteriorPower.ιMulti A 1 w))
  simp

private theorem gradeClass_zero_form :
    smoothAffineHKRClass R A 0 (exteriorPower.ιMulti A 0 Fin.elim0) =
      smoothDiagonalCohomologyClass R A (ModuleCat.of A A) 0
        (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap := by
  rw [gradeClass_eq_form]
  congr 1
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  change exteriorPower.pairingDual A Ω[A⁄R] 0 (exteriorPower.ιMulti A 0 Fin.elim0)
      (exteriorPower.ιMulti A 0 w) =
    exteriorPower.zeroEquiv A Ω[A⁄R] (exteriorPower.ιMulti A 0 w)
  simp [Matrix.det_fin_zero]

section SmoothLift

set_option backward.isDefEq.respectTransparency false in
private theorem exists_lift_covector (ell : Module.Dual A Ω[A⁄R]) :
    letI : Algebra (smoothDiagonalEnvelope R A) A := (smoothDiagonalMultiplication R A).toAlgebra
    ∃ g : smoothDiagonalGenerators R A →ₗ[smoothDiagonalEnvelope R A] smoothDiagonalEnvelope R A,
      extendCovector A g = ell.comp (smoothGeneratorReduction R A).toLinearMap := by
  let U := smoothDiagonalEnvelope R A
  let V := smoothDiagonalGenerators R A
  let : Algebra U A := (smoothDiagonalMultiplication R A).toAlgebra
  let F : A ⊗[U] V →ₗ[A] A := ell.comp (smoothGeneratorReduction R A).toLinearMap
  let G : V →ₗ[U] A := (F.restrictScalars U).comp ((TensorProduct.mk U A V) (1 : A))
  let q := Algebra.linearMap U A
  have hq : Function.Surjective q :=
    liftedMultiplication_surjective R A _ (smoothDiagonalDenominator_mem R A)
  let : Module.Projective U V := by dsimp only [U, V, smoothDiagonalGenerators]; infer_instance
  obtain ⟨g, hg⟩ := Module.projective_lifting_property q G hq
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  change extendCovector A g x = F x
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a v
    have hg' := DFunLike.congr_fun hg v
    change algebraMap U A (g v) = F ((1 : A) ⊗ₜ[U] v) at hg'
    rw [extendCovector_tmul, hg', mul_comm]
    have ha : a ⊗ₜ[U] v = a • ((1 : A) ⊗ₜ[U] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, smul_eq_mul]
  · intro x y hx hy
    rw [(extendCovector A g).map_add, F.map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
/-- A form cocycle evaluates a local decomposable wedge on its reduced Kähler generators. -/
theorem localized_form_on_wedge (M : ModuleCat.{u} A) (n : ℕ)
    (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] M) (v : Fin n → smoothDiagonalGenerators R A) :
    letI : Algebra (smoothDiagonalEnvelope R A) A := (smoothDiagonalMultiplication R A).toAlgebra
    smoothDiagonalFormCocycle R A M n φ (exteriorPower.ιMulti (smoothDiagonalEnvelope R A) n v) =
      φ (exteriorPower.ιMulti A n (fun i => smoothGeneratorReduction R A
        ((1 : A) ⊗ₜ[smoothDiagonalEnvelope R A] v i))) := by
  let U := smoothDiagonalEnvelope R A
  let V := smoothDiagonalGenerators R A
  let β := smoothDiagonalMultiplication R A
  let : Algebra U A := β.toAlgebra
  let z := exteriorPower.ιMulti U n v
  simp only [smoothDiagonalFormCocycle, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.comp_apply]
  change φ ((exteriorGeneratorEquiv (smoothGeneratorReduction R A) n)
    (exteriorBaseChange U A V n
      ((extendScalarsTensorIso (B := A) (ModuleCat.of U (⋀[U]^n V))).hom
        ((1 : A) ⊗ₜ[U,β] z)))) = _
  rw [extendScalarsTensorIso_tmul, exteriorBaseChange_tmul_ιMulti, one_smul]
  change φ (exteriorPower.map n (smoothGeneratorReduction R A).toLinearMap
    (exteriorPower.ιMulti A n (fun i => (1 : A) ⊗ₜ[U] v i))) = _
  simp [Function.comp_def]; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem contraction_augmented_eq_form (ell : Module.Dual A Ω[A⁄R]) :
    letI : Algebra (smoothDiagonalEnvelope R A) A := (smoothDiagonalMultiplication R A).toAlgebra
    ∀ (g : smoothDiagonalGenerators R A →ₗ[smoothDiagonalEnvelope R A] smoothDiagonalEnvelope R A),
      extendCovector A g = ell.comp (smoothGeneratorReduction R A).toLinearMap →
      ModuleCat.ofHom (contract g 0) ≫
          covectorAugmentation (smoothDiagonalMultiplication R A) (smoothDiagonalCovector R A) =
        smoothDiagonalFormCocycle R A (ModuleCat.of A A) 1
          (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap) := by
  let U := smoothDiagonalEnvelope R A
  let β := smoothDiagonalMultiplication R A
  let : Algebra U A := β.toAlgebra
  intro g hg
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change β (exteriorPower.zeroEquiv U _ (contract g 0 (exteriorPower.ιMulti U 1 v))) =
    smoothDiagonalFormCocycle R A (ModuleCat.of A A) 1
      (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap) (exteriorPower.ιMulti U 1 v)
  rw [zeroEquiv_contract_one, exteriorPower.oneEquiv_ιMulti, localized_form_on_wedge]
  change β (g (v 0)) = ell (exteriorPower.oneEquiv A Ω[A⁄R]
    (exteriorPower.ιMulti A 1 (fun i => smoothGeneratorReduction R A ((1 : A) ⊗ₜ[U] v i))))
  rw [exteriorPower.oneEquiv_ιMulti]
  have h := DFunLike.congr_fun hg ((1 : A) ⊗ₜ[U] v 0)
  rw [extendCovector_tmul, mul_one] at h
  exact h

end SmoothLift

private abbrev localDiagonal := quotientModule (smoothDiagonalMultiplication R A)

/-- Self-Ext of the diagonal over its localized enveloping algebra. -/
abbrev smoothLocalizedSelfExt (n : ℕ) := Ext (quotientModule (smoothDiagonalMultiplication R A))
  (quotientModule (smoothDiagonalMultiplication R A)) n

private abbrev localFormClass (n : ℕ) (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] A) :
    smoothLocalizedSelfExt R A n :=
  (smoothDiagonalResolution R A).extMk (smoothDiagonalFormCocycle R A (ModuleCat.of A A) n φ)
    (n + 1) rfl (smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) n φ)

set_option backward.isDefEq.respectTransparency false in
/-- The exact localization comparison on the native diagonal self-Ext groups. -/
@[expose] def smoothLocalExt (n : ℕ) :
    relativeCohomology R A (ModuleCat.of A A) n ≃ smoothLocalizedSelfExt R A n := by
  let α := algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)
  let β := smoothDiagonalMultiplication R A
  let μ := multiplication R A
  have h := (liftedMultiplication_comp R A (smoothDiagonalDenominator R A)
    (smoothDiagonalDenominator_mem R A)).symm
  have hα : α.Flat := smoothDiagonalLocalization_flat R A
  letI : PreservesFiniteLimits (ModuleCat.extendScalars α) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hα
  exact adjSelfExtEquiv (ModuleCat.extendRestrictScalarsAdj α) (smoothDiagonalExtensionIso R A)
    (ModuleCat.restrictScalarsComp'App α β μ h (ModuleCat.of A A)) n

set_option backward.isDefEq.respectTransparency false in
/-- Localizing a native diagonal Ext class agrees with applying exact
scalar extension and comparing the two diagonals by their actual isomorphism. -/
theorem smoothLocalExt_intertwines {n : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) n) :
    let α := algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)
    let L := ModuleCat.extendScalars α
    letI : PreservesFiniteLimits L :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat (smoothDiagonalLocalization_flat R A)
    let e := smoothDiagonalExtensionIso R A
    (x.mapExactFunctor L).comp (Ext.mk₀ e.hom) (add_zero n) =
      (Ext.mk₀ e.hom).comp (smoothLocalExt R A n x) (zero_add n) := by
  let α := algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)
  let β := smoothDiagonalMultiplication R A
  let μ := multiplication R A
  let L := ModuleCat.extendScalars α
  let : PreservesFiniteLimits L :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (smoothDiagonalLocalization_flat R A)
  let h := (liftedMultiplication_comp R A (smoothDiagonalDenominator R A)
    (smoothDiagonalDenominator_mem R A)).symm
  exact adjSelfExtEquiv_intertwines (ModuleCat.extendRestrictScalarsAdj α)
    (smoothDiagonalExtensionIso R A)
    (ModuleCat.restrictScalarsComp'App α β μ h (ModuleCat.of A A))
    (smoothDiagonalExtensionIso_adj R A) x

private def liftBack {n : ℕ} (x : smoothLocalizedSelfExt R A n) : relativeCohomology R A (ModuleCat.of A A) n :=
  (smoothLocalExt R A n).symm x

set_option backward.isDefEq.respectTransparency false in
private theorem liftBack_comp {a b c : ℕ} (x : smoothLocalizedSelfExt R A a) (y : smoothLocalizedSelfExt R A b)
    (h : a + b = c) :
    liftBack R A (x.comp y h) = (liftBack R A x).comp (liftBack R A y) h := by
  let α := algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)
  have hα : α.Flat := smoothDiagonalLocalization_flat R A
  let : PreservesFiniteLimits (ModuleCat.extendScalars α) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hα
  simp only [liftBack, smoothLocalExt, adjSelfExtEquiv_symm_apply]
  exact adjBack_comp (ModuleCat.extendRestrictScalarsAdj _)
    (smoothDiagonalExtensionIso R A) _ (smoothDiagonalExtensionIso_adj R A) x y h

private theorem liftBack_form (n : ℕ) (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] A) :
    liftBack R A (localFormClass R A n φ) =
      smoothDiagonalCohomologyClass R A (ModuleCat.of A A) n φ := by
  simp only [liftBack, smoothLocalExt, adjSelfExtEquiv_symm_apply]
  rfl

/-- Localizing a marked form class recovers its original projective cocycle. -/
theorem smoothLocalExt_form (n : ℕ) (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] A) :
    smoothLocalExt R A n (smoothDiagonalCohomologyClass R A (ModuleCat.of A A) n φ) =
      (smoothDiagonalResolution R A).extMk (smoothDiagonalFormCocycle R A (ModuleCat.of A A) n φ)
        (n + 1) rfl (smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) n φ) := by
  apply (smoothLocalExt R A n).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (liftBack_form R A n φ).symm


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem formCocycle_contract (M : ModuleCat.{u} A) (n : ℕ)
    (ell : Module.Dual A Ω[A⁄R]) (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] M) :
    let U := smoothDiagonalEnvelope R A
    let V := smoothDiagonalGenerators R A
    letI : Algebra U A := (smoothDiagonalMultiplication R A).toAlgebra
    ∀ (g : V →ₗ[U] U), extendCovector A g = ell.comp (smoothGeneratorReduction R A).toLinearMap →
      ModuleCat.ofHom (contract g n) ≫ smoothDiagonalFormCocycle R A M n φ =
        smoothDiagonalFormCocycle R A M (n + 1) (φ.comp (contract ell n)) := by
  dsimp only
  let U := smoothDiagonalEnvelope R A
  let V := smoothDiagonalGenerators R A
  let β := smoothDiagonalMultiplication R A
  let : Algebra U A := β.toAlgebra
  let e := smoothGeneratorReduction R A
  intro g hg
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change smoothDiagonalFormCocycle R A M n φ (contract g n z) =
    smoothDiagonalFormCocycle R A M (n + 1) (φ.comp (contract ell n)) z
  simp only [smoothDiagonalFormCocycle, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.comp_apply]
  have hr (k : ℕ) (w : ⋀[U]^k V) :
      (smoothReducedExteriorIso R A k).hom ((1 : A) ⊗ₜ[U,β] w) =
        exteriorPower.map k e.toLinearMap (exteriorBaseChange U A V k ((1 : A) ⊗ₜ[U] w)) := by
    change exteriorGeneratorEquiv e k (exteriorBaseChange U A V k
      ((extendScalarsTensorIso (B := A) (ModuleCat.of U (⋀[U]^k V))).hom
        ((1 : A) ⊗ₜ[U,β] w))) = _
    rw [extendScalarsTensorIso_tmul]
    rfl
  change φ ((smoothReducedExteriorIso R A n).hom ((1 : A) ⊗ₜ[U,β] contract g n z)) =
    φ (contract ell n ((smoothReducedExteriorIso R A (n + 1)).hom ((1 : A) ⊗ₜ[U,β] z)))
  rw [hr, hr]
  have h := exteriorBaseChange_contract (B := A) g n ((1 : A) ⊗ₜ[U] z)
  rw [TensorProduct.AlgebraTensorModule.lTensor_tmul] at h
  rw [h, hg, contract_map]

private def localContraction
    (g : smoothDiagonalGenerators R A →ₗ[smoothDiagonalEnvelope R A] smoothDiagonalEnvelope R A) :
    Cocycle (smoothDiagonalResolution R A).cochainComplex (smoothDiagonalResolution R A).cochainComplex 1 :=
  contractionCocycle (smoothDiagonalCovector R A) g

set_option backward.isDefEq.respectTransparency false in
private theorem localContraction_neg
    (g : smoothDiagonalGenerators R A →ₗ[smoothDiagonalEnvelope R A] smoothDiagonalEnvelope R A)
    (n : ℕ) :
    (localContraction R A g : Cochain (smoothDiagonalResolution R A).cochainComplex
      (smoothDiagonalResolution R A).cochainComplex 1).v
        (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) =
      ((smoothDiagonalResolution R A).cochainComplexXIso _ (n + 1) rfl).hom ≫
        ModuleCat.ofHom (contract g n) ≫ ((smoothDiagonalResolution R A).cochainComplexXIso _ n rfl).inv :=
  contractionCocycle_neg _ g n

set_option backward.isDefEq.respectTransparency false in
private theorem nativeClass_localContraction (ell : Module.Dual A Ω[A⁄R]) :
    letI : Algebra (smoothDiagonalEnvelope R A) A := (smoothDiagonalMultiplication R A).toAlgebra
    ∀ (g : smoothDiagonalGenerators R A →ₗ[smoothDiagonalEnvelope R A] smoothDiagonalEnvelope R A),
      extendCovector A g = ell.comp (smoothGeneratorReduction R A).toLinearMap →
      nativeClass (smoothDiagonalResolution R A) (localContraction R A g) =
        localFormClass R A 1 (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap) := by
  dsimp only
  intro g hg
  let P := smoothDiagonalResolution R A
  let ψ := ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap
  refine nativeClass_eq_extMk P (localContraction R A g) (ModuleCat.ofHom (contract g 0))
    (smoothDiagonalFormCocycle R A (ModuleCat.of A A) 1 ψ) (localContraction_neg R A g 0) ?_
    (smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) 1 ψ)
  have hp : P.π.f 0 =
      covectorAugmentation (smoothDiagonalMultiplication R A) (smoothDiagonalCovector R A) := by
    simp only [P, smoothDiagonalResolution, covectorResolution, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  rw [hp]
  exact contraction_augmented_eq_form R A ell g hg

set_option backward.isDefEq.respectTransparency false in
private theorem localFormClass_comp_left_one (n : ℕ)
    (ell : Module.Dual A Ω[A⁄R]) (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] A) :
    (localFormClass R A 1 (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap)).comp
        (localFormClass R A n φ) (by omega) =
      localFormClass R A (n + 1) (φ.comp (contract ell n)) := by
  let P := smoothDiagonalResolution R A
  obtain ⟨g, hg⟩ := exists_lift_covector R A ell
  rw [← nativeClass_localContraction R A ell g hg]
  let f := smoothDiagonalFormCocycle R A (ModuleCat.of A A) n φ
  let s : P.complex.X (n + 1) ⟶ P.complex.X n := ModuleCat.ofHom (contract g n)
  have he : s ≫ f = smoothDiagonalFormCocycle R A (ModuleCat.of A A) (n + 1)
      (φ.comp (contract ell n)) := formCocycle_contract R A (ModuleCat.of A A) n ell φ g hg
  have hsf : P.complex.d ((n + 1) + 1) (n + 1) ≫ s ≫ f = 0 := by
    rw [he]
    exact smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) (n + 1) _
  have h := nativeClass_comp_extMk P (localContraction R A g) f s (Nat.add_comm 1 n)
    (localContraction_neg R A g n) (smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) n φ) hsf
  simpa only [he, f] using h

set_option backward.isDefEq.respectTransparency false in
/-- The localized Koszul augmentation is the degree-zero form cocycle
of the standard exterior unitor. -/
theorem augment_eq_form_zero :
    (smoothDiagonalResolution R A).π.f 0 =
      smoothDiagonalFormCocycle R A (ModuleCat.of A A) 0 (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap := by
  let U := smoothDiagonalEnvelope R A
  let β := smoothDiagonalMultiplication R A
  simp only [smoothDiagonalResolution, covectorResolution, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change β (exteriorPower.zeroEquiv U _ (exteriorPower.ιMulti U 0 v)) =
    smoothDiagonalFormCocycle R A (ModuleCat.of A A) 0 (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap
      (exteriorPower.ιMulti U 0 v)
  rw [exteriorPower.zeroEquiv_ιMulti, map_one, localized_form_on_wedge]
  exact (exteriorPower.zeroEquiv_ιMulti _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem localFormClass_zero_unit :
    localFormClass R A 0 (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap =
      Ext.mk₀ (𝟙 (localDiagonal R A)) := by
  let P := smoothDiagonalResolution R A
  let f := smoothDiagonalFormCocycle R A (ModuleCat.of A A) 0 (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap
  have he : nativeClass P (Cocycle.ofHom (𝟙 P.cochainComplex)) =
      P.extMk f 1 rfl (smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) 0 _) := by
    refine nativeClass_eq_extMk P _ (𝟙 (P.complex.X 0)) f ?_ ?_
      (smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) 0 _)
    · change (Cochain.ofHom (𝟙 P.cochainComplex)).v (0 : ℤ) 0 (by simp) =
        (P.cochainComplexXIso 0 0 rfl).hom ≫ 𝟙 _ ≫ (P.cochainComplexXIso 0 0 rfl).inv
      rw [Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp, Iso.hom_inv_id]
    · rw [Category.id_comp]
      exact augment_eq_form_zero R A
  rw [show localFormClass R A 0 (exteriorPower.zeroEquiv A Ω[A⁄R]).toLinearMap =
    P.extMk f 1 rfl (smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) 0 _) from rfl,
    ← he, nativeClass_id]

set_option backward.isDefEq.respectTransparency false in
private theorem liftBack_unit :
    liftBack R A (Ext.mk₀ (𝟙 (localDiagonal R A))) = Ext.mk₀ (𝟙 (diagonal R A)) := by
  let α := algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)
  have hα : α.Flat := smoothDiagonalLocalization_flat R A
  let : PreservesFiniteLimits (ModuleCat.extendScalars α) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hα
  simp only [liftBack, smoothLocalExt, adjSelfExtEquiv_symm_apply]
  exact adjBack_unit (ModuleCat.extendRestrictScalarsAdj _)
    (smoothDiagonalExtensionIso R A) _ (smoothDiagonalExtensionIso_adj R A)

private theorem gradeClass_unit :
    smoothAffineHKRClass R A 0 (exteriorPower.ιMulti A 0 Fin.elim0) = Ext.mk₀ (𝟙 (diagonal R A)) := by
  rw [gradeClass_zero_form, ← liftBack_form, localFormClass_zero_unit, liftBack_unit]

set_option backward.isDefEq.respectTransparency false in
/-- Left wedge by one Kähler functional is native Yoneda composition
with its degree-one smooth HKR class. -/
theorem smoothAffineHKRClass_comp_left_one (n : ℕ) (ell : Module.Dual A Ω[A⁄R])
    (z : ⋀[A]^n (Module.Dual A Ω[A⁄R])) :
    (smoothAffineHKRClass R A 1 (exteriorPower.ιMulti A 1 (fun _ => ell))).comp
        (smoothAffineHKRClass R A n z) (by omega) =
      smoothAffineHKRClass R A (n + 1) (wedge ell n z) := by
  rw [smoothAffineHKRClass_one_form, gradeClass_eq_form R A n z, ← liftBack_form R A 1,
    ← liftBack_form R A n, ← liftBack_comp, localFormClass_comp_left_one, liftBack_form,
    gradeClass_eq_form]
  congr 1
  exact LinearMap.ext (fun w => (pairingDual_wedge_contract ell n z w).symm)

local notation "T" => Module.Dual A Ω[A⁄R]
local notation "E" => ExteriorAlgebra A T

set_option backward.isDefEq.respectTransparency false in
private theorem gradeClass_comp_decomposable (a b : ℕ)
    (f : Fin a → T) (y : ⋀[A]^b T) {c : ℕ} (h : a + b = c) :
    (((smoothAffineHKRClass R A c).symm ((smoothAffineHKRClass R A a (exteriorPower.ιMulti A a f)).comp
        (smoothAffineHKRClass R A b y) h)) : E) =
      ((exteriorPower.ιMulti A a f : ⋀[A]^a T) : E) * (y : E) := by
  induction a generalizing c with
  | zero =>
    obtain rfl : c = b := by omega
    have hf : f = Fin.elim0 := Subsingleton.elim _ _
    subst f
    simp only [gradeClass_unit, Ext.mk₀_id_comp, LinearEquiv.symm_apply_apply,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply, one_mul]
  | succ a ih =>
    obtain rfl : c = (a + b) + 1 := by omega
    let tail : ⋀[A]^a T := exteriorPower.ιMulti A a (fun j => f j.succ)
    let e := smoothAffineHKRClass R A 1 (exteriorPower.ιMulti A 1 (fun _ => f 0))
    let x := smoothAffineHKRClass R A a tail
    let z := smoothAffineHKRClass R A b y
    let p : ⋀[A]^(a + b) T := (smoothAffineHKRClass R A (a + b)).symm (x.comp z rfl)
    have hd : (smoothAffineHKRClass R A (a + 1) (exteriorPower.ιMulti A (a + 1) f)).comp z h =
        smoothAffineHKRClass R A (a + b + 1) (wedge (f 0) (a + b) p) := by
      rw [wedge_head a f, ← smoothAffineHKRClass_comp_left_one R A a (f 0)]
      change (e.comp x (Nat.add_comm 1 a)).comp z h = _
      rw [Ext.comp_assoc e x z (Nat.add_comm 1 a) rfl (show 1 + a + b = a + b + 1 by omega)]
      have hp : x.comp z rfl = smoothAffineHKRClass R A (a + b) p :=
        ((smoothAffineHKRClass R A (a + b)).apply_symm_apply _).symm
      rw [hp]
      exact smoothAffineHKRClass_comp_left_one R A (a + b) (f 0) p
    change (((smoothAffineHKRClass R A (a + b + 1)).symm
      ((smoothAffineHKRClass R A (a + 1) (exteriorPower.ιMulti A (a + 1) f)).comp z h)) : E) = _
    rw [hd, LinearEquiv.symm_apply_apply, wedge_coe]
    have hp : (p : E) = (tail : E) * (y : E) := ih (fun j => f j.succ) rfl
    rw [hp, wedge_head a f, wedge_coe, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The native derived Yoneda product is the exterior product under smooth
affine cohomological HKR, over an arbitrary commutative base.
In Mathlib's diagrammatic order, `x.comp y` means first `x`, then the
shift of `y`, and maps to the exterior product of their images in
that order. The determinant convention is `det (f_j (w_i))`, with
no factorial or degree-dependent sign. -/
theorem smoothAffineHKR_yoneda {a b c : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) a)
    (y : relativeCohomology R A (ModuleCat.of A A) b) (h : a + b = c) :
    (((smoothAffineHKRClass R A c).symm (x.comp y h)) : E) =
      (((smoothAffineHKRClass R A a).symm x) : E) * (((smoothAffineHKRClass R A b).symm y) : E) := by
  obtain ⟨v, rfl⟩ := (smoothAffineHKRClass R A a).surjective x
  obtain ⟨z, rfl⟩ := (smoothAffineHKRClass R A b).surjective y
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  let f : (⋀[A]^a T) →ₗ[A] E :=
    (⋀[A]^c T).subtype.comp ((smoothAffineHKRClass R A c).symm.toLinearMap.comp
      ((Ext.postcompOfLinear (smoothAffineHKRClass R A b z) A (diagonal R A) h).comp
        (smoothAffineHKRClass R A a).toLinearMap))
  let g : (⋀[A]^a T) →ₗ[A] E :=
    (LinearMap.mulRight A (z : E)).comp (⋀[A]^a T).subtype
  have he : f = g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro t
    exact gradeClass_comp_decomposable R A a b t z h
  exact DFunLike.congr_fun he v

/-- Cohomological HKR takes the identity extension to the exterior unit. -/
theorem smoothAffineHKR_yoneda_unit :
    (((smoothAffineHKRClass R A 0).symm (Ext.mk₀ (𝟙 (diagonal R A)))) : E) = 1 := by
  rw [← gradeClass_unit, LinearEquiv.symm_apply_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
