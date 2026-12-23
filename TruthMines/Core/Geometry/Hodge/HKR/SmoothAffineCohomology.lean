module

public import TruthMines.Core.Geometry.Hodge.HKR.SmoothAffineHKR
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Whiskering
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# Smooth affine cohomological Hochschild–Kostant–Rosenberg

The actual derived Ext of the diagonal over its enveloping algebra is
the module of homomorphisms from the exterior Kähler degree to the
coefficient module. The equivalence is natural in arbitrary symmetric
coefficients. Finite projective exterior duality gives the equivalent
polyvector expression and the determinant evaluation in both exterior
arguments.

Kaledin's *Homological methods in Non-commutative Geometry*, Theorem 1.2,
gives the field case with diagonal coefficients. The same Koszul argument
is carried out here over any commutative base with symmetric coefficients,
using the projective smooth diagonal in `SmoothAffineHKR.lean`.
The source is Ext over the enveloping algebra. Its standard identification
with bar-cochain cohomology for ground-projective algebras is not asserted
for the general smooth case, where ground flatness need not imply ground
projectivity. The comparison is characterized on actual localized Ext
classes without exposing its auxiliary proof constructions. No Yoneda
product comparison is claimed.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

section Resolution

variable {C : Type*} [Category C] [CategoryTheory.Abelian C] [HasExt C]
  {S : Type*} [CommRing S] [CategoryTheory.Linear S C] {X Y : C}

private theorem extMk_zero_degree {P : ProjectiveResolution X} {f : P.complex.X 0 ⟶ Y}
    (hf : P.complex.d 1 0 ≫ f = 0) (he : P.extMk f 1 rfl hf = 0) : f = 0 := by
  have h := congrArg (P.extEquivCohomologyClass (Y := Y) (n := 0)) he
  rw [P.extEquivCohomologyClass_extMk, P.extEquivCohomologyClass_zero,
    CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
    CochainComplex.HomComplex.Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by omega)] at h
  obtain ⟨g, hg⟩ := h
  have hg0 : g = 0 :=
    (CochainComplex.isZero_of_isStrictlyLE P.cochainComplex 0 1 (by decide)).eq_of_src _ _
  rw [hg0, comp_zero] at hg
  exact (cancel_epi (P.cochainComplexXIso 0 0 rfl).hom).1 (by simpa using hg.symm)

private def resolutionClassLinearMap (P : ProjectiveResolution X) (n : ℕ)
    (h : ∀ i j (f : P.complex.X j ⟶ Y), P.complex.d i j ≫ f = 0) :
    (P.complex.X n ⟶ Y) →ₗ[S] Ext X Y n where
  toFun f := P.extMk f (n + 1) rfl (h _ _ f)
  map_add' f g := (P.add_extMk f g (n + 1) rfl (h _ _ f) (h _ _ g)).symm
  map_smul' r f := (P.smul_extMk r f (n + 1) rfl (h _ _ f)).symm

private def resolutionClassLinearEquiv (P : ProjectiveResolution X) (n : ℕ)
    (h : ∀ i j (f : P.complex.X j ⟶ Y), P.complex.d i j ≫ f = 0) :
    (P.complex.X n ⟶ Y) ≃ₗ[S] Ext X Y n :=
  LinearEquiv.ofBijective (resolutionClassLinearMap P n h) (by
    constructor
    · apply (injective_iff_map_eq_zero (resolutionClassLinearMap (S := S) P n h)).2
      intro f hf
      change P.extMk f (n + 1) rfl (h _ _ f) = 0 at hf
      cases n with
      | zero => exact extMk_zero_degree (h _ _ f) hf
      | succ n =>
        obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff f _ rfl (h _ _ f) n rfl).1 hf
        simpa [h] using hg.symm
    · intro x
      obtain ⟨f, _, hfx⟩ := P.extMk_surjective x (n + 1) rfl
      exact ⟨f, hfx⟩)

end Resolution

section Scalar

variable {C D S : Type*} [CommRing C] [CommRing D] [CommRing S]
  [Algebra C D] [Algebra C S] [Algebra D S] [IsScalarTower C D S]

set_option backward.isDefEq.respectTransparency false in
private def extensionHomLinearEquiv (X : ModuleCat D) (Y : ModuleCat S) :
    (((linearCoyoneda C (ModuleCat S)).obj
        (Opposite.op ((ModuleCat.extendScalars (algebraMap D S)).obj X))).obj Y) ≃ₗ[C]
      (((linearCoyoneda C (ModuleCat D)).obj (Opposite.op X)).obj
        ((ModuleCat.restrictScalars (algebraMap D S)).obj Y)) :=
  { (ModuleCat.extendRestrictScalarsAdj (algebraMap D S)).homEquiv X Y with
    map_add' := fun a b => ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    map_smul' := fun c a => ModuleCat.hom_ext (LinearMap.ext fun x => by
      let a' : ((ModuleCat.extendScalars (algebraMap D S)).obj X) ⟶ Y := a
      change (algebraMap C S c) • a' ((1 : S) ⊗ₜ[D,algebraMap D S] x) =
        (algebraMap D S (algebraMap C D c)) • a' ((1 : S) ⊗ₜ[D,algebraMap D S] x)
      rw [← IsScalarTower.algebraMap_apply C D S]) }

set_option backward.isDefEq.respectTransparency false in
private def extensionHomIso (X : ModuleCat D) :
    (linearCoyoneda C (ModuleCat S)).obj
        (Opposite.op ((ModuleCat.extendScalars (algebraMap D S)).obj X)) ≅
      ModuleCat.restrictScalars (algebraMap D S) ⋙
        (linearCoyoneda C (ModuleCat D)).obj (Opposite.op X) :=
  NatIso.ofComponents (fun Y => (extensionHomLinearEquiv (C := C) X Y).toModuleIso) (by
    intro M N g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (ModuleCat.extendRestrictScalarsAdj (algebraMap D S)).homEquiv_naturality_right f g)

end Scalar

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

/-- Ordinary enveloping-algebra derived Ext of the diagonal with the symmetric
bimodule obtained by restricting an `A`-module along multiplication. -/
abbrev relativeCohomology (M : ModuleCat.{u} A) (n : ℕ) :=
  Ext (diagonal R A) ((ModuleCat.restrictScalars (multiplication R A)).obj M) n

set_option backward.isDefEq.respectTransparency false in
/-- Cochains into a symmetric module vanish on the localized Koszul differential. -/
theorem smoothDiagonalHom_d_zero (M : ModuleCat.{u} A) (i j : ℕ)
    (f : (smoothDiagonalResolution R A).complex.X j ⟶
      (ModuleCat.restrictScalars (smoothDiagonalMultiplication R A)).obj M) :
    (smoothDiagonalResolution R A).complex.d i j ≫ f = 0 := by
  let Q := smoothDiagonalResolution R A
  let β := smoothDiagonalMultiplication R A
  let adj := ModuleCat.extendRestrictScalarsAdj β
  obtain ⟨g, rfl⟩ := (adj.homEquiv _ _).surjective f
  rw [← adj.homEquiv_naturality_left]
  have hzero : (ModuleCat.extendScalars β).map (Q.complex.d i j) = 0 :=
    smoothReducedComplex_d_zero R A i j
  rw [hzero, zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The actual Koszul cochain representing a form-coordinate homomorphism.
It is the map on the localized resolution term obtained by ordinary
scalar adjunction from the corresponding map after reduction. -/
@[expose] def smoothDiagonalFormCocycle (M : ModuleCat.{u} A) (n : ℕ)
    (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] M) :
    (smoothDiagonalResolution R A).complex.X n ⟶
      (ModuleCat.restrictScalars (smoothDiagonalMultiplication R A)).obj M :=
  (ModuleCat.extendRestrictScalarsAdj (smoothDiagonalMultiplication R A)).homEquiv _ _
    ((smoothReducedExteriorIso R A n).hom ≫ ModuleCat.ofHom φ)

/-- Maps into symmetric coefficients annihilate the Koszul differential,
in particular the cochain attached to a form-coordinate homomorphism. -/
theorem smoothDiagonalFormCocycle_closed (M : ModuleCat.{u} A) (n : ℕ)
    (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] M) :
    (smoothDiagonalResolution R A).complex.d (n + 1) n ≫
      smoothDiagonalFormCocycle R A M n φ = 0 :=
  smoothDiagonalHom_d_zero R A M (n + 1) n _

set_option backward.isDefEq.respectTransparency false in
/-- The class of a form-coordinate homomorphism in the original envelope.
It is represented by the actual localized projective-resolution cocycle,
then transported back by the derived localization adjunction. -/
@[expose] def smoothDiagonalCohomologyClass (M : ModuleCat.{u} A) (n : ℕ)
    (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] M) : relativeCohomology R A M n := by
  let D := Envelope R A
  let d := smoothDiagonalDenominator R A
  let U := smoothDiagonalEnvelope R A
  let α := algebraMap D U
  let β := smoothDiagonalMultiplication R A
  let μ := multiplication R A
  have hαβ : β.comp α = μ := liftedMultiplication_comp R A d (smoothDiagonalDenominator_mem R A)
  have hα : α.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat U (Submonoid.powers d))
  letI : PreservesFiniteLimits (ModuleCat.extendScalars α) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hα
  let e0 := smoothDiagonalExtensionIso R A
  let eM := ModuleCat.restrictScalarsComp'App α β μ hαβ.symm M
  let x := (smoothDiagonalResolution R A).extMk (smoothDiagonalFormCocycle R A M n φ)
    (n + 1) rfl (smoothDiagonalFormCocycle_closed R A M n φ)
  exact ((ModuleCat.extendRestrictScalarsAdj α).extEquiv
    ((Ext.mk₀ e0.hom).comp x (zero_add n))).comp (Ext.mk₀ eM.inv) (add_zero n)

set_option backward.isDefEq.respectTransparency false in
/-- Contravariant Hom out of the smooth projective diagonal resolution identifies
derived Ext with the Hom out of the native exterior Kähler degree, naturally
in symmetric coefficient modules. -/
def smoothCohomologicalHKRHomIso (n : ℕ) :
    ModuleCat.restrictScalars (multiplication R A) ⋙ linearExtFunctorObj A (diagonal R A) n ≅
      (linearCoyoneda A (ModuleCat.{u} A)).obj (Opposite.op (ModuleCat.of A (⋀[A]^n Ω[A⁄R]))) := by
  let D := Envelope R A
  let d := smoothDiagonalDenominator R A
  let U := smoothDiagonalEnvelope R A
  let α := algebraMap D U
  let β := smoothDiagonalMultiplication R A
  let μ := multiplication R A
  have hαβ : β.comp α = μ := liftedMultiplication_comp R A d (smoothDiagonalDenominator_mem R A)
  letI aD : Algebra A D := inferInstance
  letI dU : Algebra D U := inferInstance
  letI aU : Algebra A U := (α.comp (algebraMap A D)).toAlgebra
  letI : (ModuleCat.restrictScalars α).Linear A :=
    { map_smul := fun g r => ModuleCat.hom_ext (LinearMap.ext fun x => by
        change (algebraMap A U r) • g x = α (algebraMap A D r) • g x
        rfl) }
  letI uA : Algebra U A := β.toAlgebra
  letI aA : Algebra A A := Algebra.id A
  letI : SMul A U := aU.toSMul
  letI : SMul U A := uA.toSMul
  have hβA : algebraMap A A = (algebraMap U A).comp (algebraMap A U) := by
    apply RingHom.ext
    intro a
    change a = β (α (algebraMap A D a))
    have h := RingHom.congr_fun hαβ (algebraMap A D a)
    change β (α (algebraMap A D a)) = μ (a ⊗ₜ[R] (1 : A)) at h
    rw [h]
    change a = a * 1
    rw [mul_one]
  letI : @IsScalarTower A U A aU.toSMul uA.toSMul aA.toSMul :=
    @IsScalarTower.of_algebraMap_eq' A U A _ _ _ aU uA aA hβA
  let Q := smoothDiagonalResolution R A
  let E := ModuleCat.extendScalars α
  let G := ModuleCat.restrictScalars α
  have hα : α.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat U (Submonoid.powers d))
  letI : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hα
  let MU := ModuleCat.restrictScalars β
  let MD := ModuleCat.restrictScalars μ
  let X := diagonal R A
  let Y := quotientModule β
  let Dext := linearExtFunctorObj A X n
  let Uext := linearExtFunctorObj A (E.obj X) n
  let Qext := linearExtFunctorObj A Y n
  let e0 : E.obj X ≅ Y := smoothDiagonalExtensionIso R A
  let adj := ModuleCat.extendRestrictScalarsAdj α
  let en : G ⋙ Dext ≅ Uext :=
    NatIso.ofComponents
      (fun Z => (adj.extLinearEquiv A (X := X) (Y := Z) (n := n)).symm.toModuleIso) (by
        intro Z Z' g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact adj.extEquiv_symm_naturality_right₀ x g)
  let e1 : MD ⋙ Dext ≅ MU ⋙ Uext :=
    Functor.isoWhiskerRight (ModuleCat.restrictScalarsComp' α β μ hαβ.symm) Dext ≪≫
      Functor.associator MU G Dext ≪≫ Functor.isoWhiskerLeft MU en
  let e2 : MU ⋙ Uext ≅ MU ⋙ Qext :=
    Functor.isoWhiskerLeft MU ((linearExtFunctor A (ModuleCat.{u} U) n).mapIso e0.symm.op)
  let hD (M : ModuleCat A) := smoothDiagonalHom_d_zero R A M
  let UHom := (linearCoyoneda A (ModuleCat U)).obj (Opposite.op (Q.complex.X n))
  let ec : MU ⋙ UHom ≅ MU ⋙ Qext :=
    NatIso.ofComponents (fun M =>
      (resolutionClassLinearEquiv (S := A) Q n (hD M)).toModuleIso) (by
        intro M N g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        exact (Q.extMk_comp_mk₀ f (n + 1) rfl (hD M _ _ f) (MU.map g)).symm)
  let e4 : (linearCoyoneda A (ModuleCat A)).obj (Opposite.op ((smoothReducedComplex R A).X n)) ≅
      MU ⋙ UHom := extensionHomIso (C := A) (Q.complex.X n)
  exact e1 ≪≫ e2 ≪≫ ec.symm ≪≫ e4.symm ≪≫
    (linearCoyoneda A (ModuleCat A)).mapIso (smoothReducedExteriorIso R A n).symm.op

/-- The degreewise A-linear cohomological HKR comparison in Hom form. -/
def smoothCohomologicalHKRHom (M : ModuleCat.{u} A) (n : ℕ) :
    relativeCohomology R A M n ≃ₗ[A] ((⋀[A]^n Ω[A⁄R]) →ₗ[A] M) :=
  ((smoothCohomologicalHKRHomIso R A n).app M).toLinearEquiv.trans (ModuleCat.homLinearEquiv (S := A))

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the Hom comparison is the explicit native Ext class
represented on the localized smooth diagonal, in every degree. -/
theorem smoothCohomologicalHKRHom_symm_apply (M : ModuleCat.{u} A) (n : ℕ)
    (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] M) :
    (smoothCohomologicalHKRHom R A M n).symm φ = smoothDiagonalCohomologyClass R A M n φ := by
  rfl

/-- The cohomological HKR comparison returns the form-coordinate map of
the indicated native Ext class. -/
theorem smoothCohomologicalHKRHom_on_class (M : ModuleCat.{u} A) (n : ℕ)
    (φ : (⋀[A]^n Ω[A⁄R]) →ₗ[A] M) :
    smoothCohomologicalHKRHom R A M n (smoothDiagonalCohomologyClass R A M n φ) = φ := by
  rw [← smoothCohomologicalHKRHom_symm_apply]
  exact LinearEquiv.apply_symm_apply _ _

/-- Postcomposition in the coefficient module commutes with the HKR comparison. -/
theorem smoothCohomologicalHKRHom_naturality (n : ℕ) {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (x : relativeCohomology R A M n) :
    smoothCohomologicalHKRHom R A N n
      (x.comp (Ext.mk₀ ((ModuleCat.restrictScalars (multiplication R A)).map g)) (Nat.add_zero n)) = g.hom.comp (smoothCohomologicalHKRHom R A M n x) := by
  exact congrArg ModuleCat.Hom.hom (DFunLike.congr_fun
    (ModuleCat.hom_ext_iff.mp ((smoothCohomologicalHKRHomIso R A n).hom.naturality g)) x)


section ExteriorDual

open Function

variable {B : Type u} [CommRing B]

variable {M N : Type u} [AddCommGroup M] [Module B M]
  [AddCommGroup N] [Module B N]

private theorem pairingDual_natural (f : M →ₗ[B] N) (n : ℕ) :
    (exteriorPower.pairingDual B M n).comp (exteriorPower.map n f.dualMap) =
      (exteriorPower.map n f).dualMap.comp (exteriorPower.pairingDual B N n) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro φ
  change exteriorPower.pairingDual B M n (exteriorPower.map n f.dualMap
      (exteriorPower.ιMulti B n φ)) =
    (exteriorPower.map n f).dualMap (exteriorPower.pairingDual B N n (exteriorPower.ιMulti B n φ))
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change exteriorPower.pairingDual B M n (exteriorPower.map n f.dualMap
      (exteriorPower.ιMulti B n φ)) (exteriorPower.ιMulti B n v) =
    (exteriorPower.map n f).dualMap
      (exteriorPower.pairingDual B N n (exteriorPower.ιMulti B n φ)) (exteriorPower.ιMulti B n v)
  simp [exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_def]

/-- The determinant pairing into the dual of the exterior degree is
perfect for every finite projective module. -/
theorem bijective_pairingDual_of_projective [Module.Projective B M] [Module.Finite B M]
    (n : ℕ) : Bijective (exteriorPower.pairingDual B M n) := by
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' B M
  let F := Fin k → B
  obtain ⟨i, hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let im := exteriorPower.map n p.dualMap
  let sm := exteriorPower.map n i.dualMap
  let io := (exteriorPower.map n p).dualMap
  let so := (exteriorPower.map n i).dualMap
  have hm : sm.comp im = LinearMap.id := by
    dsimp only [sm, im]
    rw [← exteriorPower.map_comp]
    have hd : i.dualMap.comp p.dualMap = LinearMap.id := by
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro v
      change φ ((p.comp i) v) = φ v
      rw [hi]
      rfl
    rw [hd, exteriorPower.map_id]
  have ho : so.comp io = LinearMap.id := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro v
    change φ (((exteriorPower.map n p).comp (exteriorPower.map n i)) v) = φ v
    rw [← exteriorPower.map_comp, hi, exteriorPower.map_id]
    rfl
  let : Module.Free B F := Module.Free.of_basis (Pi.basisFun B (Fin k))
  let : Module.Finite B F := .of_basis (Pi.basisFun B (Fin k))
  have hf : Bijective (exteriorPower.pairingDual B F n) := exteriorPower.bijective_pairingDual B F n
  constructor
  · intro x y hxy
    have hEq : im x = im y := hf.1 (by
      change ((exteriorPower.pairingDual B F n).comp im) x =
        ((exteriorPower.pairingDual B F n).comp im) y
      rw [pairingDual_natural p n]
      exact congrArg io hxy)
    have hEq' := congrArg sm hEq
    change (sm.comp im) x = (sm.comp im) y at hEq'
    rw [hm] at hEq'
    exact hEq'
  · intro y
    obtain ⟨x, hx⟩ := hf.2 (io y)
    refine ⟨sm x, ?_⟩
    change ((exteriorPower.pairingDual B M n).comp sm) x = y
    rw [pairingDual_natural i n]
    change so (exteriorPower.pairingDual B F n x) = y
    rw [hx]
    change (so.comp io) y = y
    rw [ho]
    rfl


private def wedgeDualTensorHomEquiv (n : ℕ) [Module.Finite B M] [Module.Projective B M] :
    ((⋀[B]^n (Module.Dual B M)) ⊗[B] N) ≃ₗ[B] ((⋀[B]^n M) →ₗ[B] N) := by
  let : Module.Projective B (⋀[B]^n M) := exteriorPower_projective B M n
  let e := LinearEquiv.ofBijective (exteriorPower.pairingDual B M n)
    (bijective_pairingDual_of_projective n)
  exact (TensorProduct.congr e (LinearEquiv.refl B N)).trans (dualTensorHomEquiv B (⋀[B]^n M) N)

private theorem wedgeDualTensorHomEquiv_postcomp (n : ℕ)
    [Module.Finite B M] [Module.Projective B M]
    {P : Type u} [AddCommGroup P] [Module B P] (g : N →ₗ[B] P)
    (x : (⋀[B]^n (Module.Dual B M)) ⊗[B] N) :
    wedgeDualTensorHomEquiv n (TensorProduct.map LinearMap.id g x) =
      g.comp (wedgeDualTensorHomEquiv n x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro d m
    ext w
    simp [wedgeDualTensorHomEquiv, LinearEquiv.trans_apply]
  · intro a b ha hb
    rw [(TensorProduct.map (LinearMap.id : (⋀[B]^n (Module.Dual B M)) →ₗ[B] _) g).map_add,
      (wedgeDualTensorHomEquiv (M := M) (N := P) n).map_add,
      (wedgeDualTensorHomEquiv (M := M) (N := N) n).map_add, LinearMap.comp_add, ha, hb]

end ExteriorDual

/-- The degreewise A-linear cohomological HKR comparison in polyvector form,
with the native exterior power of the dual of the Kähler module. -/
def smoothCohomologicalHKR (M : ModuleCat.{u} A) (n : ℕ) :
    relativeCohomology R A M n ≃ₗ[A] ((⋀[A]^n (Module.Dual A Ω[A⁄R])) ⊗[A] M) :=
  (smoothCohomologicalHKRHom R A M n).trans (wedgeDualTensorHomEquiv n).symm

/-- The polyvector form is natural in the coefficient module, with
postcomposition on derived Ext and tensoring of its linear map on the right. -/
theorem smoothCohomologicalHKR_naturality (n : ℕ) {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (x : relativeCohomology R A M n) :
    smoothCohomologicalHKR R A N n
      (x.comp (Ext.mk₀ ((ModuleCat.restrictScalars (multiplication R A)).map g)) (Nat.add_zero n)) =
      TensorProduct.map LinearMap.id g.hom (smoothCohomologicalHKR R A M n x) := by
  let eM := wedgeDualTensorHomEquiv (B := A) (M := Ω[A⁄R]) (N := M) n
  let eN := wedgeDualTensorHomEquiv (B := A) (M := Ω[A⁄R]) (N := N) n
  let y := x.comp (Ext.mk₀ ((ModuleCat.restrictScalars (multiplication R A)).map g)) (Nat.add_zero n)
  let w := eM.symm (smoothCohomologicalHKRHom R A M n x)
  apply eN.injective
  change eN (eN.symm (smoothCohomologicalHKRHom R A N n y)) =
    eN (TensorProduct.map LinearMap.id g.hom w)
  have he : eN (TensorProduct.map LinearMap.id g.hom w) = g.hom.comp (eM w) :=
    wedgeDualTensorHomEquiv_postcomp n g.hom w
  rw [eN.apply_symm_apply, he]
  change smoothCohomologicalHKRHom R A N n y =
    g.hom.comp (eM (eM.symm (smoothCohomologicalHKRHom R A M n x)))
  rw [eM.apply_symm_apply]
  exact smoothCohomologicalHKRHom_naturality R A n g x

/-- The duality between the polyvector and Hom coordinates evaluates the
coefficient of decomposable exterior arguments by the usual determinant.
No factorial is inverted. -/
theorem smoothCohomologicalHKR_inverse_wedge (M : ModuleCat.{u} A) (n : ℕ)
    (f : Fin n → Module.Dual A Ω[A⁄R]) (w : Fin n → Ω[A⁄R]) (m : M) :
    smoothCohomologicalHKRHom R A M n
      ((smoothCohomologicalHKR R A M n).symm ((exteriorPower.ιMulti A n f) ⊗ₜ[A] m))
      (exteriorPower.ιMulti A n w) =
        (Matrix.of (fun i j => f j (w i))).det • m := by
  simp only [smoothCohomologicalHKR, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply]
  simp [wedgeDualTensorHomEquiv, LinearEquiv.trans_apply]


/-- With the diagonal coefficient itself, cohomological HKR has the
classical form as exterior powers of actual relative derivations. -/
def smoothAffineHKRDerivations (n : ℕ) :
    relativeCohomology R A (ModuleCat.of A A) n ≃ₗ[A] (⋀[A]^n (Derivation R A A)) := by
  let d : Module.Dual A Ω[A⁄R] ≃ₗ[A] Derivation R A A :=
    KaehlerDifferential.linearMapEquivDerivation R A
  exact (smoothCohomologicalHKR R A (ModuleCat.of A A) n).trans
    ((TensorProduct.rid A _).trans (exteriorGeneratorEquiv d n))

end TruthMines.Core.Geometry.Hodge.Hochschild
