module

public import TruthMines.Core.Geometry.Hodge.HKR.SmoothAffineDegreeOne
public import TruthMines.Core.Geometry.Hodge.HKR.CanonicalDegreeZero
import TruthMines.Core.Geometry.Hodge.HKR.KoszulContractionCocycle

/-!
# Intrinsic smooth affine Hochschild–Kostant–Rosenberg

The cohomology comparison is intrinsically the ordered Yoneda product
of degree-one classes from the diagonal ideal sequence. The homology
comparison represents the pairing obtained by native derived cap
followed by the intrinsic scalar counit in degree zero. Hence neither
comparison depends on the particular projective lifts or neighbourhood
used to prove the smooth affine theorem.

These are the canonical exterior and duality identifications in
Hochschild–Kostant–Rosenberg, *Differential forms on regular affine
algebras*, Section 4 and Theorem 5.2, in the ordinary diagonal Ext–Tor
model for smooth algebras over a commutative base. The sign of the
degree-one class accounts for Mathlib's mapping-cone convention.
No explicit bar comparison or scheme-level decomposition is asserted.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra
open TruthMines.Core.Geometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

private abbrev Polyvector := Module.Dual A Ω[A⁄R]
private abbrev SelfExt (n : ℕ) := relativeCohomology R A (ModuleCat.of A A) n

/-- The ordered Yoneda monomial attached to conormal functionals, defined
without smoothness and without any choice of local resolution. -/
def intrinsicYonedaMonomial :
    (n : ℕ) → (Fin n → Module.Dual A Ω[A⁄R]) → relativeCohomology R A (ModuleCat.of A A) n
  | 0, _ => Ext.mk₀ (𝟙 (diagonal R A))
  | n + 1, v => (-(conormalExtOne R A (ModuleCat.of A A) (v 0))).comp
      (intrinsicYonedaMonomial n (fun i => v i.succ)) (Nat.add_comm 1 n)

variable [Algebra.Smooth R A]

set_option backward.isDefEq.respectTransparency false in
private theorem class_left_wedge (n : ℕ) (t : Polyvector R A) (x : ⋀[A]^n (Polyvector R A)) :
    (smoothAffineHKRClass R A 1 (exteriorPower.ιMulti A 1 (fun _ => t))).comp
      (smoothAffineHKRClass R A n x) (Nat.add_comm 1 n) =
    smoothAffineHKRClass R A (n + 1) (wedge t n x) := by
  apply (smoothAffineHKRClass R A (n + 1)).symm.injective
  apply Subtype.ext
  rw [smoothAffineHKR_yoneda, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, wedge_coe, exteriorPower.ιMulti_apply_coe]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The existing smooth HKR class of a decomposable polyvector is exactly
the intrinsic ordered Yoneda monomial. -/
theorem intrinsicYonedaMonomial_eq_hkr (n : ℕ) (v : Fin n → Module.Dual A Ω[A⁄R]) :
    intrinsicYonedaMonomial R A n v =
      smoothAffineHKRClass R A n (exteriorPower.ιMulti A n v) := by
  induction n with
  | zero =>
      change Ext.mk₀ (𝟙 (diagonal R A)) = smoothAffineHKRClass R A 0 (exteriorPower.ιMulti A 0 v)
      apply (smoothAffineHKRClass R A 0).symm.injective
      apply Subtype.ext
      rw [smoothAffineHKR_yoneda_unit, LinearEquiv.symm_apply_apply,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]
  | succ n ih =>
      rw [intrinsicYonedaMonomial, ← smoothAffineHKRClass_one_intrinsic, ih,
        class_left_wedge, wedge_head]

/-- In the smooth case the intrinsic Yoneda monomial is alternating
over the original coefficient algebra. -/
def intrinsicYonedaAlternating (n : ℕ) :
    (Module.Dual A Ω[A⁄R]) [⋀^Fin n]→ₗ[A] relativeCohomology R A (ModuleCat.of A A) n := by
  let W := (smoothAffineHKRClass R A n).toLinearMap.compAlternatingMap (exteriorPower.ιMulti A n)
  have hw (v : Fin n → Module.Dual A Ω[A⁄R]) : intrinsicYonedaMonomial R A n v = W v :=
    intrinsicYonedaMonomial_eq_hkr R A n v
  exact
    { toFun := intrinsicYonedaMonomial R A n
      map_update_add' := fun v i x y => by simp only [hw, AlternatingMap.map_update_add]
      map_update_smul' := fun v i r x => by simp only [hw, AlternatingMap.map_update_smul]
      map_eq_zero_of_eq' := fun v i j h hij => by rw [hw]; exact W.map_eq_zero_of_eq v h hij }

/-- Descend the intrinsic ordered Yoneda monomial through the standard exterior power. -/
def intrinsicHKRClassLinear (n : ℕ) :
    (⋀[A]^n (Module.Dual A Ω[A⁄R])) →ₗ[A] relativeCohomology R A (ModuleCat.of A A) n :=
  exteriorPower.alternatingMapLinearEquiv (intrinsicYonedaAlternating R A n)

theorem intrinsicHKRClassLinear_eq (n : ℕ) :
    intrinsicHKRClassLinear R A n = (smoothAffineHKRClass R A n).toLinearMap := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change intrinsicHKRClassLinear R A n (exteriorPower.ιMulti A n v) =
      smoothAffineHKRClass R A n (exteriorPower.ιMulti A n v)
  rw [intrinsicHKRClassLinear, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact intrinsicYonedaMonomial_eq_hkr R A n v

/-- The intrinsic cohomological HKR isomorphism on the actual diagonal
Ext, built from the conormal classes and the native Yoneda product. -/
def intrinsicSmoothAffineHKRClass (n : ℕ) :
    (⋀[A]^n (Module.Dual A Ω[A⁄R])) ≃ₗ[A] relativeCohomology R A (ModuleCat.of A A) n :=
  LinearEquiv.ofBijective (intrinsicHKRClassLinear R A n) (by
    rw [intrinsicHKRClassLinear_eq]
    exact (smoothAffineHKRClass R A n).bijective)

theorem intrinsicSmoothAffineHKRClass_eq (n : ℕ) :
    intrinsicSmoothAffineHKRClass R A n = smoothAffineHKRClass R A n := by
  apply LinearEquiv.ext
  intro z
  exact DFunLike.congr_fun (intrinsicHKRClassLinear_eq R A n) z

theorem intrinsicSmoothAffineHKRClass_on_wedge (n : ℕ) (v : Fin n → Module.Dual A Ω[A⁄R]) :
    intrinsicSmoothAffineHKRClass R A n (exteriorPower.ιMulti A n v) =
      intrinsicYonedaMonomial R A n v := by
  change intrinsicHKRClassLinear R A n (exteriorPower.ιMulti A n v) = _
  rw [intrinsicHKRClassLinear, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The intrinsic Yoneda monomials determine the exterior comparison uniquely. -/
theorem intrinsicSmoothAffineHKRClass_unique (n : ℕ)
    (F : (⋀[A]^n (Module.Dual A Ω[A⁄R])) →ₗ[A] relativeCohomology R A (ModuleCat.of A A) n)
    (h : ∀ v : Fin n → Module.Dual A Ω[A⁄R],
      F (exteriorPower.ιMulti A n v) = intrinsicYonedaMonomial R A n v) :
    F = (intrinsicSmoothAffineHKRClass R A n).toLinearMap := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  exact (h v).trans (intrinsicSmoothAffineHKRClass_on_wedge R A n v).symm

private abbrev Forms (n : ℕ) := ⋀[A]^n Ω[A⁄R]
private abbrev Polys (n : ℕ) := ⋀[A]^n (Polyvector R A)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar cap functional evaluates the existing smooth affine form by the determinant pairing. -/
theorem intrinsicHKRCapFunctional_formula (n : ℕ) (w : relative R A n)
    (z : ⋀[A]^n (Module.Dual A Ω[A⁄R])) :
    (intrinsicH0Iso R A).hom (relativeCap R A (intrinsicSmoothAffineHKRClass R A n z) (add_zero n) w) =
      exteriorPower.pairingDual A Ω[A⁄R] n z ((smoothAffineHKR R A n).hom w) := by
  rw [← smoothH0_intrinsic, intrinsicSmoothAffineHKRClass_eq, smoothAffineCap_eval, smoothAffineHKRClass_pairing]

/-- The covector on exterior polyvectors obtained by native cap product
and the intrinsic counit on Tor in degree zero. -/
def intrinsicHKRCapFunctional (n : ℕ) (w : relative R A n) :
    Module.Dual A (⋀[A]^n (Module.Dual A Ω[A⁄R])) :=
  ((exteriorPower.pairingDual A Ω[A⁄R] n).flip ((smoothAffineHKR R A n).hom w)).copy
    (fun z => (intrinsicH0Iso R A).hom (relativeCap R A (intrinsicSmoothAffineHKRClass R A n z) (add_zero n) w))
    (funext (intrinsicHKRCapFunctional_formula R A n w))

/-- Recover the intrinsic form from its canonical cap pairing by perfect
determinant duality and finite-projective biduality. -/
def intrinsicHKRForm (n : ℕ) (w : relative R A n) : ⋀[A]^n Ω[A⁄R] :=
  letI : Module.Projective A (⋀[A]^n Ω[A⁄R]) := exteriorPower_projective A Ω[A⁄R] n
  (Module.evalEquiv A (⋀[A]^n Ω[A⁄R])).symm
    ((exteriorDualIso A Ω[A⁄R] n).symm.toLinearMap.dualMap (intrinsicHKRCapFunctional R A n w))

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic form realizes scalar cap as a determinant pairing. -/
theorem intrinsicHKRForm_eval (n : ℕ) (w : relative R A n) (z : ⋀[A]^n (Module.Dual A Ω[A⁄R])) :
    exteriorPower.pairingDual A Ω[A⁄R] n z (intrinsicHKRForm R A n w) =
      (intrinsicH0Iso R A).hom (relativeCap R A (intrinsicSmoothAffineHKRClass R A n z) (add_zero n) w) := by
  let : Module.Projective A (Forms R A n) := exteriorPower_projective A Ω[A⁄R] n
  let e := exteriorDualIso A Ω[A⁄R] n
  let b := intrinsicHKRCapFunctional R A n w
  change e z ((Module.evalEquiv A (Forms R A n)).symm (e.symm.toLinearMap.dualMap b)) = _
  rw [Module.apply_evalEquiv_symm_apply]
  change b (e.symm (e z)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem intrinsicHKRForm_eq (n : ℕ) (w : relative R A n) :
    intrinsicHKRForm R A n w = (smoothAffineHKR R A n).hom w := by
  apply exteriorPairing_separates A Ω[A⁄R] n
  intro z
  rw [intrinsicHKRForm_eval, intrinsicHKRCapFunctional_formula]

/-- The native affine homology comparison from the intrinsic cap
functional, assembled as a linear map. -/
def intrinsicHKRTorLinear (n : ℕ) : relative R A n →ₗ[A] (⋀[A]^n Ω[A⁄R]) :=
  (smoothAffineHKR R A n).hom.hom.copy (intrinsicHKRForm R A n)
    (funext (intrinsicHKRForm_eq R A n))

/-- The intrinsic homological HKR isomorphism on actual diagonal Tor. -/
def intrinsicSmoothAffineHKR (n : ℕ) : relative R A n ≅ ModuleCat.of A (⋀[A]^n Ω[A⁄R]) :=
  (LinearEquiv.ofBijective (intrinsicHKRTorLinear R A n) (by
    have h : intrinsicHKRTorLinear R A n = (smoothAffineHKR R A n).hom.hom :=
      LinearMap.ext (intrinsicHKRForm_eq R A n)
    rw [h]
    exact (smoothAffineHKR R A n).toLinearEquiv.bijective)).toModuleIso

theorem intrinsicSmoothAffineHKR_eq (n : ℕ) :
    intrinsicSmoothAffineHKR R A n = smoothAffineHKR R A n := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact intrinsicHKRForm_eq R A n

/-- Any form that realizes the canonical cap pairing is the intrinsic HKR form. -/
theorem intrinsicSmoothAffineHKR_unique (n : ℕ) (w : relative R A n) (η : ⋀[A]^n Ω[A⁄R])
    (h : ∀ z, exteriorPower.pairingDual A Ω[A⁄R] n z η =
      (intrinsicH0Iso R A).hom (relativeCap R A (intrinsicSmoothAffineHKRClass R A n z) (add_zero n) w)) :
    η = (intrinsicSmoothAffineHKR R A n).hom w := by
  apply exteriorPairing_separates A Ω[A⁄R] n
  intro z
  change exteriorPower.pairingDual A Ω[A⁄R] n z η =
    exteriorPower.pairingDual A Ω[A⁄R] n z (intrinsicHKRForm R A n w)
  exact (h z).trans (intrinsicHKRForm_eval R A n w z).symm

end TruthMines.Core.Geometry.Hodge.Hochschild
