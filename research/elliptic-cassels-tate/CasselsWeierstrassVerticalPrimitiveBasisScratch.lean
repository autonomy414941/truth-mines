import CasselsWeierstrassVerticalTranslationValuationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassVerticalPrimitiveBasisScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassIntegralGenericFieldScratch CasselsWeierstrassVerticalDvrScratch
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalSecantScratch
open CasselsWeierstrassVerticalValuationScratch CasselsWeierstrassVerticalGenericSecantScratch
open CasselsWeierstrassVerticalTranslationValuationScratch CasselsValuationNormalizationScratch
open CasselsWeierstrassGenericPointScratch
open scoped Polynomial.Bivariate WithZero

variable {R K k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable [Field K] [Field k] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)
variable (π : R) (hπ : π ≠ 0) (hk : RingHom.ker φ = Ideal.span {π})
local notation "A" => W.CoordinateRing
local notation "T" => verticalRing W φ
local notation "Wg" => W.map (algebraMap R K)
local notation "Lg" => Affine.FunctionField Wg

/-- The map from the integral model into the true generic function
field. -/
def genericCoordinate : A →+* Lg :=
  (integralToGenericFunction (K := K) W).comp (algebraMap A W.FunctionField)

theorem genericCoordinate_from_vertical (x : A) :
    verticalGenericImage (K := K) W φ (algebraMap A T x) = genericCoordinate (K := K) W x := by
  change integralToGenericFunction (K := K) W (algebraMap T W.FunctionField (algebraMap A T x)) =
    integralToGenericFunction (K := K) W (algebraMap A W.FunctionField x)
  rw [← IsScalarTower.algebraMap_apply]

theorem genericVerticalValuation_coordinate_eq_one (u : A) :
    genericVerticalValuation (K := K) W φ π hπ hk (genericCoordinate W u) = 1 ↔
      specializeCoordinate W φ u ≠ 0 := by
  let e := integralGenericFunctionEquiv (K := K) W
  let x := algebraMap A W.FunctionField u
  have h : e.symm (genericCoordinate (K := K) W u) = x := e.symm_apply_apply x
  change verticalValuation W φ π hπ hk (e.symm (genericCoordinate W u)) = 1 ↔ _
  rw [h]
  exact verticalValuation_eq_one_iff_specialize W φ π hπ hk u

/-- For the rank-two polynomial basis, primitive means a nonvanishing
coefficient in one of the two actual residue polynomials. -/
theorem specialize_basis_ne_zero (P Q : R[X]) :
    specializeCoordinate W φ (P • (1 : A) + Q • AdjoinRoot.root W.polynomial) ≠ 0 ↔
      P.map φ ≠ 0 ∨ Q.map φ ≠ 0 := by
  simp only [map_add,specializeCoordinate_smul,map_one,specializeCoordinate_Y]
  have h : P.map φ • (1 : Affine.CoordinateRing (W.map φ)) +
      Q.map φ • AdjoinRoot.root (W.map φ).polynomial = 0 ↔
      P.map φ = 0 ∧ Q.map φ = 0 :=
    ⟨CoordinateRing.smul_basis_eq_zero,by rintro ⟨hP,hQ⟩; rw [hP,hQ,zero_smul,zero_smul,zero_add]⟩
  rw [ne_eq,h,not_and_or]

/-- Every valuation unit is a quotient of two primitive integral
coordinates, by localization at the special-fibre generic point. -/
theorem genericVerticalValuation_one_primitive_quotient (x : Lg)
    (hx : genericVerticalValuation W φ π hπ hk x = 1) :
    ∃ a b : A, specializeCoordinate W φ a ≠ 0 ∧ specializeCoordinate W φ b ≠ 0 ∧
      x * genericCoordinate W b = genericCoordinate W a := by
  obtain ⟨u,hu⟩ := (genericVerticalValuation_eq_one W φ π hπ hk x).1 hx
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (verticalPrime W φ).primeCompl u.val
  have hn : specializeCoordinate W φ b.val ≠ 0 := b.prop
  have hvb := (genericVerticalValuation_coordinate_eq_one (K := K) W φ π hπ hk b.val).2 hn
  have hEq := congrArg (verticalGenericImage (K := K) W φ) he
  change verticalGenericImage (K := K) W φ
    (u.val * (algebraMap A T b.val)) = verticalGenericImage (K := K) W φ (algebraMap A T a) at hEq
  rw [map_mul,hu,genericCoordinate_from_vertical,genericCoordinate_from_vertical] at hEq
  refine ⟨a,b.val,?_,hn,hEq⟩
  apply (genericVerticalValuation_coordinate_eq_one (K := K) W φ π hπ hk a).1
  rw [← hEq,map_mul,hx,hvb,mul_one]

@[simp]
theorem genericCoordinate_scalar (r : R) :
    genericCoordinate (K := K) W (algebraMap R A r) =
      algebraMap K Lg (algebraMap R K r) := by
  change integralToGenericFunction W _ = _
  rw [integralToGenericFunction_of_coordinate]
  change algebraMap (Affine.CoordinateRing Wg) Lg
    (specializeCoordinate W (algebraMap R K) (algebraMap R A r)) = _
  rw [specializeCoordinate_scalar,← IsScalarTower.algebraMap_apply]

@[simp]
theorem genericCoordinate_X :
    genericCoordinate (K := K) W (algebraMap R[X] A X) = genericX Wg := by
  change integralToGenericFunction W _ = _
  rw [integralToGenericFunction_of_coordinate]
  have he : CoordinateRing.map W (algebraMap R K) (algebraMap R[X] A X) =
      algebraMap K[X] (Affine.CoordinateRing Wg) X := by
    have hR : (X : R[X]) • (1 : A) = algebraMap R[X] A X := by rw [Algebra.smul_def,mul_one]
    rw [← hR]
    change specializeCoordinate W (algebraMap R K) ((X : R[X]) • (1 : A)) = _
    rw [specializeCoordinate_smul,map_one,Polynomial.map_X,Algebra.smul_def,mul_one]
  rw [he]
  rfl

@[simp]
theorem genericCoordinate_Y :
    genericCoordinate (K := K) W (AdjoinRoot.root W.polynomial) = genericY Wg := by
  change integralToGenericFunction W _ = _
  rw [integralToGenericFunction_of_coordinate]
  exact congrArg (algebraMap (Affine.CoordinateRing Wg) Lg)
    (specializeCoordinate_Y W (algebraMap R K))

/-- All integral polynomials embed by their actual generic X
coordinate, with genuine coefficient maps. -/
theorem genericCoordinate_poly (P : R[X]) :
    genericCoordinate (K := K) W (algebraMap R[X] A P) =
      P.eval₂ ((algebraMap K Lg).comp (algebraMap R K)) (genericX Wg) := by
  have he : (genericCoordinate (K := K) W).comp (algebraMap R[X] A) =
      Polynomial.eval₂RingHom ((algebraMap K Lg).comp (algebraMap R K)) (genericX Wg) := by
    apply Polynomial.ringHom_ext
    · intro a
      change genericCoordinate (K := K) W (algebraMap R A a) =
        Polynomial.eval₂ _ _ (C a)
      rw [Polynomial.eval₂_C]
      exact genericCoordinate_scalar W a
    · change genericCoordinate (K := K) W (algebraMap R[X] A X) = Polynomial.eval₂ _ _ X
      rw [Polynomial.eval₂_X,genericCoordinate_X]
  exact DFunLike.congr_fun he P

#print axioms genericVerticalValuation_coordinate_eq_one
#print axioms genericVerticalValuation_one_primitive_quotient
#print axioms genericCoordinate_poly

end CasselsWeierstrassVerticalPrimitiveBasisScratch
