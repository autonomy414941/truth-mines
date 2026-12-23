import CasselsWeierstrassGoodReductionRingScratch
import Mathlib.RingTheory.Localization.Algebra

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassIntegralGenericFieldScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGoodReductionRingScratch
open scoped Polynomial.Bivariate

variable {R K : Type} [CommRing R] [IsDomain R] [Field K]
variable [Algebra R K] [IsFractionRing R K]

private theorem clearPolynomialDenominator (p : K[X]) :
    ∃ d : nonZeroDivisors R, ∃ P : R[X],
      p * C (algebraMap R K d.val) = P.map (algebraMap R K) := by
  letI := Polynomial.algebra R K
  let M : Submonoid R[X] := (nonZeroDivisors R).map C
  letI : IsLocalization M K[X] := Polynomial.isLocalization (nonZeroDivisors R) K
  obtain ⟨⟨P,q⟩,hq⟩ := IsLocalization.surj M p
  obtain ⟨d,hd,he⟩ := q.prop
  refine ⟨⟨d,hd⟩,P,?_⟩
  change p * (q.val.map (algebraMap R K)) = P.map (algebraMap R K) at hq
  rwa [← he,Polynomial.map_C] at hq

variable (W : WeierstrassCurve.Affine R)
local notation "Wₖ" => W.map (algebraMap R K)
local notation "A" => W.CoordinateRing
local notation "B" => Affine.CoordinateRing Wₖ
local notation "L" => Affine.FunctionField Wₖ

/-- Clear a single coefficient denominator for an actual element of
the generic Weierstrass coordinate ring, using its rank-two basis. -/
theorem clearGenericCoordinateDenominator (x : B) :
    ∃ d : nonZeroDivisors R, ∃ a : A,
      CoordinateRing.map W (algebraMap R K) a =
        x * algebraMap K B (algebraMap R K d.val) := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq x
  obtain ⟨c,P,hP⟩ := clearPolynomialDenominator (R := R) p
  obtain ⟨d,Q,hQ⟩ := clearPolynomialDenominator (R := R) q
  refine ⟨c*d,(P * C d.val) • (1 : A) + (Q * C c.val) • CoordinateRing.mk W Y,?_⟩
  change _ = (p • (1 : B) + q • CoordinateRing.mk Wₖ Y) *
    CoordinateRing.mk Wₖ (C (C (algebraMap R K (c.val*d.val))))
  rw [CoordinateRing.smul_basis_mul_C]
  simp only [map_add,CoordinateRing.map_smul,map_one,Polynomial.map_mul,Polynomial.map_C,
    CoordinateRing.map_mk,Polynomial.map_X]
  have hP' : P.map (algebraMap R K) * C (algebraMap R K d.val) =
      p * C (algebraMap R K (c.val*d.val)) := by
    rw [← hP,mul_assoc]
    simp only [map_mul,Polynomial.C_mul]
  have hQ' : Q.map (algebraMap R K) * C (algebraMap R K c.val) =
      q * C (algebraMap R K (c.val*d.val)) := by
    rw [← hQ,mul_assoc]
    simp only [map_mul,Polynomial.C_mul]
    exact congrArg (fun r => q * r) (mul_comm (C (algebraMap R K d.val)) _)
  rw [hP',hQ']

private def integralIntoGenericField : A →+* L :=
  (algebraMap B L).comp (CoordinateRing.map W (algebraMap R K))

set_option maxHeartbeats 65000 in
private theorem integralIntoGenericField_injective :
    Function.Injective (integralIntoGenericField (K := K) W) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  have ht : algebraMap B L (specializeCoordinate W (algebraMap R K) a) = 0 := ha
  have hb : specializeCoordinate W (algebraMap R K) a = 0 := by
    apply IsFractionRing.injective B L
    simpa only [map_zero] using ht
  obtain ⟨P,Q,rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  simp only [map_add,specializeCoordinate_smul,map_one] at hb
  change P.map (algebraMap R K) • (1 : B) + Q.map (algebraMap R K) •
    specializeCoordinate W (algebraMap R K) (AdjoinRoot.root W.polynomial) = 0 at hb
  rw [specializeCoordinate_Y] at hb
  obtain ⟨hP,hQ⟩ := CoordinateRing.smul_basis_eq_zero hb
  have hp0 : P = 0 := (Polynomial.map_eq_zero_iff (IsFractionRing.injective R K)).1 hP
  have hq0 : Q = 0 := (Polynomial.map_eq_zero_iff (IsFractionRing.injective R K)).1 hQ
  rw [hp0,hq0,zero_smul,zero_smul,add_zero]

/-- Extension of coefficients into the genuine generic function field. -/
def integralToGenericFunction : W.FunctionField →+* L :=
  IsFractionRing.lift (integralIntoGenericField_injective (K := K) W)

@[simp]
theorem integralToGenericFunction_of_coordinate (a : A) :
    integralToGenericFunction (K := K) W (algebraMap A W.FunctionField a) =
      algebraMap B L (CoordinateRing.map W (algebraMap R K) a) :=
  IsLocalization.lift_eq _ a

/-- Extending coefficients from the integral model to its fraction
field does not change the actual function field. -/
theorem integralToGenericFunction_surjective :
    Function.Surjective (integralToGenericFunction (K := K) W) := by
  have H (z : B) : ∃ x : W.FunctionField,
      integralToGenericFunction (K := K) W x = algebraMap B L z := by
    obtain ⟨d,a,ha⟩ := clearGenericCoordinateDenominator W z
    let b : A := algebraMap R A d.val
    refine ⟨algebraMap A W.FunctionField a / algebraMap A W.FunctionField b,?_⟩
    have hd : CoordinateRing.map W (algebraMap R K) b =
        algebraMap K B (algebraMap R K d.val) :=
      specializeCoordinate_scalar W (algebraMap R K) _
    rw [map_div₀,integralToGenericFunction_of_coordinate,integralToGenericFunction_of_coordinate,
      ha,hd,map_mul,mul_div_cancel_right₀]
    intro h0
    apply nonZeroDivisors.ne_zero d.prop
    apply IsFractionRing.injective R K
    apply (algebraMap K B).injective
    apply IsFractionRing.injective B L
    simpa only [map_zero] using h0
  intro x
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective B x
  obtain ⟨a₀,ha₀⟩ := H a
  obtain ⟨b₀,hb₀⟩ := H b
  exact ⟨a₀/b₀, (map_div₀ _ _ _).trans (by rw [ha₀,hb₀])⟩

def integralGenericFunctionEquiv : W.FunctionField ≃+* L :=
  RingEquiv.ofBijective (integralToGenericFunction (K := K) W)
    ⟨(integralToGenericFunction (K := K) W).injective,
      integralToGenericFunction_surjective W⟩

#print axioms integralToGenericFunction_surjective

end CasselsWeierstrassIntegralGenericFieldScratch
