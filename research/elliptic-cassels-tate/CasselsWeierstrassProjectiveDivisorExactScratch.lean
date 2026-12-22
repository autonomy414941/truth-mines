import CasselsDegreeZeroOmitPointScratch
import CasselsWeierstrassAffineDivisorExactScratch
import CasselsWeierstrassConstantUnitsScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassProjectiveDivisorExactScratch

open WeierstrassCurve Affine IsDedekindDomain
open CasselsWeierstrassClosedPointEquivScratch CasselsWeierstrassAffineDedekindScratch
open CasselsNativeFractionalDivisorScratch CasselsDegreeZeroOmitPointScratch
open CasselsWeierstrassAffineDivisorExactScratch CasselsWeierstrassConstantUnitsScratch
open scoped Classical

variable {F : Type} [Field F] [IsAlgClosed F]
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "Crd" => W.CoordinateRing
local notation "L" => W.FunctionField
local notation "D₀" => AddMonoidHom.ker (degree W.Point)
local instance : IsDedekindDomain Crd := coordinateRing_isDedekindDomain W

/-- Restriction of the actual degree-zero divisors to the native
height-one spectrum of the complementary affine chart. -/
def projectiveToAffine : D₀ ≃+ (HeightOneSpectrum Crd →₀ ℤ) :=
  (degreeZeroOmitPointEquiv (0 : W.Point)).trans
    (Finsupp.domCongr (affinePointPrimeEquiv W))

/-- The unique degree-zero extension of the affine principal
divisor of a rational function on the Weierstrass curve. -/
def projectivePrincipal : Additive Lˣ →+ D₀ :=
  (projectiveToAffine W).symm.toAddMonoidHom.comp (affinePrincipalDivisor (R := Crd) L)

def projectiveSum : D₀ →+ W.Point :=
  (sumPoint W).comp (projectiveToAffine W).toAddMonoidHom

theorem projectiveSum_surjective : Function.Surjective (projectiveSum W) :=
  (sumPoint_surjective W).comp (projectiveToAffine W).surjective

/-- The middle exactness of the genuine degree-zero divisor sequence:
degree-zero divisors of zero elliptic sum are exactly the principal
divisors produced by actual rational functions. -/
theorem projectiveSum_zero_iff_principal (D : D₀) :
    projectiveSum W D = 0 ↔ ∃ f : Lˣ, projectivePrincipal W (Additive.ofMul f) = D := by
  let e := projectiveToAffine W
  change sumPoint W (e D) = 0 ↔ _
  rw [sumPoint_zero_iff_principal]
  apply exists_congr
  intro f
  change affinePrincipalDivisor (R := Crd) L (Additive.ofMul f) = e D ↔
    e.symm (affinePrincipalDivisor (R := Crd) L (Additive.ofMul f)) = D
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [h,e.symm_apply_apply]
  · rw [← h,e.apply_symm_apply]

theorem projectivePrincipal_zero_iff_constants (f : Lˣ) :
    projectivePrincipal W (Additive.ofMul f) = 0 ↔
      ∃ a : Fˣ, Units.map (algebraMap F L) a = f := by
  let e := projectiveToAffine W
  change e.symm (affinePrincipalDivisor (R := Crd) L (Additive.ofMul f)) = 0 ↔ _
  rw [← map_zero e.symm,e.symm.injective.eq_iff]
  exact affinePrincipalDivisor_zero_iff_constants W f

#print axioms projectiveSum_zero_iff_principal
#print axioms projectivePrincipal_zero_iff_constants

end CasselsWeierstrassProjectiveDivisorExactScratch
