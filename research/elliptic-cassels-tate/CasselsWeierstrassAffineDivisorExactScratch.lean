import CasselsWeierstrassClosedPointEquivScratch
import CasselsNativePrincipalClassExactScratch
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassAffineDivisorExactScratch

open WeierstrassCurve Affine IsDedekindDomain FractionalIdeal
open CasselsWeierstrassClosedPointEquivScratch CasselsNativeFractionalDivisorScratch
open CasselsNativePrincipalClassExactScratch CasselsWeierstrassAffineDedekindScratch
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [IsAlgClosed F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "Crd" => W.CoordinateRing
local notation "L" => W.FunctionField
local notation "Div" => HeightOneSpectrum Crd →₀ ℤ

local instance : IsDedekindDomain Crd := coordinateRing_isDedekindDomain W

private abbrev pointOfPrime (p : HeightOneSpectrum Crd) : W.Point :=
  ((affinePointPrimeEquiv W).symm p).val

/-- Sum of an actual affine divisor in the actual elliptic point
group. Affine divisors correspond to degree-zero divisors after adding
the opposite total multiplicity at the omitted origin. -/
def sumPoint : Div →+ W.Point :=
  (Finsupp.linearCombination ℤ (pointOfPrime W)).toAddMonoidHom

@[simp]
theorem sumPoint_single (p : HeightOneSpectrum Crd) (n : ℤ) :
    sumPoint W (Finsupp.single p n) = n • pointOfPrime W p := by
  exact Finsupp.linearCombination_single ℤ (v := pointOfPrime W) n p

private def idealAtPrime (p : HeightOneSpectrum Crd) : (FractionalIdeal Crd⁰ L)ˣ :=
  Units.mk0 (p.asIdeal : FractionalIdeal Crd⁰ L) (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot)

private theorem divisorAtPrime (p : HeightOneSpectrum Crd) :
    fractionalDivisorEquiv L (Additive.ofMul (idealAtPrime W p)) = Finsupp.single p 1 := by
  ext q
  rw [fractionalDivisorEquiv_apply]
  change FractionalIdeal.count L q (p.asIdeal : FractionalIdeal Crd⁰ L) = _
  rw [FractionalIdeal.count_maximal]
  by_cases h : q = p
  · simp [h]
  · simp [h,Ne.symm h]

private theorem class_pointOfPrime (p : HeightOneSpectrum Crd) :
    Point.toClass (pointOfPrime W p) =
      Additive.ofMul (ClassGroup.mk L (idealAtPrime W p)) := by
  let Q := (affinePointPrimeEquiv W).symm p
  have hQ : (affinePointPrime W Q).asIdeal = p.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal ((affinePointPrimeEquiv W).apply_symm_apply p)
  change Point.toClass Q.val = _
  obtain ⟨P,hP⟩ := Q
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    change Additive.ofMul (ClassGroup.mk L (CoordinateRing.XYIdeal' (W := W) h)) = _
    have hI : CoordinateRing.XYIdeal' (W := W) h = idealAtPrime W p := by
      apply Units.ext
      exact congrArg (fun I : Ideal Crd => (I : FractionalIdeal Crd⁰ L)) hQ
    rw [hI]

private theorem sumPoint_class :
    (Point.toClass (W := W)).comp (sumPoint W) = classOfDiv L := by
  apply Finsupp.addHom_ext
  intro p n
  have hn : Finsupp.single p n = n • (Finsupp.single p (1 : ℤ)) := by
    ext q
    by_cases h : q = p <;> simp [h]
  rw [hn]
  simp only [map_zsmul]
  congr 1
  change Point.toClass (sumPoint W (Finsupp.single p 1)) = _
  rw [sumPoint_single,one_zsmul,class_pointOfPrime]
  change _ = Additive.ofMul (ClassGroup.mk L
    (((fractionalDivisorEquiv L).symm (Finsupp.single p 1)).toMul))
  rw [← divisorAtPrime W p,(fractionalDivisorEquiv L).symm_apply_apply]
  rfl

/-- An actual affine divisor has zero elliptic sum exactly when it
is the affine restriction of the divisor of an actual rational
function. There is no assumed exactness or chosen abstract pairing. -/
theorem sumPoint_zero_iff_principal (D : Div) :
    sumPoint W D = 0 ↔ ∃ f : Lˣ, affinePrincipalDivisor L (Additive.ofMul f) = D := by
  rw [← Point.toClass_eq_zero,← AddMonoidHom.comp_apply,sumPoint_class]
  exact classOfDiv_zero_iff L D

theorem sumPoint_surjective : Function.Surjective (sumPoint W) := by
  intro P
  by_cases hP : P = 0
  · exact ⟨0,(map_zero _).trans hP.symm⟩
  · let Q : {R : W.Point // R ≠ 0} := ⟨P,hP⟩
    refine ⟨Finsupp.single ((affinePointPrimeEquiv W) Q) 1,?_⟩
    rw [sumPoint_single,one_zsmul]
    exact congrArg Subtype.val ((affinePointPrimeEquiv W).symm_apply_apply Q)

#print axioms sumPoint_zero_iff_principal
#print axioms sumPoint_surjective

end CasselsWeierstrassAffineDivisorExactScratch
