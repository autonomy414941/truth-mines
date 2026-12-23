import CasselsWeierstrassGoodReductionRingScratch
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AtPrime.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassVerticalDvrScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGoodReductionRingScratch
open scoped Polynomial.Bivariate Classical

variable {R k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field k]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)

abbrev verticalPrime : Ideal W.CoordinateRing := RingHom.ker (specializeCoordinate W φ)

instance : (verticalPrime W φ).IsPrime := RingHom.ker_isPrime (specializeCoordinate W φ)

/-- The local ring at the generic point of the actual special
Weierstrass fibre. -/
abbrev verticalRing := Localization.AtPrime (verticalPrime W φ)

abbrev verticalScalar (r : R) : verticalRing W φ :=
  algebraMap W.CoordinateRing (verticalRing W φ) (algebraMap R W.CoordinateRing r)

private theorem integralScalar_injective :
    Function.Injective (algebraMap R W.CoordinateRing) := by
  rw [IsScalarTower.algebraMap_eq R R[X] W.CoordinateRing]
  change Function.Injective ((AdjoinRoot.of W.polynomial).comp (Polynomial.C : R →+* R[X]))
  have hm : W.polynomial.Monic := Affine.monic_polynomial
  have hd : 0 < W.polynomial.degree := by
    rw [degree_eq_natDegree hm.ne_zero,Affine.natDegree_polynomial]
    decide
  exact (AdjoinRoot.of.injective_of_monic_of_degree_pos hm hd).comp Polynomial.C_injective

theorem verticalScalar_injective : Function.Injective (verticalScalar W φ) :=
  (IsLocalization.injective _ (verticalPrime W φ).primeCompl_le_nonZeroDivisors).comp
    (integralScalar_injective W)

theorem vertical_maximalIdeal (π : R) (hφ : RingHom.ker φ = Ideal.span {π}) :
    IsLocalRing.maximalIdeal (verticalRing W φ) = Ideal.span {verticalScalar W φ π} := by
  let T := verticalRing W φ
  let i := algebraMap W.CoordinateRing T
  calc
    _ = (verticalPrime W φ).map i :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal (verticalPrime W φ) T).symm
    _ = (Ideal.span {algebraMap R W.CoordinateRing π}).map i :=
      congrArg (Ideal.map i) (specializeCoordinate_ker W φ hφ)
    _ = _ := by rw [Ideal.map_span,Set.image_singleton]

/-- The vertical local ring of the integral affine model is a genuine
DVR with the same uniformizer. This singles out the valuation of the
generic point, without choosing any point on the fibre. -/
theorem vertical_isDVR (π : R) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π}) :
    IsDiscreteValuationRing (verticalRing W φ) := by
  let T := verticalRing W φ
  have hm := vertical_maximalIdeal W φ π hφ
  have hne : verticalScalar W φ π ≠ 0 := by
    simpa only [verticalScalar,map_zero] using (verticalScalar_injective W φ).ne hπ
  have hnf : ¬ IsField T := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq,hm,Ideal.span_singleton_eq_bot]
    exact hne
  apply ((IsDiscreteValuationRing.TFAE T hnf).out 5 1).1
  exact ⟨⟨verticalScalar W φ π,hm⟩⟩

/-- The distinguished underlying scalar is irreducible in the actual
vertical DVR, so normalization agrees with the coefficient ring. -/
theorem vertical_uniformizer (π : R) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π}) :
    Irreducible (verticalScalar W φ π) := by
  have hne : verticalScalar W φ π ≠ 0 := by
    simpa only [verticalScalar,map_zero] using (verticalScalar_injective W φ).ne hπ
  exact IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    hne (vertical_maximalIdeal W φ π hφ)

#print axioms vertical_isDVR
#print axioms vertical_uniformizer

end CasselsWeierstrassVerticalDvrScratch
