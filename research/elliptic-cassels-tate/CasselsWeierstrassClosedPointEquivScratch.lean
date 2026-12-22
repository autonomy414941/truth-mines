import CasselsWeierstrassAffineDedekindScratch
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassClosedPointEquivScratch

open WeierstrassCurve Affine Polynomial IsDedekindDomain
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassClosedPointScratch
open scoped Polynomial.Bivariate Classical

variable {F : Type} [Field F] [IsAlgClosed F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "Crd" => W.CoordinateRing
local notation "Aff" => {P : W.Point // P ≠ 0}

private def nativeEvaluation {x y : F} (h : W.Nonsingular x y) : Crd →ₐ[F] F :=
  coordinateEvaluation W x y (show (W.baseChange F).Equation x y from h.1)

private theorem evaluation_mk {x y : F} (h : W.Nonsingular x y) (p : F[X][Y]) :
    nativeEvaluation W h (CoordinateRing.mk W p) =
      p.eval₂ (Polynomial.aeval x : F[X] →ₐ[F] F).toRingHom y := rfl

private theorem evaluation_X {x y : F} (h : W.Nonsingular x y) (a : F) :
    nativeEvaluation W h (CoordinateRing.XClass W a) = x-a := by
  rw [CoordinateRing.XClass,evaluation_mk]
  simp

private theorem evaluation_Y {x y : F} (h : W.Nonsingular x y) (b : F) :
    nativeEvaluation W h (CoordinateRing.YClass W (C b)) = y-b := by
  rw [CoordinateRing.YClass,evaluation_mk]
  simp

private theorem XYIdeal_le_evalKer {x y : F} (h : W.Nonsingular x y) :
    CoordinateRing.XYIdeal W x (C y) ≤ RingHom.ker (nativeEvaluation W h).toRingHom := by
  apply Ideal.span_le.mpr
  intro z hz
  change z ∈ ({CoordinateRing.XClass W x,CoordinateRing.YClass W (C y)} : Set Crd) at hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · change nativeEvaluation W h (CoordinateRing.XClass W x) = 0
    rw [evaluation_X,sub_self]
  · obtain rfl := Set.mem_singleton_iff.mp hz
    change nativeEvaluation W h (CoordinateRing.YClass W (C y)) = 0
    rw [evaluation_Y,sub_self]

private theorem XYIdeal_maximal {x y : F} (h : W.Nonsingular x y) :
    (CoordinateRing.XYIdeal W x (C y)).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ <|
    (CoordinateRing.quotientXYIdealEquiv (show W.polynomial.evalEval x y = 0 from h.1)).toRingEquiv.isField
      (Field.toIsField F)

/-- The actual coordinate evaluation has exactly the ideal of the
affine point as kernel. -/
theorem affineEvaluation_ker {x y : F} (h : W.Nonsingular x y) :
    RingHom.ker (coordinateEvaluation W x y (show (W.baseChange F).Equation x y from h.1)).toRingHom =
      CoordinateRing.XYIdeal W x (C y) := by
  symm
  apply (XYIdeal_maximal W h).eq_of_le _ (XYIdeal_le_evalKer W h)
  intro he
  have hh : (1 : Crd) ∈ RingHom.ker (nativeEvaluation W h).toRingHom := by rw [he]; trivial
  change nativeEvaluation W h 1 = 0 at hh
  rw [map_one] at hh
  exact one_ne_zero hh

private theorem XYIdeal_ne_bot (x y : F) : CoordinateRing.XYIdeal W x (C y) ≠ ⊥ := by
  intro he
  apply CoordinateRing.XClass_ne_zero x
  have hh : CoordinateRing.XClass W x ∈ CoordinateRing.XYIdeal W x (C y) :=
    Ideal.subset_span (Set.mem_insert _ _)
  rwa [he,Ideal.mem_bot] at hh

/-- The height-one spectrum of the actual affine ring is exactly the
non-origin geometric Weierstrass points. This is an equivalence of
native types, not a special set of selected places. -/
def affinePointPrime (P : Aff) : HeightOneSpectrum Crd := by
  obtain ⟨Q,hQ⟩ := P
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y h =>
    exact ⟨CoordinateRing.XYIdeal W x (C y),(XYIdeal_maximal W h).isPrime,XYIdeal_ne_bot W x y⟩

@[simp]
theorem affinePointPrime_some {x y : F} (h : W.Nonsingular x y) :
    (affinePointPrime W ⟨Point.some x y h,Point.some_ne_zero h⟩).asIdeal =
      CoordinateRing.XYIdeal W x (C y) := rfl

private theorem affinePointPrime_injective : Function.Injective (affinePointPrime W) := by
  rintro ⟨P,hP⟩ ⟨Q,hQ⟩ he
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hx =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some u v hu =>
      have hJ : CoordinateRing.XYIdeal W x (C y) = CoordinateRing.XYIdeal W u (C v) :=
        congrArg HeightOneSpectrum.asIdeal he
      have h₁ : CoordinateRing.XClass W u ∈ CoordinateRing.XYIdeal W x (C y) := by
        rw [hJ]
        exact Ideal.subset_span (Set.mem_insert _ _)
      have h₂ : CoordinateRing.YClass W (C v) ∈ CoordinateRing.XYIdeal W x (C y) := by
        rw [hJ]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hu₁ : nativeEvaluation W hx (CoordinateRing.XClass W u) = 0 :=
        XYIdeal_le_evalKer W hx h₁
      have hu₂ : nativeEvaluation W hx (CoordinateRing.YClass W (C v)) = 0 :=
        XYIdeal_le_evalKer W hx h₂
      rw [evaluation_X,sub_eq_zero] at hu₁
      rw [evaluation_Y,sub_eq_zero] at hu₂
      subst u
      subst v
      rfl

private theorem affinePointPrime_surjective : Function.Surjective (affinePointPrime W) := by
  letI := CasselsWeierstrassAffineDedekindScratch.coordinateRing_isDedekindDomain W
  intro p
  letI : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨x,y,h,he⟩ := maximal_eq_XYIdeal W p.asIdeal
  refine ⟨⟨Point.some x y h,Point.some_ne_zero h⟩,?_⟩
  apply HeightOneSpectrum.ext
  exact he.symm

def affinePointPrimeEquiv : Aff ≃ HeightOneSpectrum Crd :=
  Equiv.ofBijective (affinePointPrime W)
    ⟨affinePointPrime_injective W,affinePointPrime_surjective W⟩

#print axioms affinePointPrimeEquiv

end CasselsWeierstrassClosedPointEquivScratch
