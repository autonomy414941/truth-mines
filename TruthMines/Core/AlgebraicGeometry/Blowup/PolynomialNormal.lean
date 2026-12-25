/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Affine
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NormalRegularStep
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Polynomial.Quotient

/-! # The normal algebra of a centre on the affine time-axis

Polynomial extension is performed on the actual ordinary Rees algebra, by
interchanging the time variable with the Rees variable; quotienting gives
base change of the graded normal algebra with its distinguished variable.
This is the coefficient comparison required for the projective completion
of the actual normal cone. -/

@[expose] public noncomputable section
open Polynomial
open scoped Polynomial nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
open TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

theorem coeff_coeff_swap (p : (R[X])[X]) (m n : ℕ) :
    ((Bivariate.swap p).coeff m).coeff n = (p.coeff n).coeff m := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial i f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,coeff_add,ha,hb]
    | monomial j r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases a : i = n <;> by_cases b : j = m <;>
        simp [coeff_monomial,a,b]

def transpose : (reesAlgebra I)[X] →+* (R[X])[X] :=
  Bivariate.swap.toRingEquiv.toRingHom.comp (Polynomial.mapRingHom (reesAlgebra I).val.toRingHom)

theorem transpose_mem (P : (reesAlgebra I)[X]) :
    transpose I P ∈ reesAlgebra (I.map Polynomial.C) := by
  intro n
  rw [← Ideal.map_pow,Ideal.mem_map_C_iff]
  intro j
  change ((Bivariate.swap (P.map (reesAlgebra I).val.toRingHom)).coeff n).coeff j ∈ I^n
  rw [coeff_coeff_swap,coeff_map]
  exact (P.coeff j).property n

def reesPolyMap : (reesAlgebra I)[X] →+* reesAlgebra (I.map Polynomial.C) :=
  (transpose I).codRestrict _ (transpose_mem I)

theorem reesPolyMap_bijective : Function.Bijective (reesPolyMap I) := by
  constructor
  · intro p q h
    apply Polynomial.map_injective _ (show Function.Injective (reesAlgebra I).val.toRingHom from
      Subtype.val_injective)
    exact Bivariate.swap.injective (congrArg Subtype.val h)
  · intro q
    let v := (reesAlgebra I).val.toRingHom
    have hs : Bivariate.swap q.val ∈ Polynomial.lifts v := by
      apply (Polynomial.lifts_iff_coeff_lifts _).mpr
      intro j
      refine ⟨⟨_,?_⟩,rfl⟩
      intro n
      change ((Bivariate.swap q.val).coeff j).coeff n ∈ I^n
      rw [coeff_coeff_swap]
      have h := q.property n
      rw [← Ideal.map_pow,Ideal.mem_map_C_iff] at h
      exact h j
    obtain ⟨p,hp⟩ := (Polynomial.mem_lifts _).mp hs
    refine ⟨p,Subtype.ext ?_⟩
    change Bivariate.swap (p.map v) = q.val
    rw [hp,Bivariate.swap_swap_apply]

/-- Polynomial extension commutes with the native Rees algebra, and the
two polynomial variables stay distinguishable even in nonreduced rings. -/
def polynomialReesEquiv : (reesAlgebra I)[X] ≃+* reesAlgebra (I.map Polynomial.C) :=
  RingEquiv.ofBijective (reesPolyMap I) (reesPolyMap_bijective I)

@[simp] theorem polynomialReesEquiv_base (r : R) :
    polynomialReesEquiv I (C (algebraMap R (reesAlgebra I) r)) =
      algebraMap R[X] (reesAlgebra (I.map C)) (C r) := by
  apply Subtype.ext
  change Bivariate.swap ((C (algebraMap R (reesAlgebra I) r)).map _) = C (C r)
  rw [map_C]
  exact Bivariate.swap_C_C r

@[simp] theorem polynomialReesEquiv_X :
    polynomialReesEquiv I X = algebraMap R[X] (reesAlgebra (I.map C)) X := by
  apply Subtype.ext
  change Bivariate.swap ((X : (reesAlgebra I)[X]).map (reesAlgebra I).val.toRingHom) = C X
  rw [map_X,Bivariate.swap_Y]

theorem reesPolyIdeal :
    (I.map Polynomial.C).map (algebraMap R[X] (reesAlgebra (I.map C))) =
      ((I.map (algebraMap R (reesAlgebra I))).map C).map (polynomialReesEquiv I).toRingHom := by
  simp only [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro r
  exact (polynomialReesEquiv_base I r).symm

/-- The associated graded ring of an extended ideal is the polynomial
extension of the associated graded ring, matching both coefficient and time. -/
def polynomialNormalEquiv : (normalRing I)[X] ≃+* normalRing (I.map Polynomial.C) :=
  (I.map (algebraMap R (reesAlgebra I))).polynomialQuotientEquivQuotientPolynomial.trans
    (Ideal.quotientEquiv _ _ (polynomialReesEquiv I) (reesPolyIdeal I))

private theorem quotientPolynomial_X {A : Type u} [CommRing A] (K : Ideal A) :
    K.polynomialQuotientEquivQuotientPolynomial X = Ideal.Quotient.mk (K.map C) X := by
  simpa only [map_X] using K.polynomialQuotientEquivQuotientPolynomial_map_mk (X : A[X])

@[simp] theorem polynomialNormalEquiv_X :
    polynomialNormalEquiv I X = algebraMap R[X] (normalRing (I.map C)) X := by
  let K := I.map (algebraMap R (reesAlgebra I))
  let L := (I.map C).map (algebraMap R[X] (reesAlgebra (I.map C)))
  let e := Ideal.quotientEquiv (K.map C) L (polynomialReesEquiv I) (reesPolyIdeal I)
  change e (K.polynomialQuotientEquivQuotientPolynomial X) = Ideal.Quotient.mk L _
  exact (congrArg e (quotientPolynomial_X K)).trans (congrArg (Ideal.Quotient.mk L) (polynomialReesEquiv_X I))

local notation "J0" => I.map (C : R →+* R[X])
local notation "t0" => algebraMap R[X] (normalRing J0) X
local notation "Jt" => J0 ⊔ Ideal.span (singleton (X : R[X]) : Set R[X])

theorem timeScalar_regular : IsRegular t0 := by
  let e := polynomialNormalEquiv I
  have he : e.symm t0 = X := e.symm_apply_eq.mpr (polynomialNormalEquiv_X I).symm
  apply (Commute.isRegular_iff (fun b : normalRing J0 ↦ mul_comm t0 b)).mpr
  intro u v h
  apply e.symm.injective
  apply Polynomial.isRegular_X.left
  have c := congrArg e.symm h
  simpa only [map_mul,he] using c

def scalarQuotCongr {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (a : A) (b : B) (h : e a = b) : scalarQuot a ≃+* scalarQuot b :=
  Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span,Set.image_singleton]; change _ = Ideal.span {e a}; rw [h])

def modFirstVariable (A : Type u) [CommRing A] : scalarQuot (X : A[X]) ≃+* A := by
  exact (scalarQuotCongr (RingEquiv.refl A[X]) X (X - C (0:A)) (by simp)).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (0:A)).toRingEquiv

def normalTimeZero : scalarQuot t0 ≃+* normalRing I :=
  (scalarQuotCongr (polynomialNormalEquiv I).symm t0 X
    ((polynomialNormalEquiv I).symm_apply_eq.mpr (polynomialNormalEquiv_X I).symm)).trans
    (modFirstVariable (normalRing I))

/-- The conormal algebra along the time-zero centre is the polynomial
extension of the original normal algebra in the degree-one initial form
of the time coordinate. The base ring and the ideal are arbitrary. -/
def conormalCompletionEquiv : (normalRing I)[X] ≃+* normalRing Jt :=
  (Polynomial.mapEquiv (normalTimeZero I).symm).trans
    (normalStepEquiv J0 X (timeScalar_regular I))

theorem conormalCompletionEquiv_X :
    conormalCompletionEquiv I X = specialize Jt (newDirection J0 X) := by
  change normalStepPoly J0 X (X.map _) = _
  rw [map_X,normalStepPoly_X]

end TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
