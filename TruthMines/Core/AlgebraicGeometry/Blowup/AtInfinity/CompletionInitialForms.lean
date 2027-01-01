/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.TimeChart
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.PolynomialNormal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalCoordinateExtension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalInitialNaturality

/-! # Initial forms in the polynomial conormal completion

An original linear initial form remains the same initial form in the
degree-one coefficient space. The new variable is the independent
linear initial form of time. -/

@[expose] public noncomputable section
open Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "J0" => I.map (C : R →+* R[X])
local notation "t0" => algebraMap R[X] (normalRing J0) X

theorem scalarQuotCongr_mk {D E : Type u} [CommRing D] [CommRing E] (e : D ≃+* E)
    (a : D) (b : E) (h : e a = b) (v : D) :
    scalarQuotCongr e a b h (scalarRed a v) = scalarRed b (e v) := rfl

theorem modFirstVariable_constant (A : Type u) [CommRing A] (r : A) :
    modFirstVariable A (scalarRed (X : A[X]) (C r)) = r := by
  unfold modFirstVariable
  rw [RingEquiv.trans_apply,scalarQuotCongr_mk]
  change Polynomial.quotientSpanXSubCAlgEquiv (0:A)
    (Ideal.Quotient.mk _ (C r)) = r
  rw [Polynomial.quotientSpanXSubCAlgEquiv_mk,Polynomial.eval_C]

theorem normalTimeZero_inverse (v : normalRing I) :
    (normalTimeZero I).symm v =
      scalarRed t0 (polynomialNormalEquiv I (C v)) := by
  apply (normalTimeZero I).symm_apply_eq.mpr
  change v = modFirstVariable (normalRing I) (scalarRed X
    ((polynomialNormalEquiv I).symm (polynomialNormalEquiv I (C v))))
  rw [RingEquiv.symm_apply_apply,modFirstVariable_constant]

theorem conormalCompletionEquiv_C (v : normalRing I) :
    conormalCompletionEquiv I (C v) = normalIncl J0 X (polynomialNormalEquiv I (C v)) := by
  change normalStepPoly J0 X ((C v).map (normalTimeZero I).symm.toRingHom) = _
  rw [map_C,normalStepPoly_C]
  change normalStepCoeff J0 X ((normalTimeZero I).symm v) = _
  rw [normalTimeZero_inverse,normalStepCoeff_mk]

theorem polynomialNormalEquiv_constant_initial (a : I) :
    polynomialNormalEquiv I (C (normalLinearInitial I a)) =
      normalLinearInitial J0 ⟨C a.val,Ideal.mem_map_of_mem _ a.property⟩ := by
  let K := I.map (algebraMap R (reesAlgebra I))
  let L := (I.map (C : R →+* R[X])).map (algebraMap R[X] (reesAlgebra J0))
  let x : reesAlgebra I := reesMonomial I 1 a.val (by simp)
  let y : reesAlgebra J0 := reesMonomial J0 1 (C a.val)
    (by simpa using (Ideal.mem_map_of_mem (C : R →+* R[X]) a.property))
  have hx : polynomialReesEquiv I (C x) = y := by
    apply Subtype.ext
    change Bivariate.swap ((C x).map (reesAlgebra I).val.toRingHom) = monomial 1 (C a.val)
    rw [map_C,Bivariate.swap_C]
    exact Polynomial.map_monomial ..
  have h := K.polynomialQuotientEquivQuotientPolynomial_map_mk (C x)
  rw [map_C] at h
  let e := Ideal.quotientEquiv (K.map C) L (polynomialReesEquiv I) (reesPolyIdeal I)
  change e (K.polynomialQuotientEquivQuotientPolynomial (C (Ideal.Quotient.mk K x))) =
    Ideal.Quotient.mk L y
  exact (congrArg e h).trans (congrArg (Ideal.Quotient.mk L) hx)

theorem completion_constant_initial (a : I) :
    conormalCompletionEquiv I (C (normalLinearInitial I a)) =
      normalLinearInitial (center I) (spatialGenerator I a) := by
  rw [conormalCompletionEquiv_C,polynomialNormalEquiv_constant_initial]
  exact normalIncl_initial ..

theorem completion_time_initial :
    conormalCompletionEquiv I X = normalLinearInitial (center I) (timeGenerator I) :=
  (conormalCompletionEquiv_X I).trans (specialize_extendedDirection ..)

theorem polynomialNormalEquiv_base (r : R) :
    polynomialNormalEquiv I (C (algebraMap R (normalRing I) r)) =
      algebraMap R[X] (normalRing J0) (C r) := by
  let K := I.map (algebraMap R (reesAlgebra I))
  let L := (I.map (C : R →+* R[X])).map (algebraMap R[X] (reesAlgebra J0))
  let x := algebraMap R (reesAlgebra I) r
  have h := K.polynomialQuotientEquivQuotientPolynomial_map_mk (C x)
  rw [map_C] at h
  let e := Ideal.quotientEquiv (K.map C) L (polynomialReesEquiv I) (reesPolyIdeal I)
  change e (K.polynomialQuotientEquivQuotientPolynomial (C (Ideal.Quotient.mk K x))) =
    Ideal.Quotient.mk L _
  exact (congrArg e h).trans (congrArg (Ideal.Quotient.mk L) (polynomialReesEquiv_base I r))

theorem completion_base (r : R) :
    conormalCompletionEquiv I (C (algebraMap R (normalRing I) r)) =
      algebraMap R[X] (normalRing (center I)) (C r) := by
  rw [conormalCompletionEquiv_C,polynomialNormalEquiv_base,← specialize_constant,
    normalIncl_specialize,AlgHom.commutes,specialize_constant]
  rfl

theorem time_scalar_eval (q : R[X]) :
    algebraMap R[X] (normalRing (center I)) q =
    algebraMap R[X] (normalRing (center I)) (C (q.eval 0)) := by
  have he : Ideal.Quotient.mk (center I) q = Ideal.Quotient.mk (center I) (C (q.eval 0)) :=
    (closedTimeQuotient I).injective (by simp only [closedTimeQuotient_mk,eval_C])
  exact congrArg (normalOverCenter (center I)) he

/-- Every degree-one initial form is the image of an old initial form plus a centre scalar times time. -/
theorem completion_linear_decompose (b : center I) :
    ∃ (a : I) (r : R), normalLinearInitial (center I) b = conormalCompletionEquiv I
      (C (normalLinearInitial I a) + C (algebraMap R (normalRing I) r) * X) := by
  have hbase (v : R[X]) (h : v ∈ center I) : v.eval 0 ∈ I := by
    rwa [center_eq_comap_eval_zero] at h
  let a : I := ⟨b.val.eval 0,hbase _ b.property⟩
  obtain ⟨q,hq⟩ : X ∣ b.val - C (b.val.eval 0) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    simp
  have eq : b = spatialGenerator I a + q • timeGenerator I := by
    apply Subtype.ext
    change b.val = C (b.val.eval 0) + q * X
    rw [mul_comm q,← hq]; abel
  refine ⟨a,q.eval 0,?_⟩
  rw [eq,map_add,map_smul]
  rw [(conormalCompletionEquiv I).map_add,(conormalCompletionEquiv I).map_mul,
    completion_constant_initial,completion_base,completion_time_initial]
  exact congrArg (normalLinearInitial (center I) (spatialGenerator I a) + ·)
    ((Algebra.smul_def q _).trans (congrArg (· * normalLinearInitial (center I) (timeGenerator I)) (time_scalar_eval I q)))

theorem completion_linear_realize (a : I) (r : R) :
    conormalCompletionEquiv I
      (C (normalLinearInitial I a) + C (algebraMap R (normalRing I) r) * X) =
      normalLinearInitial (center I) (spatialGenerator I a + (C r) • timeGenerator I) := by
  rw [(conormalCompletionEquiv I).map_add,(conormalCompletionEquiv I).map_mul,
    completion_constant_initial,completion_base,completion_time_initial,map_add,map_smul]
  exact congrArg (normalLinearInitial (center I) (spatialGenerator I a) + ·)
    (Algebra.smul_def (C r) _).symm

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
