import CasselsWeierstrassFunctionFieldMapScratch
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassProductFieldScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassFunctionFieldMapScratch CasselsWeierstrassGenericPointScratch

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "C" => Affine.CoordinateRing W
local notation "L" => Affine.FunctionField W
local notation "M" => Affine.FunctionField (W.baseChange (Affine.FunctionField W))

local instance baseProductAlg : Algebra F M :=
  ((algebraMap L M).comp (algebraMap F L)).toAlgebra
local instance (priority := 2000) functionBaseSMul : SMul F L :=
  (inferInstance : Algebra F L).toSMul
local instance (priority := 2000) firstBaseSMul : SMul F M :=
  (baseProductAlg W).toSMul
local instance (priority := 2000) secondBaseSMul : SMul L M :=
  (inferInstance : Algebra L M).toSMul

local instance baseProductTower : IsScalarTower F L M :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := L) (A := M) (fun _ => rfl)

/-- The first factor changes the underlying coefficient field.
The second factor is the coefficient subfield. -/
def firstFactor : L →ₐ[F] M where
  toRingHom := functionFieldMap W (Algebra.ofId F L)
  commutes' a := functionFieldMap_coefficient W (Algebra.ofId F L) a

def secondFactor : L →ₐ[F] M where
  toRingHom := algebraMap L M
  commutes' _ := rfl

theorem firstFactor_X :
    firstFactor W (genericX W) = genericX (W.baseChange L) :=
  functionFieldMap_X W (Algebra.ofId F L)

theorem firstFactor_Y :
    firstFactor W (genericY W) = genericY (W.baseChange L) :=
  functionFieldMap_Y W (Algebra.ofId F L)

theorem secondFactor_X :
    secondFactor W (genericX W) = algebraMap L M (genericX W) := rfl

theorem secondFactor_Y :
    secondFactor W (genericY W) = algebraMap L M (genericY W) := rfl

/-- The two tautological abscissas on the actual iterated
function field of the elliptic product are algebraically independent. -/
theorem product_generic_abscissas_independent :
    AlgebraicIndependent F (Sum.elim (fun _ : Unit => firstFactor W (genericX W))
      (fun _ : Unit => secondFactor W (genericX W))) := by
  have h₀ : AlgebraicIndependent F (fun _ : Unit => genericX W) :=
    algebraicIndependent_unique_type_iff.2 (genericX_transcendental W)
  have h₁ : AlgebraicIndependent L (fun _ : Unit => genericX (W.baseChange L)) :=
    algebraicIndependent_unique_type_iff.2 (genericX_transcendental (W.baseChange L))
  have hh := h₀.sumElim_comp h₁
  have he : Sum.elim (fun _ : Unit => firstFactor W (genericX W))
      (fun _ : Unit => secondFactor W (genericX W)) =
      Sum.elim (fun _ : Unit => genericX (W.baseChange L))
        (algebraMap L M ∘ (fun _ : Unit => genericX W)) := by
    funext j
    cases j with
    | inl j => exact firstFactor_X W
    | inr j => exact secondFactor_X W
  exact he.symm ▸ hh

theorem secondAbscissa_transcendental_over_firstX :
    Transcendental (Algebra.adjoin F {firstFactor W (genericX W)})
      (secondFactor W (genericX W)) := by
  have h := (product_generic_abscissas_independent W).transcendental_adjoin
      (s := {Sum.inl ()}) (i := Sum.inr ()) (by simp)
  let d := Sum.elim (fun _ : Unit => firstFactor W (genericX W))
    (fun _ : Unit => secondFactor W (genericX W))
  change Transcendental (Algebra.adjoin F (d '' {Sum.inl ()})) (d (Sum.inr ())) at h
  rw [Set.image_singleton] at h
  exact h

def polynomialAlgebra : Algebra F[X] L :=
  ((algebraMap C L).comp (algebraMap F[X] C)).toAlgebra

theorem polynomial_algebraMap_eq_aeval :
    letI := polynomialAlgebra W
    algebraMap F[X] L = (aeval (genericX W) : F[X] →ₐ[F] L).toRingHom := by
  letI := polynomialAlgebra W
  apply Polynomial.ringHom_ext
  · intro a
    change algebraMap C L (algebraMap F[X] C (Polynomial.C a)) =
      aeval (genericX W) (Polynomial.C a)
    rw [aeval_C, IsScalarTower.algebraMap_apply F C L]
    rfl
  · exact (aeval_X _).symm

theorem functionField_algebraic_over_polynomial :
    letI := polynomialAlgebra W
    Algebra.IsAlgebraic F[X] L := by
  letI := polynomialAlgebra W
  letI : Module.Finite F[X] C := Module.Finite.of_basis (CoordinateRing.basis W)
  have hc (c : C) : IsAlgebraic F[X] (algebraMap C L c) := by
    have hi : IsIntegral F[X] c := Algebra.IsIntegral.isIntegral c
    let p := minpoly F[X] c
    have hp : p.eval₂ (algebraMap F[X] C) c = 0 := minpoly.aeval F[X] c
    refine ⟨p,minpoly.ne_zero hi,?_⟩
    have h := congrArg (algebraMap C L) hp
    rw [Polynomial.hom_eval₂,map_zero] at h
    exact h
  constructor
  intro z
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective C z
  rw [div_eq_mul_inv]
  exact (hc x).mul (hc y).inv

#print axioms product_generic_abscissas_independent
#print axioms functionField_algebraic_over_polynomial

end CasselsWeierstrassProductFieldScratch
