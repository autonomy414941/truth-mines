/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeMaps
public import Mathlib.RingTheory.Polynomial.Quotient

/-! # The normal cone of a regular principal ideal -/

open Polynomial
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
universe u
variable {R : Type u} [CommRing R] (a : R)
local notation "I" => (Ideal.span (singleton a : Set R))

private theorem scaleCoeff (p : R[X]) (n : ℕ) :
    ((Polynomial.aeval (Polynomial.C a * Polynomial.X)) p).coeff n = a^n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.coeff_add,hp,hq,mul_add]
  | monomial j b =>
    rw [Polynomial.aeval_monomial,mul_pow,← Polynomial.C_pow,Polynomial.algebraMap_eq,← mul_assoc,
      ← Polynomial.C_mul,Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : j = n
    · subst j; simp [mul_comm]
    · simp [Polynomial.coeff_monomial,h]

def principalReesPresentation : R[X] →ₐ[R] reesAlgebra I :=
  (Polynomial.aeval (Polynomial.C a * Polynomial.X)).codRestrict (reesAlgebra I) fun p n ↦ by
    rw [scaleCoeff,Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

@[simp] theorem principalReesPresentation_coeff (p : R[X]) (n : ℕ) :
    (principalReesPresentation a p).val.coeff n = a^n * p.coeff n := scaleCoeff a p n

theorem principalReesPresentation_surjective : Function.Surjective (principalReesPresentation a) := by
  classical
  intro z
  have h (n : ℕ) : a^n ∣ z.val.coeff n := by
    have hz := z.property n
    rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hz
  choose c hc using h
  let p := ∑ n ∈ z.val.support, Polynomial.monomial n (c n)
  refine ⟨p,Subtype.ext (Polynomial.ext fun n ↦ ?_)⟩
  rw [principalReesPresentation_coeff]
  by_cases hn : n ∈ z.val.support
  · have eq : p.coeff n = c n := by
      simp only [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
      simp [hn]
    rw [eq,← hc]
  · have eq : p.coeff n = 0 := by
      simp only [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
      simp [hn]
    simp [eq,Polynomial.notMem_support_iff.mp hn]

def regularPrincipalReesEquiv (ha : IsRegular a) : R[X] ≃ₐ[R] reesAlgebra I :=
  AlgEquiv.ofBijective (principalReesPresentation a) ⟨fun p q eq ↦
    Polynomial.ext fun n ↦ (ha.pow n).left (by
      simpa only [principalReesPresentation_coeff] using
        congrArg (fun z : reesAlgebra I ↦ z.val.coeff n) eq),principalReesPresentation_surjective a⟩

/-- The normal cone of a principal regular immersion is the affine line over its centre.
This includes arbitrary nonreduced coefficient rings for which the equation is regular. -/
def regularPrincipalConeEquiv (ha : IsRegular a) : (R ⧸ I)[X] ≃+* normalRing I :=
  (Ideal.polynomialQuotientEquivQuotientPolynomial I).trans
    (Ideal.quotientEquiv ((I).map (Polynomial.C (R := R))) _ (regularPrincipalReesEquiv a ha).toRingEquiv (by
      rw [Ideal.map_map]
      apply congrArg (fun m : R →+* reesAlgebra I ↦ (I).map m)
      exact RingHom.ext (fun b ↦ ((regularPrincipalReesEquiv a ha).commutes b).symm)))

theorem regularPrincipalConeEquiv_map (ha : IsRegular a) (p : R[X]) :
    regularPrincipalConeEquiv a ha (p.map (Ideal.Quotient.mk I)) =
      Ideal.Quotient.mk _ (principalReesPresentation a p) := by
  rw [regularPrincipalConeEquiv,RingEquiv.trans_apply,
    ← Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk I p,RingEquiv.apply_symm_apply]
  rfl

@[simp] theorem regularPrincipalConeEquiv_C (ha : IsRegular a) (b : R ⧸ I) :
    regularPrincipalConeEquiv a ha (Polynomial.C b) = normalOverCenter I b := by
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← Polynomial.map_C,regularPrincipalConeEquiv_map]
  change Ideal.Quotient.mk _ ((principalReesPresentation a) (algebraMap R R[X] c)) = _
  rw [AlgHom.commutes]
  rfl

@[simp] theorem regularPrincipalConeEquiv_X (ha : IsRegular a) :
    regularPrincipalConeEquiv a ha Polynomial.X =
      coneMonomial I 1 ⟨a,by simp⟩ := by
  rw [← Polynomial.map_X (Ideal.Quotient.mk I),regularPrincipalConeEquiv_map]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  change (Polynomial.aeval (Polynomial.C a * Polynomial.X)) Polynomial.X = Polynomial.monomial 1 a
  simp [← Polynomial.C_mul_X_pow_eq_monomial]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
