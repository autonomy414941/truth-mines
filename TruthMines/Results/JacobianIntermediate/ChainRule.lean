module

public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Calculus
public import TruthMines.Results.JacobianIntermediate.Form

/-!
# The chain rule for a homogeneous expression in a rational function
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

/-- Numerator of the derivative of F/G along P. -/
def tangent (P F G : MvPolynomial (Fin 2) K) :=
  G*jacobianBracket P F-F*jacobianBracket P G

private theorem log_diff (P F G : MvPolynomial (Fin 2) K) (m n i : ℕ) (hi : i≤m+n) :
    logTerm P F G i (m+n-i) =
    tangent P F G * ((i:MvPolynomial (Fin 2) K)-m) + logTerm P F G m n := by
  rw [logTerm,logTerm,tangent,Nat.cast_sub hi,Nat.cast_add]
  ring

theorem bracket_form (P F G : MvPolynomial (Fin 2) K) (A : ℕ → Polynomial K) (m n : ℕ) :
    F*G*jacobianBracket P (form P A (m+n) F G)=
      tangent P F G * form P (moment m A) (m+n) F G+
      logTerm P F G m n*form P A (m+n) F G := by
  rw [form,bracket_sum,Finset.mul_sum,form,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [bracket_term,bracket_base,log_diff _ _ _ _ _ i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),moment,map_mul,Polynomial.aeval_C,
    map_sub,map_natCast,map_natCast]
  ring

/-- Differentiating after clearing denominators yields divisibility
by the logarithmic moment, with no inversion in the ambient ring. -/
theorem moment_identity (hj : jacobianBracket P Q=MvPolynomial.C c)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) :
    MvPolynomial.C c * Polynomial.aeval P B * F^(m+1) * G^(n+1) =
    tangent P F G * form P (moment m A) (m+n) F G := by
  have hh := bracket_form P F G A m n
  rw [← he,bracket_term,bracket_mul,hj,bracket_base,mul_zero,add_zero] at hh
  rw [pow_succ,pow_succ]
  linear_combination hh

theorem moment_zero (P F G : MvPolynomial (Fin 2) K) (A : ℕ → Polynomial K) (n : ℕ) :
    form P (moment 0 A) (n+1) F G = F*form P (derived A) n F G := by
  rw [form,Finset.sum_range_succ',form,Finset.mul_sum]
  simp only [moment,Nat.cast_zero,sub_zero,map_zero,zero_mul,add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [derived,Nat.add_sub_add_right,pow_succ]
  ring

theorem derived_identity (hj : jacobianBracket P Q=MvPolynomial.C c) (hf : F≠0)
    (he : Polynomial.aeval P B * Q * F^0 * G^(n+1) = form P A (0+(n+1)) F G) :
    MvPolynomial.C c * Polynomial.aeval P B * G^(n+1+1) =
    tangent P F G * form P (derived A) n F G := by
  have hh := moment_identity hj he
  rw [zero_add,zero_add,moment_zero,pow_one] at hh
  apply mul_left_cancel₀ hf
  linear_combination hh

end
end TruthMines.JacobianIntermediate
