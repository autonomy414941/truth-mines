module

public import TruthMines.Results.JacobianIntermediate.Vertical

/-!
# The bracket derivation and the logarithmic derivative of a monomial
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture JacobianConjecture.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {A B : Polynomial K} {z c : K}

theorem bracket_mul (P F G : MvPolynomial (Fin 2) K) :
    jacobianBracket P (F*G) = F*jacobianBracket P G+G*jacobianBracket P F := by
  apply ofPoly_injective
  rw [ofPoly_jacobianBracket,map_mul,laurentBracket_mul_right,map_add,map_mul,map_mul,
    ofPoly_jacobianBracket,ofPoly_jacobianBracket]

theorem bracket_sum {ι : Type*} (P : MvPolynomial (Fin 2) K) (S : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) :
    jacobianBracket P (∑ i ∈ S, f i) = ∑ i ∈ S, jacobianBracket P (f i) := by
  induction S using Finset.cons_induction with
  | empty =>
    simpa only [map_zero,Finset.sum_empty] using jacobianBracket_C_right P 0
  | cons a s ha ih =>
    rw [Finset.sum_cons,Finset.sum_cons,jacobianBracket_add_right,ih]

theorem bracket_base (P : MvPolynomial (Fin 2) K) (B : Polynomial K) :
    jacobianBracket P (Polynomial.aeval P B)=0 := by
  induction B using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C,MvPolynomial.algebraMap_eq,jacobianBracket_C_right]
  | add p q hp hq => rw [map_add,jacobianBracket_add_right,hp,hq,zero_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,Polynomial.aeval_X,bracket_mul,
      jacobianBracket_self,ih,mul_zero,mul_zero,zero_add]

theorem bracket_power (P F : MvPolynomial (Fin 2) K) (n : ℕ) :
    F*jacobianBracket P (F^n)=(n:MvPolynomial (Fin 2) K)*F^n*jacobianBracket P F := by
  induction n with
  | zero =>
    have ho : jacobianBracket P 1=0 := by simpa only [map_one] using jacobianBracket_C_right P 1
    rw [pow_zero,ho,mul_zero,Nat.cast_zero,zero_mul,zero_mul]
  | succ n ih =>
    rw [pow_succ,bracket_mul,Nat.cast_succ]
    linear_combination F*ih

def logTerm (P F G : MvPolynomial (Fin 2) K) (m n : ℕ) :=
  (m:MvPolynomial (Fin 2) K)*G*jacobianBracket P F+
    (n:MvPolynomial (Fin 2) K)*F*jacobianBracket P G

theorem bracket_term (P F G V : MvPolynomial (Fin 2) K) (m n : ℕ) :
    F*G*jacobianBracket P (V*F^m*G^n)=
      F*G*jacobianBracket P V*F^m*G^n+logTerm P F G m n*(V*F^m*G^n) := by
  rw [bracket_mul,bracket_mul,logTerm]
  linear_combination V*G*G^n*bracket_power P F m+V*F*F^m*bracket_power P G n

end
end TruthMines.JacobianIntermediate
