module

public import TruthMines.Results.JacobianDoubleGap.Hamiltonian
public import TruthMines.Results.JacobianConsecutive.Ratio

/-!
# The first and second derivatives with respect to the first component
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {r s a b w t : ℤ} {F G P Q T : LaurentPolyY K} {x y : RatY K}
variable {c : K}

def cross (P Q : LaurentPolyY K) :=
  pderivY P*pderivY (pderivY Q)-pderivY Q*pderivY (pderivY P)

def first (P Q : LaurentPolyY K) := inc (pderivY Q)/inc (pderivY P)
def second (P Q : LaurentPolyY K) := inc (cross P Q)/inc (pderivY P)^3

theorem first_clear (ht : pderivY P ≠ 0) (Q : LaurentPolyY K) :
    inc (pderivY P)*first P Q = inc (pderivY Q) := mul_div_cancel₀ _ (inc_ne ht)

theorem second_clear (ht : pderivY P ≠ 0) (Q : LaurentPolyY K) :
    inc (pderivY P)^3*second P Q = inc (cross P Q) :=
  mul_div_cancel₀ _ (pow_ne_zero _ (inc_ne ht))

theorem first_dy (ht : pderivY P ≠ 0) (Q : LaurentPolyY K) :
    ham X (first P Q) = inc (pderivY P)*second P Q := by
  have e := ham_eq X ht (first_clear ht Q)
  rw [bracket_X,bracket_X] at e
  have he := second_clear ht Q
  rw [cross,map_sub,map_mul,map_mul,← first_clear ht Q] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (inc_ne ht))
  linear_combination inc (pderivY P)*e - he

theorem first_ham (hc : laurentBracket P Q = C c) (ht : pderivY P ≠ 0) :
    inc (pderivY P)^2 * ham P (first P Q) =
      -(con c * inc (pderivY (pderivY P))) := by
  have h₁ := ham_eq P ht (first_clear ht Q)
  have h₂ := congrArg inc (ratio_eq hc)
  simp only [delta,Nat.cast_one,C_one,one_mul,map_sub,map_mul,map_neg,inc_C] at h₂
  rw [← first_clear ht Q] at h₂
  linear_combination inc (pderivY P)*h₁ + h₂

private theorem cross_jac (hc : laurentBracket P Q = C c) :
    pderivY P*laurentBracket P (cross P Q) -
      3*cross P Q*laurentBracket P (pderivY P) =
    C c*(3*pderivY (pderivY P)^2-pderivY P*pderivY (pderivY (pderivY P))) := by
  let T := pderivY P
  let V := pderivY Q
  have h : T*laurentBracket P V - V*laurentBracket P T = -(C c*pderivY T) := by
    simpa only [delta,Nat.cast_one,C_one,one_mul] using ratio_eq hc
  have hy := congrArg pderivY h
  simp only [map_sub,pderivY_mul,dy_jac,show laurentBracket (pderivY P) T=0 from laurentBracket_self T,zero_add,map_neg,pderivY_C,zero_mul] at hy
  have id : T * laurentBracket T V =
      pderivY T * laurentBracket P V - pderivY V * laurentBracket P T := by
    unfold T laurentBracket
    ring
  change T*laurentBracket P (T*pderivY V - V*pderivY T) -
    3*(T*pderivY V - V*pderivY T)*laurentBracket P T =
    C c*(3*pderivY T^2-T*pderivY (pderivY T))
  rw [laurentBracket_sub_right,laurentBracket_mul_right,laurentBracket_mul_right]
  change T * laurentBracket (pderivY P) V = _ at id
  rw [mul_add,id] at hy
  linear_combination T * hy - 3 * pderivY T * h

theorem second_ham (hc : laurentBracket P Q = C c) (ht : pderivY P ≠ 0) :
    inc (pderivY P)^4 * ham P (second P Q) = con c *
      (3*inc (pderivY (pderivY P))^2-inc (pderivY P)*inc (pderivY (pderivY (pderivY P)))) := by
  have h₁ := ham_eq P (pow_ne_zero 3 ht) (show inc (pderivY P^3)*second P Q = inc (cross P Q) by
    rw [map_pow];exact second_clear ht Q)
  have h₂ := congrArg inc (cross_jac hc)
  rw [laurentBracket_pow_right] at h₁
  simp only [map_pow,map_mul,map_sub,map_ofNat,inc_C,map_natCast,show (3:ℕ)-1=2 from rfl] at h₁ h₂
  rw [← second_clear ht] at h₂
  linear_combination inc (pderivY P)*h₁ + h₂

end
end TruthMines.JacobianDoubleGap
