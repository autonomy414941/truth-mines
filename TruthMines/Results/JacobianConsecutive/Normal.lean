module

public import TruthMines.Results.JacobianConsecutive.Numerator


/-!
# Determining the leading coefficient at a shared vertex
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v D d I : ℤ} {P Q : LaurentPolyY K} {a : ℕ → K}
variable {x y : K} [CharZero K]

private theorem scalar (hm : 0 < m) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : y*((m:K)*x)^(m+1) - x*((m+1)*y)*((m:K)*x)^m +
      a (m+1)*((m+1)*y)^(m+1) = 0) :
    ∃ b : K, b ≠ 0 ∧ m*x*b=(m+1)*y ∧ x=grad a m * b^m ∧
      y-x*b+a (m+1)*b^(m+1)=0 := by
  let b := ((m+1)*y)/((m:K)*x)
  have hn : (m:K)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  have hu : (m:K)*x ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') hx
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero hn hy) hu
  have eq : (m:K)*x*b = (m+1)*y := mul_div_cancel₀ _ hu
  have hc : y-x*b+a (m+1)*b^(m+1)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero (m+1) hu)
    rw [← eq,mul_pow ((m:K)*x) b (m+1)] at he
    simp only [pow_succ] at he ⊢
    linear_combination he
  refine ⟨b,hb,eq,?_,hc⟩
  apply mul_right_cancel₀ hb
  rw [grad]
  rw [pow_succ] at hc
  linear_combination -((m:K)+1)*hc - eq

omit [CharZero K] in
private theorem leading_eq (hp : Bound r s (m*d) P) (hq : Bound r s ((m+1)*d) Q)
    (hd : 0 < d)
    (fp : face r s (m*d) P = Polynomial.C x * Polynomial.X^m)
    (fq : face r s ((m+1)*d) Q = Polynomial.C y * Polynomial.X^(m+1))
    (hn : face r s ((m+1)*((m+1)*d-s)) (num m a P Q) = 0) :
    y*((m:K)*x)^(m+1) - x*((m+1)*y)*((m:K)*x)^m +
      a (m+1)*((m+1)*y)^(m+1) = 0 := by
  rw [num_face hp hq hd,fp,fq,Polynomial.derivative_C_mul,Polynomial.derivative_C_mul,
    Polynomial.derivative_X_pow,Polynomial.derivative_X_pow] at hn
  have h := congrArg (Polynomial.eval 1) hn
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_zero,one_pow,Nat.cast_succ,mul_one] at h
  rw [mul_comm (m:K) x,mul_comm ((m:K)+1) y]
  exact h

theorem normalize (hm : 0 < m) (hr : 0 < r) (hu : 0 < u) (hs : u*s < r*v)
    (hd : 0 < d) (hD : 0 < D) (hi : r*I+s=d) (hi' : u*I+v=D)
    (hp : Bound r s (m*d) P) (hp' : Bound u v (m*D) P)
    (hq : Bound r s ((m+1)*d) Q) (hq' : Bound u v ((m+1)*D) Q)
    (hx : x ≠ 0) (hy : y ≠ 0) (h₁ : P.coeff (m*I,m) = x)
    (h₂ : Q.coeff ((m+1)*I,m+1) = y) (ho : Fitted m u v D a P Q) :
    ∃ b : K, b ≠ 0 ∧ m*x*b=(m+1)*y ∧ x=grad a m * b^m ∧
      y-x*b+a (m+1)*b^(m+1)=0 := by
  have fp := mixed_face (j:=m) (I:=m*I) hr hu hs hp' hp
    (by linear_combination (m:ℤ)*hi) (by linear_combination (m:ℤ)*hi')
  have fq := mixed_face (j:=m+1) (I:=(m+1)*I) hr hu hs hq' hq
    (by push_cast; linear_combination ((m:ℤ)+1)*hi)
    (by push_cast; linear_combination ((m:ℤ)+1)*hi')
  rw [h₁,← mul_add] at fp
  rw [h₂,← mul_add] at fq
  apply scalar hm hx hy
  apply leading_eq _ _ (add_pos hD hd) fp fq (mixed_num hp hq hd hD ho)
  · rw [mul_add]; exact mix_limits hp' hp
  rw [mul_add]; exact mix_limits hq' hq

end
end TruthMines.JacobianConsecutive
