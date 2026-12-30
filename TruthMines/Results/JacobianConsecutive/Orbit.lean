module

public import TruthMines.Results.JacobianConsecutive.Tools


/-!
# Two possible exponents on a full-index terminal face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s d I : ℤ} {m j : ℕ} {P : LaurentPolyY K}

theorem terminal_shape (hm : 2 ≤ m) (h : j ≤ 1) (hg : Int.gcd m s = 1)
    (hd : (face m s d P).natDegree = m+j) (hw : (m:ℤ)*I+s*(↑(m+j):ℤ)=d) :
    face m s d P =
      Polynomial.C (P.coeff (I,m+j)) * Polynomial.X^(m+j) +
      Polynomial.C ((face m s d P).coeff j) * Polynomial.X^j := by
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X_pow]
  by_cases e : i=m+j
  · subst i
    rw [ite_eq_left rfl,ite_eq_right (by omega),add_zero,coeff_face (by omega) hw]
  by_cases e' : i=j
  · subst i
    rw [ite_eq_right (by omega),ite_eq_left rfl,zero_add]
  rw [ite_eq_right (by omega), ite_eq_right (by omega),zero_add]
  by_contra hn
  have hi := (Polynomial.le_natDegree_of_ne_zero hn).trans_eq hd
  obtain ⟨l,_,he⟩ := point_of_face_coeff hn
  have hr : (m:ℤ) ∣ (↑(m+j):ℤ)-i :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left
      ⟨l-I,by linear_combination hw-he⟩
  obtain ⟨k,hk⟩ := hr
  rcases lt_trichotomy k 1 with h₁|h₁|h₁
  · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) (show k ≤ 0 by omega)
    omega
  · rw [h₁,mul_one] at hk; omega
  have := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (Int.natCast_nonneg m)
  omega

variable {x y t f c b : K} [CharZero K]

theorem terminal_constants (hm : 2 ≤ m) (hd : 0 < d) (hr : 0 < r)
    (hc : c ≠ 0) (hx : x ≠ 0) (hb : (m:K)*x*b=(m+1)*y)
    (h : Polynomial.C (r:K)*Polynomial.C c =
      Polynomial.C ((↑m*d:ℤ):K)*(Polynomial.C x*Polynomial.X^m+Polynomial.C t)*
        (Polynomial.C y*Polynomial.X^(m+1)+Polynomial.C f*Polynomial.X).derivative -
      Polynomial.C (((↑m+1)*d:ℤ):K)*(Polynomial.C x*Polynomial.X^m+Polynomial.C t).derivative*
        (Polynomial.C y*Polynomial.X^(m+1)+Polynomial.C f*Polynomial.X)) :
    t ≠ 0 ∧ f=t*b := by
  rw [Polynomial.derivative_add,Polynomial.derivative_add,Polynomial.derivative_C_mul,
    Polynomial.derivative_C_mul,Polynomial.derivative_C_mul,Polynomial.derivative_X_pow,
    Polynomial.derivative_X_pow,Polynomial.derivative_C,Polynomial.derivative_X] at h
  have hm' : (m:K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hd' : (d:K) ≠ 0 := by exact_mod_cast hd.ne'
  have he := congrArg (Polynomial.eval 0) h
  have hu := congrArg (Polynomial.eval 1) h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,one_pow,
    Nat.cast_succ,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.add_sub_cancel,
    zero_pow (show m ≠ 0 by omega),zero_pow (show m-1 ≠ 0 by omega),zero_pow (Nat.succ_ne_zero m),
    mul_one,mul_zero,zero_add,add_zero,sub_zero] at he hu
  refine ⟨?_,?_⟩
  · intro ht
    rw [ht,mul_zero,zero_mul] at he
    exact mul_ne_zero (by exact_mod_cast hr.ne' : (r:K) ≠ 0) hc he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hd' (pow_ne_zero 2 hm')) hx)
  linear_combination hu - he - (d:K)*m*t*hb

end
end TruthMines.JacobianConsecutive
